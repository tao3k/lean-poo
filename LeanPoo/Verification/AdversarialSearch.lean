import LeanPoo.Verification.ConformanceModel
import LeanPoo.Verification.BackwardSearch
import LeanPoo.Verification.ProcessGuard
import LeanPoo.Functional.EmpiricalRefutation
import LeanPoo.Quint.Runner

/-!
  Goal-Directed Adversarial Counterexample Search Runner
  (`LeanPoo.Verification.AdversarialSearch`).

  Executes declarative `AdversarialGoalSpec` goals against a Quint specification
  and real production code oracle under `ProcessGuard`:
  - `.reach`: synthesizes a concrete ITF attack trace hitting a dangerous corner
    predicate `P` via `--invariant=not(P)` and replays that exact attack trace
    live against the real production implementation oracle.
  - `.refute`: actively searches across `maxSamples` trials for any
    counterexample breaking an independent safety invariant `S`, failing loudly
    if any counterexample is synthesized.
-/

namespace LeanPoo.Verification

open LeanPoo.Functional.EmpiricalRefutation

private def goalTempDirPath (prefixTag : String) : IO System.FilePath := do
  let now ← IO.monoNanosNow
  let pid ← IO.Process.getPID
  let p := System.FilePath.mk s!"/tmp/{prefixTag}-{pid}-{now}"
  IO.FS.createDirAll p
  pure p

/-- Run one Quint goal-directed counterexample search under `ProcessGuard`:
- `.reach`: passes `--invariant=not(<predicate>)` to synthesize a concrete ITF
  attack trace reaching `<predicate>` (requires violation + ITF output).
- `.refute`: passes `--invariant=<predicate>` to search for any counterexample
  breaking `<predicate>` across `maxSamples` trials. -/
def synthesizeAdversarialGoalTrace (policy : GuardPolicy) (tmpDir : System.FilePath)
    (specPath : String) (mainMod? : Option String) (g : AdversarialGoalSpec) (idx : Nat) :
    IO (Bool × Bool × System.FilePath × Bool × Bool × Nat × Array String) := do
  let itfFile := tmpDir / s!"goal-{idx}-{g.name}.itf.json"
  let invExpr :=
    match g.mode with
    | .reach => s!"not({g.predicate})"
    | .refute => g.predicate
  let mut qArgs : Array String :=
    #["run", s!"--max-steps={g.maxSteps}", s!"--max-samples={g.maxSamples}",
      s!"--seed={1000 + idx}", s!"--invariant={invExpr}", s!"--out-itf={itfFile}"]
  if let some m := mainMod? then
    qArgs := qArgs.push s!"--main={m}"
  qArgs := qArgs.push specPath
  let qOut ← runGuardedProcess policy "quint" qArgs
  let itfExists ← itfFile.pathExists
  let violated := qOut.exitCode != 0 && !qOut.timedOut && !qOut.oomKilled
  let mut logs : Array String := #[]
  if violated && !itfExists then
    logs := logs.push s!"[ADVERSARIAL-GOAL-SPEC-ERROR] goal={g.name} rc={qOut.exitCode}"
    if !qOut.stderr.isEmpty then logs := logs.push qOut.stderr
    if !qOut.stdout.isEmpty then logs := logs.push qOut.stdout
  pure (violated, itfExists, itfFile, qOut.timedOut, qOut.oomKilled, qOut.peakRssMb, logs)

/-- Execute all declared `adversarialGoals` for a target against `specFull` and
the real implementation oracle `implCmd ++ resolvedImplArgs`. -/
def runAdversarialGoals (policy : GuardPolicy) (targetName specFull : String)
    (mainMod? : Option String) (implCmd : String) (resolvedImplArgs : Array String)
    (goals : List AdversarialGoalSpec) (targetDigest : String) :
    IO (List ProbeObservation × List AdversarialProbe × Nat × Array String) := do
  if goals.isEmpty then
    return ([], [], 0, #[])
  let tmpDir ← goalTempDirPath s!"leanpoo-goals-{targetName}"
  let mut obs : List ProbeObservation := []
  let mut attested : List AdversarialProbe := []
  let mut peak : Nat := 0
  let mut logs : Array String := #[]
  try
    let mut gIdx : Nat := 0
    for g in goals do
      let (violated, itfExists, itfFile, qTo, qOom, qRss, gLogs) ←
        synthesizeAdversarialGoalTrace policy tmpDir specFull mainMod? g gIdx
      if qRss > peak then peak := qRss
      logs := logs ++ gLogs
      let mut implOk := true
      let mut implTo := false
      let mut implOom := false
      if g.mode == .reach && violated && itfExists then
        let iOut ← runGuardedProcess policy implCmd (resolvedImplArgs.push itfFile.toString)
        if iOut.peakRssMb > peak then peak := iOut.peakRssMb
        implTo := iOut.timedOut
        implOom := iOut.oomKilled
        implOk := iOut.exitCode == 0 && !iOut.timedOut && !iOut.oomKilled
        if !implOk then
          logs := logs.push s!"[ADVERSARIAL-GOAL-DIVERGENCE] target={targetName} goal={g.name} rc={iOut.exitCode}"
          if !iOut.stdout.isEmpty then logs := logs.push iOut.stdout
          if !iOut.stderr.isEmpty then logs := logs.push iOut.stderr
      else if g.mode == .reach && !violated && !qTo && !qOom then
        logs := logs.push s!"[ADVERSARIAL-GOAL-UNREACHABLE] target={targetName} goal={g.name} samples={g.maxSamples} pred={g.predicate}"
      else if g.mode == .refute && violated && itfExists then
        let iOut ← runGuardedProcess policy implCmd (resolvedImplArgs.push itfFile.toString)
        if iOut.peakRssMb > peak then peak := iOut.peakRssMb
        logs := logs.push s!"[ADVERSARIAL-REFUTATION-FOUND] target={targetName} goal={g.name} impl_rc={iOut.exitCode} pred={g.predicate}"
      let verdict : AdversarialGoalVerdict :=
        { goalName := g.name, mode := g.mode, quintViolated := violated,
          itfProduced := itfExists, implExitZero := implOk,
          timedOut := qTo || implTo, oomKilled := qOom || implOom }
      let ok := verdict.passed
      let probe : AdversarialProbe :=
        { probeId := s!"{targetName}:goal:{g.name}"
          kind := .goalDirectedAttack
          expectedRejection := false }
      if ok then
        attested := attested ++ [probe]
      obs := obs ++ [{ probe := probe, executed := true,
                       targetDigestObserved := targetDigest,
                       observedRejected := !ok,
                       timedOut := verdict.timedOut,
                       oomKilled := verdict.oomKilled }]
      gIdx := gIdx + 1
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()
  pure (obs, attested, peak, logs)

/-! ## Language-Agnostic BackwardSearch Live Attack-Trace Replay Bridge -/

/-- Replay a Lean-synthesized `AttackTrace` against ANY external language
implementation (`replayCmd ++ replayArgs ++ #[attackJsonPath]`) under
`ProcessGuard`. Serializes the trace to universal JSON (`AttackTrace.toJsonString`)
in an ephemeral directory and checks whether the real code rejects the attack
(non-zero exit without OOM/timeout). Returns a kernel-checked `ProbeObservation`
of kind `.backwardRefutation`. -/
def runBackwardAttackReplay {S A : Type} (policy : GuardPolicy)
    (targetName probeId : String) (trace : AttackTrace S A)
    (encodeState : S → Lean.Json) (encodeAction : A → Lean.Json)
    (replayCmd : String) (replayArgs : Array String) (targetDigest : String) :
    IO (ProbeObservation × Nat × Array String) := do
  let tmpDir ← goalTempDirPath s!"leanpoo-attack-{targetName}"
  try
    let attackFile := tmpDir / "attack-trace.json"
    IO.FS.writeFile attackFile (trace.toJsonString encodeState encodeAction)
    let rOut ← runGuardedProcess policy replayCmd (replayArgs.push attackFile.toString)
    let rejected := rOut.exitCode != 0 && !rOut.timedOut && !rOut.oomKilled
    let mut logs : Array String := #[]
    if !rejected then
      logs := logs.push s!"[BACKWARD-ATTACK-UNREJECTED] target={targetName} probe={probeId} rc={rOut.exitCode} timedOut={rOut.timedOut} oom={rOut.oomKilled}"
      if !rOut.stdout.isEmpty then logs := logs.push rOut.stdout
      if !rOut.stderr.isEmpty then logs := logs.push rOut.stderr
    let probe : AdversarialProbe :=
      { probeId := probeId, kind := .backwardRefutation, expectedRejection := true }
    let obs : ProbeObservation :=
      { probe := probe
        executed := true
        targetDigestObserved := targetDigest
        observedRejected := rejected
        timedOut := rOut.timedOut
        oomKilled := rOut.oomKilled }
    pure (obs, rOut.peakRssMb, logs)
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-- End-to-end backward refutation runner: executes kernel-verified
`backwardSearch` in Lean and, whenever a counterexample `AttackTrace` is
synthesized, immediately exports it as language-agnostic JSON and replays it
live against the user's real implementation command under `ProcessGuard`.
Exhausted searches record a clean verified observation; budget exhaustion fails
closed. -/
def runBackwardRefutationCheck {S A : Type} [DecidableEq S]
    (policy : GuardPolicy) (targetName probeId : String)
    (sys : BackwardSystem S A) (badStates : List S) (maxDepth maxVisited : Nat)
    (encodeState : S → Lean.Json) (encodeAction : A → Lean.Json)
    (replayCmd : String) (replayArgs : Array String) (targetDigest : String) :
    IO (BackwardRefuteResult S A × ProbeObservation × Nat × Array String) := do
  let res := backwardSearch sys badStates maxDepth maxVisited
  match res with
  | .refuted trace =>
      let (obs, rss, logs) ←
        runBackwardAttackReplay policy targetName probeId trace
          encodeState encodeAction replayCmd replayArgs targetDigest
      pure (res, obs, rss, logs)
  | .exhausted _ =>
      let probe : AdversarialProbe :=
        { probeId := probeId, kind := .backwardRefutation, expectedRejection := true }
      pure (res,
        { probe := probe, executed := true,
          targetDigestObserved := targetDigest, observedRejected := true },
        0, #[])
  | .budgetExceeded visited =>
      let probe : AdversarialProbe :=
        { probeId := probeId, kind := .backwardRefutation, expectedRejection := true }
      pure (res,
        { probe := probe, executed := true,
          targetDigestObserved := targetDigest, observedRejected := false },
        0, #[s!"[BACKWARD-SEARCH-BUDGET-EXCEEDED] target={targetName} probe={probeId} visited={visited}"])

/-! ## Declarative Language-Agnostic Attack-Trace Replay Suite & CLI (`--replay-attack`) -/

private def resolveAttackPath (root : System.FilePath) (rel : String) : System.FilePath :=
  let fp := System.FilePath.mk rel
  if fp.isAbsolute then fp else root / fp

private def resolveAttackArgs (root : System.FilePath) (args : List String) : IO (Array String) := do
  let mut out : Array String := #[]
  for a in args do
    if a.startsWith "-" then
      out := out.push a
    else
      let cand := resolveAttackPath root a
      if ← cand.pathExists then out := out.push cand.toString else out := out.push a
  pure out

/-- Compute a deterministic content-addressed digest over all declared
`AttackReplaySpec` specs AND their on-disk JSON attack trace files. Modifying
even one byte of an attack trace file invalidates cached receipts. -/
def hashAttackReplayInputs (root : System.FilePath) (attacks : List AttackReplaySpec) :
    IO String := do
  if attacks.isEmpty then
    return ""
  let mut parts : List String := []
  for a in attacks do
    let fp := resolveAttackPath root a.traceFile
    let contentHash ←
      if ← fp.pathExists then
        let txt ← IO.FS.readFile fp
        pure (LeanPoo.Quint.hashString128 txt)
      else
        pure "MISSING"
    parts := parts ++ [s!"{a.canonicalString}@{contentHash}"]
  pure (LeanPoo.Quint.hashString128 (String.intercalate ";" parts))

/-- Execute one declarative `AttackReplaySpec` against ANY external language
command under `ProcessGuard`. Validates the JSON trace file exists and parses
cleanly via `Lean.Json.parse` before invoking the real implementation. -/
def runOneAttackReplay (policy : GuardPolicy) (root : System.FilePath)
    (targetName defaultCmd : String) (defaultArgs : Array String)
    (a : AttackReplaySpec) (targetDigest : String) :
    IO (AttackReplayVerdict × ProbeObservation × Option AdversarialProbe × Nat × Array String) := do
  let probeId := s!"{targetName}:attack:{a.name}"
  let probe : AdversarialProbe :=
    { probeId := probeId, kind := .backwardRefutation, expectedRejection := a.expectRejected }
  let traceFp := resolveAttackPath root a.traceFile
  let mut logs : Array String := #[]
  if !(← traceFp.pathExists) then
    logs := logs.push s!"[ATTACK-REPLAY-MISSING-TRACE] target={targetName} attack={a.name} file={traceFp}"
    let v : AttackReplayVerdict :=
      { attackName := a.name, traceParsed := false, expectRejected := a.expectRejected,
        observedRejected := !a.expectRejected }
    let obs : ProbeObservation :=
      { probe := probe, executed := false, targetDigestObserved := targetDigest,
        observedRejected := !a.expectRejected }
    return (v, obs, none, 0, logs)
  let rawJson ← IO.FS.readFile traceFp
  match Lean.Json.parse rawJson with
  | .error err =>
      logs := logs.push s!"[ATTACK-REPLAY-INVALID-JSON] target={targetName} attack={a.name} file={traceFp} err={err}"
      let v : AttackReplayVerdict :=
        { attackName := a.name, traceParsed := false, expectRejected := a.expectRejected,
          observedRejected := !a.expectRejected }
      let obs : ProbeObservation :=
        { probe := probe, executed := false, targetDigestObserved := targetDigest,
          observedRejected := !a.expectRejected }
      return (v, obs, none, 0, logs)
  | .ok _ =>
      let effCmd := a.cmd.getD defaultCmd
      let effArgs ←
        if a.cmd.isSome || !a.args.isEmpty then
          resolveAttackArgs root a.args
        else
          pure defaultArgs
      let rOut ← runGuardedProcess policy effCmd (effArgs.push traceFp.toString) (some root)
      let rejected := rOut.exitCode != 0 && !rOut.timedOut && !rOut.oomKilled
      let v : AttackReplayVerdict :=
        { attackName := a.name, traceParsed := true, expectRejected := a.expectRejected,
          observedRejected := rejected, timedOut := rOut.timedOut, oomKilled := rOut.oomKilled }
      let ok := v.passed
      if !ok then
        logs := logs.push s!"[ATTACK-REPLAY-FAIL] target={targetName} attack={a.name} expectRejected={a.expectRejected} observedRejected={rejected} rc={rOut.exitCode} timedOut={rOut.timedOut} oom={rOut.oomKilled}"
        if !rOut.stdout.isEmpty then logs := logs.push rOut.stdout
        if !rOut.stderr.isEmpty then logs := logs.push rOut.stderr
      let obs : ProbeObservation :=
        { probe := probe, executed := true, targetDigestObserved := targetDigest,
          observedRejected := rejected, timedOut := rOut.timedOut, oomKilled := rOut.oomKilled }
      pure (v, obs, (if ok then some probe else none), rOut.peakRssMb, logs)

/-- Execute all declared `attackReplays` for a suite target (`native-test` or
`quint-itf`) against real production code under `ProcessGuard`. -/
def runAttackReplays (policy : GuardPolicy) (root : System.FilePath)
    (targetName defaultCmd : String) (defaultArgs : Array String)
    (attacks : List AttackReplaySpec) (targetDigest : String) :
    IO (List ProbeObservation × List AdversarialProbe × Nat × Array String) := do
  if attacks.isEmpty then
    return ([], [], 0, #[])
  let mut obs : List ProbeObservation := []
  let mut attested : List AdversarialProbe := []
  let mut peak : Nat := 0
  let mut logs : Array String := #[]
  for a in attacks do
    let (_, o, p?, rss, aLogs) ←
      runOneAttackReplay policy root targetName defaultCmd defaultArgs a targetDigest
    if rss > peak then peak := rss
    logs := logs ++ aLogs
    obs := obs ++ [o]
    if let some p := p? then
      attested := attested ++ [p]
  pure (obs, attested, peak, logs)

/-- Standalone CLI mode `--replay-attack`: replays a universal JSON attack
trace live against ANY language binary under `ProcessGuard`. -/
def runReplayAttackCli (args : List String) : IO UInt32 := do
  let rec parse (traceFile cmd rootStr name : String) (cmdArgs : Array String)
      (expectRejected : Bool) (timeoutMs maxRssMb : Nat) :
      List String → IO (String × String × String × String × Array String × Bool × Nat × Nat)
    | [] => pure (traceFile, cmd, rootStr, name, cmdArgs, expectRejected, timeoutMs, maxRssMb)
    | "--replay-attack" :: v :: rest => parse v cmd rootStr name cmdArgs expectRejected timeoutMs maxRssMb rest
    | "--cmd" :: v :: rest => parse traceFile v rootStr name cmdArgs expectRejected timeoutMs maxRssMb rest
    | "--arg" :: v :: rest => parse traceFile cmd rootStr name (cmdArgs.push v) expectRejected timeoutMs maxRssMb rest
    | "--root" :: v :: rest => parse traceFile cmd v name cmdArgs expectRejected timeoutMs maxRssMb rest
    | "--name" :: v :: rest => parse traceFile cmd rootStr v cmdArgs expectRejected timeoutMs maxRssMb rest
    | "--expect-reject" :: rest => parse traceFile cmd rootStr name cmdArgs true timeoutMs maxRssMb rest
    | "--expect-pass" :: rest => parse traceFile cmd rootStr name cmdArgs false timeoutMs maxRssMb rest
    | "--timeout-ms" :: v :: rest =>
        parse traceFile cmd rootStr name cmdArgs expectRejected (v.toNat?.getD timeoutMs) maxRssMb rest
    | "--max-rss-mb" :: v :: rest =>
        parse traceFile cmd rootStr name cmdArgs expectRejected timeoutMs (v.toNat?.getD maxRssMb) rest
    | other :: _ => throw (IO.userError s!"Unknown --replay-attack CLI flag: {other}")
  let (traceFile, cmd, rootStr, name, cmdArgs, expectRejected, timeoutMs, maxRssMb) ←
    parse "" "" "." "attack" #[] true 45000 1024 args
  if traceFile.isEmpty || cmd.isEmpty then
    IO.eprintln "Usage: leanpoo-verify --replay-attack <attack.json> --cmd <exe> [--arg <arg>...] [--root <dir>] [--name <label>] [--expect-reject | --expect-pass] [--timeout-ms N] [--max-rss-mb N]"
    return 2
  let t0 ← IO.monoMsNow
  let policy : GuardPolicy := { timeoutMs := timeoutMs, maxRssMb := maxRssMb, rayonThreads := 1 }
  let root := System.FilePath.mk rootStr
  let spec : AttackReplaySpec :=
    { name := name, traceFile := traceFile, cmd := some cmd,
      args := cmdArgs.toList, expectRejected := expectRejected }
  let (v, _, _, rss, logs) ← runOneAttackReplay policy root name cmd #[] spec "cli"
  for ln in logs do IO.eprintln ln
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_REPLAY_ATTACK_SUMMARY name={name} trace={traceFile} parsed={v.traceParsed} expect_rejected={v.expectRejected} observed_rejected={v.observedRejected} passed={v.passed} peak_rss_mb={rss} elapsed_ms={elapsed}"
  pure (if v.passed then 0 else 1)

/-! ## Direct Path-Based `.qnt` Loader Bridge for Native-Test Targets -/

/-- Load a real `.qnt` specification directly from disk by `FilePath` via
`LeanPoo.Quint.loadQuintFile` (zero rewriting of Quint inside Lean), run all
auto-derived positive tests, invariant simulations, and negative mutant checks
through `LeanPoo.Quint.runQuintJobs` under `ProcessGuard`, and execute any
declared `adversarialGoals` (`reach` / `refute`) against that `.qnt` file. -/
def runDirectQuintSpecCheck (policy : GuardPolicy) (root : System.FilePath)
    (targetName specRelPath mainMod : String) (goals : List AdversarialGoalSpec)
    (targetDigest : String) :
    IO (List ProbeObservation × List AdversarialProbe × Nat × Array String) := do
  if !specRelPath.endsWith ".qnt" then
    return ([], [], 0, #[])
  let mut obs : List ProbeObservation := []
  let mut attested : List AdversarialProbe := []
  let mut peak : Nat := 0
  let mut logs : Array String := #[]
  let specFp := resolveAttackPath root specRelPath
  let loaderProbe : AdversarialProbe :=
    { probeId := s!"{targetName}:quint-loader-check"
      kind := .differentialTrace
      expectedRejection := false }
  if !(← specFp.pathExists) then
    logs := logs.push s!"[QUINT-LOADER-MISSING] target={targetName} spec={specFp}"
    obs := obs ++ [{ probe := loaderProbe, executed := false,
                     targetDigestObserved := targetDigest, observedRejected := true }]
    return (obs, attested, peak, logs)
  let analysis ← LeanPoo.Quint.loadQuintFile root.toString specRelPath
  let jobs := analysis.toCheckJobs {}
  let cfg : LeanPoo.Quint.RunnerConfig :=
    { rootDir := root.toString
      cacheDir := (root / ".cache/quint-verify").toString
      useCache := true
      workers := 4
      jobTimeoutMs := policy.timeoutMs
      maxJobRssMb := policy.maxRssMb
      rayonThreads := 1 }
  let summary ← LeanPoo.Quint.runQuintJobs cfg jobs
  if summary.peakRssMb > peak then peak := summary.peakRssMb
  let loaderOk :=
    summary.total > 0 && summary.failed == 0 && summary.timedOut == 0 && summary.oomKilled == 0
  if loaderOk then
    attested := attested ++ [loaderProbe]
  else
    logs := logs.push s!"[QUINT-LOADER-FAIL] target={targetName} spec={specRelPath} total={summary.total} failed={summary.failed} timedOut={summary.timedOut} oom={summary.oomKilled}"
    for o in summary.outcomes do
      if !o.passed then
        logs := logs.push s!"  [QUINT-JOB-FAIL] {o.label}: {o.detail}"
  obs := obs ++ [{ probe := loaderProbe, executed := true,
                   targetDigestObserved := targetDigest, observedRejected := !loaderOk,
                   timedOut := summary.timedOut > 0, oomKilled := summary.oomKilled > 0 }]
  if loaderOk && !goals.isEmpty then
    let mainMod? := if mainMod.isEmpty then none else some mainMod
    let tmpDir ← goalTempDirPath s!"leanpoo-qnt-goals-{targetName}"
    try
      let mut gIdx : Nat := 0
      for g in goals do
        let (violated, itfExists, _, qTo, qOom, qRss, gLogs) ←
          synthesizeAdversarialGoalTrace policy tmpDir specFp.toString mainMod? g gIdx
        if qRss > peak then peak := qRss
        logs := logs ++ gLogs
        if g.mode == .reach && !violated && !qTo && !qOom then
          logs := logs.push s!"[ADVERSARIAL-GOAL-UNREACHABLE] target={targetName} goal={g.name} samples={g.maxSamples} pred={g.predicate}"
        else if g.mode == .refute && violated then
          logs := logs.push s!"[ADVERSARIAL-REFUTATION-FOUND] target={targetName} goal={g.name} pred={g.predicate}"
        let verdict : AdversarialGoalVerdict :=
          { goalName := g.name, mode := g.mode, quintViolated := violated,
            itfProduced := itfExists, implExitZero := true,
            timedOut := qTo, oomKilled := qOom }
        let ok := verdict.passed
        let probe : AdversarialProbe :=
          { probeId := s!"{targetName}:goal:{g.name}"
            kind := .goalDirectedAttack
            expectedRejection := false }
        if ok then
          attested := attested ++ [probe]
        obs := obs ++ [{ probe := probe, executed := true,
                         targetDigestObserved := targetDigest,
                         observedRejected := !ok,
                         timedOut := verdict.timedOut,
                         oomKilled := verdict.oomKilled }]
        gIdx := gIdx + 1
    finally
      try IO.FS.removeDirAll tmpDir catch _ => pure ()
  pure (obs, attested, peak, logs)

end LeanPoo.Verification
