import LeanPoo.Verification.ConformanceModel
import LeanPoo.Verification.BackwardSearch
import LeanPoo.Verification.ProcessGuard
import LeanPoo.Functional.EmpiricalRefutation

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

end LeanPoo.Verification
