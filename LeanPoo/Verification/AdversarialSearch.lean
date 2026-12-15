import LeanPoo.Verification.ConformanceModel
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

end LeanPoo.Verification
