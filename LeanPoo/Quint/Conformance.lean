import LeanPoo.Quint.Cache
import LeanPoo.Quint.ProcessGuard

/-!
  Anti-Confirmation-Bias Verification Engine for `LeanPoo.Quint`:
  1. **Model-to-Implementation Differential Conformance (`--conformance`)**:
     Generates concrete randomized Quint ITF traces (`quint run --out-itf=...`)
     directly from an existing `.qnt` spec on disk under `ProcessGuard` and
     replays EVERY trace against a REAL implementation oracle command (e.g.
     Gerbil Scheme / C runtime). Any divergence between the formal model and
     the real implementation immediately fails with the counterexample trace —
     closing the specification-vs-implementation confirmation-bias gap.
  2. **Guarded Fault-Injection & Vacuity Refutation (`--fault-manifest`)**:
     Applies exact single-occurrence expression faults to existing `.qnt` files
     in isolated temp copies under `ProcessGuard` + content-addressed caching,
     requiring the positive test suite to PASS on the intact model and KILL
     every injected fault (`expect = fail`). A surviving mutant exposes a
     vacuous invariant or blind spot in the oracle.
  3. **Kernel-Checked Anti-Confirmation-Bias Soundness Theorems** (`0 sorryAx`,
     `0 native_decide`):
     - `conformance_sound_rejects_divergence`
     - `fault_campaign_sound_rejects_surviving_mutant`
     - `applyUniqueFault_rejects_ambiguous_or_missing`
-/

namespace LeanPoo.Quint

/-! ## 1. Pure Conformance & Fault-Injection Models + Kernel Theorems -/

/-- Verdict of replaying one generated Quint trace against a real implementation. -/
structure TraceReplayVerdict where
  traceIndex : Nat
  quintGenerated : Bool
  implExitZero : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- A trace replay conforms iff the Quint trace generated cleanly, the real
implementation accepted every state transition, and neither watchdog tripped. -/
def TraceReplayVerdict.conforms (v : TraceReplayVerdict) : Bool :=
  v.quintGenerated && v.implExitZero && !v.timedOut && !v.oomKilled

/-- A differential conformance campaign passes iff it executed at least one
trace and EVERY trace conformed to the real implementation. -/
def conformanceCampaignPassed (verdicts : List TraceReplayVerdict) : Bool :=
  !verdicts.isEmpty && verdicts.all TraceReplayVerdict.conforms

/-- Anti-confirmation-bias theorem 1: any single real-implementation divergence
(or failed trace generation / timeout / OOM) forces the entire conformance
campaign to fail — zero silent passes. -/
theorem conformance_sound_rejects_divergence (verdicts : List TraceReplayVerdict)
    (v : TraceReplayVerdict) (hMem : v ∈ verdicts)
    (hBad : v.implExitZero = false ∨ v.quintGenerated = false ∨
            v.timedOut = true ∨ v.oomKilled = true) :
    conformanceCampaignPassed verdicts = false := by
  unfold conformanceCampaignPassed
  have hNotConf : v.conforms = false := by
    unfold TraceReplayVerdict.conforms
    rcases hBad with h | h | h | h <;> simp [h]
  have hAllFalse : verdicts.all TraceReplayVerdict.conforms = false := by
    rw [List.all_eq_false]
    exact ⟨v, hMem, by simp [hNotConf]⟩
  simp [hAllFalse]

/-- Count non-overlapping occurrences of `needle` in `haystack` (via `splitOn`). -/
def countOccurrences (haystack needle : String) : Nat :=
  if needle.isEmpty then 0
  else (haystack.splitOn needle).length - 1

/-- Apply a fault substitution ONLY when `original` occurs strictly once in
`source` (rejecting stale/missing or ambiguous fault definitions). -/
def applyUniqueFault (source original mutant : String) : Option String :=
  if countOccurrences source original == 1 then
    some (source.replace original mutant)
  else
    none

/-- Soundness of unique fault injection: missing (`0`) or ambiguous (`>= 2`)
fault anchors are deterministically rejected (`none`). -/
theorem applyUniqueFault_rejects_ambiguous_or_missing (source original mutant : String)
    (hNe : countOccurrences source original ≠ 1) :
    applyUniqueFault source original mutant = none := by
  unfold applyUniqueFault
  have hF : (countOccurrences source original == 1) = false := by
    simp [beq_eq_false_iff_ne, hNe]
  simp [hF]

/-- Verdict of one injected fault case against an oracle. -/
structure FaultCaseVerdict where
  caseName : String
  uniqueAnchor : Bool
  oracleRejectedFault : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- A fault case is killed iff the fault anchor matched uniquely, the oracle
actively rejected the mutated model, and neither resource guard tripped. -/
def FaultCaseVerdict.killed (v : FaultCaseVerdict) : Bool :=
  v.uniqueAnchor && v.oracleRejectedFault && !v.timedOut && !v.oomKilled

/-- A red-team fault campaign passes iff the intact baseline passed, at least
one fault was tested, and EVERY injected fault was killed by the oracle. -/
def faultCampaignPassed (baselinePassed : Bool) (verdicts : List FaultCaseVerdict) : Bool :=
  baselinePassed && !verdicts.isEmpty && verdicts.all FaultCaseVerdict.killed

/-- Anti-confirmation-bias theorem 2: any surviving mutant (an injected bug
that the oracle failed to reject) forces the fault campaign to fail, catching
vacuous invariants or weak test suites. -/
theorem fault_campaign_sound_rejects_surviving_mutant (baselinePassed : Bool)
    (verdicts : List FaultCaseVerdict) (v : FaultCaseVerdict) (hMem : v ∈ verdicts)
    (hSurvived : v.oracleRejectedFault = false ∨ v.uniqueAnchor = false) :
    faultCampaignPassed baselinePassed verdicts = false := by
  unfold faultCampaignPassed
  have hNotKilled : v.killed = false := by
    unfold FaultCaseVerdict.killed
    rcases hSurvived with h | h <;> simp [h]
  have hAllFalse : verdicts.all FaultCaseVerdict.killed = false := by
    rw [List.all_eq_false]
    exact ⟨v, hMem, by simp [hNotKilled]⟩
  simp [hAllFalse]

/-! ## 2. Guarded Model-to-Implementation Differential Conformance CLI (`--conformance`) -/

private def runTempDirPath (prefixTag : String) : IO System.FilePath := do
  let now ← IO.monoNanosNow
  let pid ← IO.Process.getPID
  let p := System.FilePath.mk s!"/tmp/{prefixTag}-{pid}-{now}"
  IO.FS.createDirAll p
  pure p

/-- Execute model-to-implementation differential conformance:
Generates `traces` randomized Quint ITF traces from `specPath` via `quint run`
under `ProcessGuard`, and passes each generated `.itf.json` file to the real
implementation oracle command (`implCmd ++ implArgs ++ #[itfPath]`). -/
def runConformanceCli (args : List String) : IO UInt32 := do
  let rec parse (specPath : String) (mainMod? : Option String) (invariant? : Option String)
      (maxSteps traces seedStart : Nat) (timeoutMs maxRssMb : Nat)
      (implCmd : String) (implArgs : Array String) :
      List String →
        IO (String × Option String × Option String × Nat × Nat × Nat × Nat × Nat × String × Array String)
    | [] => pure (specPath, mainMod?, invariant?, maxSteps, traces, seedStart, timeoutMs, maxRssMb, implCmd, implArgs)
    | "--conformance" :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart timeoutMs maxRssMb implCmd implArgs rest
    | "--spec" :: v :: rest =>
        parse v mainMod? invariant? maxSteps traces seedStart timeoutMs maxRssMb implCmd implArgs rest
    | "--main" :: v :: rest =>
        parse specPath (some v) invariant? maxSteps traces seedStart timeoutMs maxRssMb implCmd implArgs rest
    | "--invariant" :: v :: rest =>
        parse specPath mainMod? (some v) maxSteps traces seedStart timeoutMs maxRssMb implCmd implArgs rest
    | "--max-steps" :: v :: rest =>
        parse specPath mainMod? invariant? (v.toNat?.getD maxSteps) traces seedStart timeoutMs maxRssMb implCmd implArgs rest
    | "--traces" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps (max 1 (v.toNat?.getD traces)) seedStart timeoutMs maxRssMb implCmd implArgs rest
    | "--seed" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces (v.toNat?.getD seedStart) timeoutMs maxRssMb implCmd implArgs rest
    | "--timeout-ms" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart (v.toNat?.getD timeoutMs) maxRssMb implCmd implArgs rest
    | "--max-rss-mb" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart timeoutMs (v.toNat?.getD maxRssMb) implCmd implArgs rest
    | "--impl-cmd" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart timeoutMs maxRssMb v implArgs rest
    | "--impl-arg" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart timeoutMs maxRssMb implCmd (implArgs.push v) rest
    | "--" :: cmd :: rest =>
        pure (specPath, mainMod?, invariant?, maxSteps, traces, seedStart, timeoutMs, maxRssMb, cmd, rest.toArray)
    | other :: _ =>
        throw (IO.userError s!"Unknown conformance CLI flag: {other}")
  let (specPath, mainMod?, invariant?, maxSteps, traces, seedStart, timeoutMs, maxRssMb, implCmd, implArgs) ←
    parse "" none none 15 5 1 45000 1024 "" #[] args
  if specPath.isEmpty || implCmd.isEmpty then
    IO.eprintln "Usage: leanpoo-quint --conformance --spec <file.qnt> [--main <mod>] [--invariant <inv>] [--max-steps N] [--traces N] -- <impl-cmd> [args...]"
    return 2
  let t0 ← IO.monoMsNow
  let tmpDir ← runTempDirPath "leanpoo-conformance"
  let policy : GuardPolicy := { timeoutMs := timeoutMs, maxRssMb := maxRssMb, rayonThreads := 1 }
  let mut verdicts : Array TraceReplayVerdict := #[]
  let mut peakRssMb : Nat := 0
  try
    for idx in [0:traces] do
      let seed := seedStart + idx
      let itfFile := tmpDir / s!"trace-{idx}.itf.json"
      let mut qArgs : Array String :=
        #["run", s!"--max-steps={maxSteps}", "--max-samples=1",
          s!"--seed={seed}", s!"--out-itf={itfFile}"]
      if let some m := mainMod? then
        qArgs := qArgs.push s!"--main={m}"
      if let some inv := invariant? then
        qArgs := qArgs.push s!"--invariant={inv}"
      qArgs := qArgs.push specPath
      let qOut ← runGuardedProcess policy "quint" qArgs
      if qOut.peakRssMb > peakRssMb then peakRssMb := qOut.peakRssMb
      let itfExists ← itfFile.pathExists
      if qOut.exitCode != 0 || qOut.timedOut || qOut.oomKilled || !itfExists then
        IO.eprintln s!"[CONFORMANCE-GEN-FAIL] trace={idx} seed={seed} rc={qOut.exitCode}"
        if !qOut.stderr.isEmpty then IO.eprintln qOut.stderr
        if !qOut.stdout.isEmpty then IO.eprintln qOut.stdout
        verdicts := verdicts.push
          { traceIndex := idx, quintGenerated := false, implExitZero := false,
            timedOut := qOut.timedOut, oomKilled := qOut.oomKilled }
      else
        let iOut ← runGuardedProcess policy implCmd (implArgs.push itfFile.toString)
        if iOut.peakRssMb > peakRssMb then peakRssMb := iOut.peakRssMb
        let ok := iOut.exitCode == 0 && !iOut.timedOut && !iOut.oomKilled
        if !ok then
          IO.eprintln s!"[CONFORMANCE-DIVERGENCE] trace={idx} seed={seed} rc={iOut.exitCode}"
          if !iOut.stdout.isEmpty then IO.eprintln iOut.stdout
          if !iOut.stderr.isEmpty then IO.eprintln iOut.stderr
        verdicts := verdicts.push
          { traceIndex := idx, quintGenerated := true, implExitZero := ok,
            timedOut := iOut.timedOut, oomKilled := iOut.oomKilled }
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()
  let vList := verdicts.toList
  let passedCount := (vList.filter TraceReplayVerdict.conforms).length
  let failedCount := vList.length - passedCount
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_CONFORMANCE_SUMMARY spec={specPath} traces={vList.length} passed={passedCount} failed={failedCount} peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  pure (if conformanceCampaignPassed vList then 0 else 1)

/-! ## 3. Guarded Fault-Injection Runner (`--fault-check`) -/

/-- Parse a tab-separated fault manifest file where each non-empty, non-comment
line has 3 tab-separated columns: `testName<TAB>originalSnippet<TAB>mutantSnippet`. -/
def parseFaultManifest (content : String) : List (String × String × String) :=
  content.splitOn "\n" |>.filterMap fun raw =>
    let ln := raw.trimAscii.toString
    if ln.isEmpty || ln.startsWith "#" then none
    else
      match raw.splitOn "\t" with
      | [caseName, orig, mutStr] =>
          if caseName.isEmpty || orig.isEmpty then none
          else some (caseName.trimAscii.toString, orig, mutStr)
      | _ => none

/-- Execute one guarded fault-injection campaign against an existing `.qnt` spec:
verifies the intact baseline passes under `ProcessGuard`, then injects every
fault in an isolated temporary directory copy and verifies every fault is killed. -/
def runFaultCheckCli (args : List String) : IO UInt32 := do
  let rec parse (specPath manifestPath pattern : String) (backend : String)
      (timeoutMs maxRssMb : Nat) :
      List String → IO (String × String × String × String × Nat × Nat)
    | [] => pure (specPath, manifestPath, pattern, backend, timeoutMs, maxRssMb)
    | "--fault-check" :: rest => parse specPath manifestPath pattern backend timeoutMs maxRssMb rest
    | "--spec" :: v :: rest => parse v manifestPath pattern backend timeoutMs maxRssMb rest
    | "--manifest" :: v :: rest => parse specPath v pattern backend timeoutMs maxRssMb rest
    | "--match" :: v :: rest => parse specPath manifestPath v backend timeoutMs maxRssMb rest
    | "--backend" :: v :: rest => parse specPath manifestPath pattern v timeoutMs maxRssMb rest
    | "--timeout-ms" :: v :: rest =>
        parse specPath manifestPath pattern backend (v.toNat?.getD timeoutMs) maxRssMb rest
    | "--max-rss-mb" :: v :: rest =>
        parse specPath manifestPath pattern backend timeoutMs (v.toNat?.getD maxRssMb) rest
    | other :: _ => throw (IO.userError s!"Unknown fault-check CLI flag: {other}")
  let (specPath, manifestPath, pattern, backend, timeoutMs, maxRssMb) ←
    parse "" "" ".*Test$" "rust" 45000 1024 args
  if specPath.isEmpty || manifestPath.isEmpty then
    IO.eprintln "Usage: leanpoo-quint --fault-check --spec <file.qnt> --manifest <faults.tsv> [--match <regex>] [--backend rust|typescript]"
    return 2
  let t0 ← IO.monoMsNow
  let source ← IO.FS.readFile (System.FilePath.mk specPath)
  let manifestTxt ← IO.FS.readFile (System.FilePath.mk manifestPath)
  let faults := parseFaultManifest manifestTxt
  let policy : GuardPolicy := { timeoutMs := timeoutMs, maxRssMb := maxRssMb, rayonThreads := 1 }
  let baseOut ← runGuardedProcess policy "quint"
    #["test", s!"--backend={backend}", "--match", pattern, specPath]
  let baselineOk := baseOut.exitCode == 0 && !baseOut.timedOut && !baseOut.oomKilled
  let mut peakRssMb := baseOut.peakRssMb
  if !baselineOk then
    IO.eprintln s!"[FAULT-BASELINE-FAIL] {specPath}"
    if !baseOut.stdout.isEmpty then IO.eprintln baseOut.stdout
    if !baseOut.stderr.isEmpty then IO.eprintln baseOut.stderr
    return 1
  let specFp := System.FilePath.mk specPath
  let specDir := specFp.parent.getD (System.FilePath.mk ".")
  let specName := specFp.fileName.getD "spec.qnt"
  let tmpDir ← runTempDirPath "leanpoo-faults"
  let mut verdicts : Array FaultCaseVerdict := #[]
  try
    -- Copy sibling `.qnt` files from `specDir` so relative imports resolve identically.
    let entries ← specDir.readDir
    for e in entries do
      if e.fileName.endsWith ".qnt" then
        let txt ← IO.FS.readFile e.path
        IO.FS.writeFile (tmpDir / e.fileName) txt
    let targetCopy := tmpDir / specName
    for (caseName, orig, mutStr) in faults do
      match applyUniqueFault source orig mutStr with
      | none =>
          IO.eprintln s!"[FAULT-ANCHOR-ERROR] case={caseName} occurrences={countOccurrences source orig}"
          verdicts := verdicts.push { caseName := caseName, uniqueAnchor := false, oracleRejectedFault := false }
      | some mutated =>
          IO.FS.writeFile targetCopy mutated
          let mOut ← runGuardedProcess policy "quint"
            #["test", s!"--backend={backend}", "--match", s!"^{caseName}$", targetCopy.toString]
          if mOut.peakRssMb > peakRssMb then peakRssMb := mOut.peakRssMb
          let killed := mOut.exitCode != 0 && !mOut.timedOut && !mOut.oomKilled
          if !killed then
            IO.eprintln s!"[MUTANT-SURVIVED] case={caseName} mutant={mutStr}"
          verdicts := verdicts.push
            { caseName := caseName, uniqueAnchor := true, oracleRejectedFault := killed,
              timedOut := mOut.timedOut, oomKilled := mOut.oomKilled }
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()
  let vList := verdicts.toList
  let killedCount := (vList.filter FaultCaseVerdict.killed).length
  let survivedCount := vList.length - killedCount
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_FAULT_CHECK_SUMMARY spec={specPath} total={vList.length} killed={killedCount} survived={survivedCount} peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  pure (if faultCampaignPassed baselineOk vList then 0 else 1)

end LeanPoo.Quint
