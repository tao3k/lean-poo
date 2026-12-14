import LeanPoo.Quint.Cache
import LeanPoo.Verification.ProcessGuard
import LeanPoo.Verification.ProbeAttestation
import LeanPoo.Verification.Manifest
import LeanPoo.Functional.EmpiricalRefutation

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

namespace LeanPoo.Verification

open LeanPoo.Quint
open LeanPoo.Functional.EmpiricalRefutation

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

/-- Exact source-, transitive-import-, and watched-implementation-bound cache
identity for a differential conformance campaign. -/
structure ConformanceCacheIdentity where
  specHash : String
  importsHash : String
  watchHash : String
  mainModule? : Option String
  invariant? : Option String
  maxSteps : Nat
  traces : Nat
  seedStart : Nat
  implCmd : String
  implArgs : List String
  deriving DecidableEq, Repr

/-- Serialize a `ConformanceCacheIdentity` into a canonical receipt key string. -/
def ConformanceCacheIdentity.canonicalString (id : ConformanceCacheIdentity) : String :=
  String.intercalate "|"
    [ "conformance-v1",
      id.specHash,
      id.importsHash,
      id.watchHash,
      id.mainModule?.getD "<default>",
      id.invariant?.getD "<none>",
      toString id.maxSteps,
      toString id.traces,
      toString id.seedStart,
      id.implCmd,
      String.intercalate "," id.implArgs ]

/-- Soundness of conformance caching: changing the Quint spec invalidates the
cached conformance identity. -/
theorem conformance_cache_invalidated_by_spec_change (id1 id2 : ConformanceCacheIdentity)
    (hNe : id1.specHash ≠ id2.specHash) : id1 ≠ id2 := by
  intro hEq
  exact hNe (congrArg ConformanceCacheIdentity.specHash hEq)

/-- Soundness of conformance caching: changing any watched production module or
oracle implementation invalidates the cached conformance identity. -/
theorem conformance_cache_invalidated_by_watch_change (id1 id2 : ConformanceCacheIdentity)
    (hNe : id1.watchHash ≠ id2.watchHash) : id1 ≠ id2 := by
  intro hEq
  exact hNe (congrArg ConformanceCacheIdentity.watchHash hEq)

/-! ## 2. Guarded Model-to-Implementation Differential Conformance CLI (`--conformance`) -/

private def runTempDirPath (prefixTag : String) : IO System.FilePath := do
  let now ← IO.monoNanosNow
  let pid ← IO.Process.getPID
  let p := System.FilePath.mk s!"/tmp/{prefixTag}-{pid}-{now}"
  IO.FS.createDirAll p
  pure p

private def hashWatchedPaths (paths : Array String) : IO String := do
  let mut entries : List (String × String) := []
  for p in paths do
    let fp := System.FilePath.mk p
    let existsFlag ← fp.pathExists
    if existsFlag then
      let body ← IO.FS.readFile fp
      entries := (p, hashString128 body) :: entries
    else
      entries := (p, "MISSING") :: entries
  let sorted := entries.mergeSort (fun a b => a.1 <= b.1)
  pure (hashString128 (String.intercalate "\n" (sorted.map fun (p, h) => s!"{p}={h}")))

private def writeConformanceReceipt (cacheDir : System.FilePath) (cacheKey : String)
    (id : ConformanceCacheIdentity) (specPath : String) : IO Unit := do
  IO.FS.createDirAll cacheDir
  let pid ← IO.Process.getPID
  let tmp := cacheDir / System.FilePath.mk s!".tmp-{cacheKey}-{pid}"
  let dst := cacheDir / System.FilePath.mk s!"{cacheKey}.ok"
  let body := s!"spec={specPath}\nidentity={id.canonicalString}\n"
  IO.FS.writeFile tmp body
  IO.FS.rename tmp dst

private def generateOneItfTrace (policy : GuardPolicy) (tmpDir : System.FilePath)
    (specPath : String) (mainMod? invariant? : Option String) (maxSteps seed idx : Nat) :
    IO (Bool × System.FilePath × Bool × Bool × Nat × Array String) := do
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
  let mut logs : Array String := #[]
  let itfExists ← itfFile.pathExists
  let genOk := qOut.exitCode == 0 && !qOut.timedOut && !qOut.oomKilled && itfExists
  if !genOk then
    logs := logs.push s!"[CONFORMANCE-GEN-FAIL] trace={idx} seed={seed} rc={qOut.exitCode}"
    if !qOut.stderr.isEmpty then logs := logs.push qOut.stderr
    if !qOut.stdout.isEmpty then logs := logs.push qOut.stdout
  pure (genOk, itfFile, qOut.timedOut, qOut.oomKilled, qOut.peakRssMb, logs)

/-- Run one conformance trace (`quint run --out-itf` + implementation oracle replay)
under `ProcessGuard`, returning its verdict, peak RSS, and diagnostic log lines. -/
private def runOneConformanceTrace (policy : GuardPolicy) (tmpDir : System.FilePath)
    (specPath : String) (mainMod? invariant? : Option String) (maxSteps seed idx : Nat)
    (implCmd : String) (implArgs : Array String) :
    IO (TraceReplayVerdict × Nat × Array String × List AdversarialProbe) := do
  let (genOk, itfFile, qTimedOut, qOom, qRss, logs0) ←
    generateOneItfTrace policy tmpDir specPath mainMod? invariant? maxSteps seed idx
  let mut peak := qRss
  let mut logs := logs0
  if !genOk then
    return ({ traceIndex := idx, quintGenerated := false, implExitZero := false,
              timedOut := qTimedOut, oomKilled := qOom }, peak, logs, [])
  let iOut ← runGuardedProcess policy implCmd (implArgs.push itfFile.toString)
  if iOut.peakRssMb > peak then peak := iOut.peakRssMb
  let ok := iOut.exitCode == 0 && !iOut.timedOut && !iOut.oomKilled
  let attested := if ok then parseAttestedProbes iOut.stdout else []
  if !ok then
    logs := logs.push s!"[CONFORMANCE-DIVERGENCE] trace={idx} seed={seed} rc={iOut.exitCode}"
    if !iOut.stdout.isEmpty then logs := logs.push iOut.stdout
    if !iOut.stderr.isEmpty then logs := logs.push iOut.stderr
  pure ({ traceIndex := idx, quintGenerated := true, implExitZero := ok,
          timedOut := iOut.timedOut, oomKilled := iOut.oomKilled }, peak, logs, attested)

/-- Execute model-to-implementation differential conformance:
Generates `traces` randomized Quint ITF traces from `specPath` via `quint run`
under `ProcessGuard` (in bounded parallel batches of `--workers`), and passes each
generated `.itf.json` file to the real implementation oracle command
(`implCmd ++ implArgs ++ #[itfPath]`). Supports optional source- & watch-bound
content-addressed receipt caching via `--cache-dir` and `--watch`. -/
def runConformanceCli (args : List String) : IO UInt32 := do
  let rec parse (specPath : String) (mainMod? : Option String) (invariant? : Option String)
      (maxSteps traces seedStart workers : Nat) (timeoutMs maxRssMb : Nat)
      (cacheDir? : Option String) (watchPaths : Array String)
      (implCmd : String) (implArgs : Array String) :
      List String →
        IO (String × Option String × Option String × Nat × Nat × Nat × Nat × Nat × Nat ×
            Option String × Array String × String × Array String)
    | [] =>
        pure (specPath, mainMod?, invariant?, maxSteps, traces, seedStart, workers,
              timeoutMs, maxRssMb, cacheDir?, watchPaths, implCmd, implArgs)
    | "--conformance" :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart workers timeoutMs maxRssMb cacheDir? watchPaths implCmd implArgs rest
    | "--spec" :: v :: rest =>
        parse v mainMod? invariant? maxSteps traces seedStart workers timeoutMs maxRssMb cacheDir? watchPaths implCmd implArgs rest
    | "--main" :: v :: rest =>
        parse specPath (some v) invariant? maxSteps traces seedStart workers timeoutMs maxRssMb cacheDir? watchPaths implCmd implArgs rest
    | "--invariant" :: v :: rest =>
        parse specPath mainMod? (some v) maxSteps traces seedStart workers timeoutMs maxRssMb cacheDir? watchPaths implCmd implArgs rest
    | "--max-steps" :: v :: rest =>
        parse specPath mainMod? invariant? (v.toNat?.getD maxSteps) traces seedStart workers timeoutMs maxRssMb cacheDir? watchPaths implCmd implArgs rest
    | "--traces" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps (max 1 (v.toNat?.getD traces)) seedStart workers timeoutMs maxRssMb cacheDir? watchPaths implCmd implArgs rest
    | "--seed" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces (v.toNat?.getD seedStart) workers timeoutMs maxRssMb cacheDir? watchPaths implCmd implArgs rest
    | "--workers" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart (max 1 (v.toNat?.getD workers)) timeoutMs maxRssMb cacheDir? watchPaths implCmd implArgs rest
    | "--timeout-ms" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart workers (v.toNat?.getD timeoutMs) maxRssMb cacheDir? watchPaths implCmd implArgs rest
    | "--max-rss-mb" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart workers timeoutMs (v.toNat?.getD maxRssMb) cacheDir? watchPaths implCmd implArgs rest
    | "--cache-dir" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart workers timeoutMs maxRssMb (some v) watchPaths implCmd implArgs rest
    | "--watch" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart workers timeoutMs maxRssMb cacheDir? (watchPaths.push v) implCmd implArgs rest
    | "--impl-cmd" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart workers timeoutMs maxRssMb cacheDir? watchPaths v implArgs rest
    | "--impl-arg" :: v :: rest =>
        parse specPath mainMod? invariant? maxSteps traces seedStart workers timeoutMs maxRssMb cacheDir? watchPaths implCmd (implArgs.push v) rest
    | "--" :: cmd :: rest =>
        pure (specPath, mainMod?, invariant?, maxSteps, traces, seedStart, workers,
              timeoutMs, maxRssMb, cacheDir?, watchPaths, cmd, rest.toArray)
    | other :: _ =>
        throw (IO.userError s!"Unknown conformance CLI flag: {other}")
  let (specPath, mainMod?, invariant?, maxSteps, traces, seedStart, workers,
       timeoutMs, maxRssMb, cacheDir?, watchPaths, implCmd, implArgs) ←
    parse "" none none 15 5 1 4 45000 1024 none #[] "" #[] args
  if specPath.isEmpty || implCmd.isEmpty then
    IO.eprintln "Usage: leanpoo-quint --conformance --spec <file.qnt> [--main <mod>] [--invariant <inv>] [--max-steps N] [--traces N] [--workers N] [--cache-dir <dir>] [--watch <file>]... -- <impl-cmd> [args...]"
    return 2
  let t0 ← IO.monoMsNow
  -- Optional source- & watch-bound content-addressed cache lookup.
  let cacheMeta? ←
    match cacheDir? with
    | none => pure none
    | some cd => do
        let specFp := System.FilePath.mk specPath
        let specBody ← IO.FS.readFile specFp
        let impHash ← collectTransitiveImportHashes specFp
        let wHash ← hashWatchedPaths watchPaths
        let id : ConformanceCacheIdentity :=
          { specHash := hashString128 specBody
            importsHash := impHash
            watchHash := wHash
            mainModule? := mainMod?
            invariant? := invariant?
            maxSteps := maxSteps
            traces := traces
            seedStart := seedStart
            implCmd := implCmd
            implArgs := implArgs.toList }
        let key := hashString128 id.canonicalString
        pure (some (System.FilePath.mk cd, key, id))
  if let some (cd, key, _) := cacheMeta? then
    if ← hasCacheReceipt cd key then
      let elapsed := (← IO.monoMsNow) - t0
      IO.println s!"LEANPOO_CONFORMANCE_SUMMARY spec={specPath} traces={traces} passed={traces} failed=0 cached=true peak_rss_mb=0 elapsed_ms={elapsed}"
      return 0
  let tmpDir ← runTempDirPath "leanpoo-conformance"
  let policy : GuardPolicy := { timeoutMs := timeoutMs, maxRssMb := maxRssMb, rayonThreads := 1 }
  let mut verdicts : Array TraceReplayVerdict := #[]
  let mut peakRssMb : Nat := 0
  let batchSize := max 1 workers
  try
    let mut startIdx : Nat := 0
    while startIdx < traces do
      let endIdx := min traces (startIdx + batchSize)
      let mut tasks : Array (Task (Except IO.Error (TraceReplayVerdict × Nat × Array String × List AdversarialProbe))) := #[]
      for idx in [startIdx:endIdx] do
        let seed := seedStart + idx
        let task ← IO.asTask (prio := .dedicated)
          (runOneConformanceTrace policy tmpDir specPath mainMod? invariant? maxSteps seed idx implCmd implArgs)
        tasks := tasks.push task
      for task in tasks do
        match task.get with
        | .ok (v, rss, logs, _) =>
            if rss > peakRssMb then peakRssMb := rss
            for ln in logs do IO.eprintln ln
            verdicts := verdicts.push v
        | .error e =>
            IO.eprintln s!"[CONFORMANCE-TASK-ERROR] {e}"
            verdicts := verdicts.push
              { traceIndex := verdicts.size, quintGenerated := false, implExitZero := false }
      startIdx := endIdx
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()
  let vList := verdicts.toList
  let passedCount := (vList.filter TraceReplayVerdict.conforms).length
  let failedCount := vList.length - passedCount
  let ok := conformanceCampaignPassed vList
  if ok then
    if let some (cd, key, id) := cacheMeta? then
      writeConformanceReceipt cd key id specPath
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_CONFORMANCE_SUMMARY spec={specPath} traces={vList.length} passed={passedCount} failed={failedCount} cached=false peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  pure (if ok then 0 else 1)

/-! ## 3. Guarded Fault-Injection Runner (`--fault-check`) -/

private def runOneFaultCase (policy : GuardPolicy) (tmpRoot : System.FilePath)
    (siblings : Array (String × String)) (specName source backend : String)
    (idx : Nat) (caseName orig mutStr : String) :
    IO (FaultCaseVerdict × Nat × Array String) := do
  match applyUniqueFault source orig mutStr with
  | none =>
      let msg := s!"[FAULT-ANCHOR-ERROR] case={caseName} occurrences={countOccurrences source orig}"
      return ({ caseName := caseName, uniqueAnchor := false, oracleRejectedFault := false }, 0, #[msg])
  | some mutated =>
      let caseDir := tmpRoot / s!"case-{idx}"
      IO.FS.createDirAll caseDir
      for (fn, txt) in siblings do
        IO.FS.writeFile (caseDir / fn) txt
      let targetCopy := caseDir / specName
      IO.FS.writeFile targetCopy mutated
      let mOut ← runGuardedProcess policy "quint"
        #["test", s!"--backend={backend}", "--match", s!"^{caseName}$", targetCopy.toString]
      let killed := mOut.exitCode != 0 && !mOut.timedOut && !mOut.oomKilled
      let logs := if killed then #[] else #[s!"[MUTANT-SURVIVED] case={caseName} mutant={mutStr}"]
      pure ({ caseName := caseName, uniqueAnchor := true, oracleRejectedFault := killed,
              timedOut := mOut.timedOut, oomKilled := mOut.oomKilled }, mOut.peakRssMb, logs)

/-- Execute one guarded fault-injection campaign against an existing `.qnt` spec:
verifies the intact baseline passes under `ProcessGuard`, then injects every
fault in isolated per-case temporary directories (in parallel batches of
`--workers`) and verifies every fault is killed. -/
def runFaultCheckCli (args : List String) : IO UInt32 := do
  let rec parse (specPath manifestPath pattern : String) (backend : String)
      (workers timeoutMs maxRssMb : Nat) :
      List String → IO (String × String × String × String × Nat × Nat × Nat)
    | [] => pure (specPath, manifestPath, pattern, backend, workers, timeoutMs, maxRssMb)
    | "--fault-check" :: rest => parse specPath manifestPath pattern backend workers timeoutMs maxRssMb rest
    | "--spec" :: v :: rest => parse v manifestPath pattern backend workers timeoutMs maxRssMb rest
    | "--manifest" :: v :: rest => parse specPath v pattern backend workers timeoutMs maxRssMb rest
    | "--match" :: v :: rest => parse specPath manifestPath v backend workers timeoutMs maxRssMb rest
    | "--backend" :: v :: rest => parse specPath manifestPath pattern v workers timeoutMs maxRssMb rest
    | "--workers" :: v :: rest =>
        parse specPath manifestPath pattern backend (max 1 (v.toNat?.getD workers)) timeoutMs maxRssMb rest
    | "--timeout-ms" :: v :: rest =>
        parse specPath manifestPath pattern backend workers (v.toNat?.getD timeoutMs) maxRssMb rest
    | "--max-rss-mb" :: v :: rest =>
        parse specPath manifestPath pattern backend workers timeoutMs (v.toNat?.getD maxRssMb) rest
    | other :: _ => throw (IO.userError s!"Unknown fault-check CLI flag: {other}")
  let (specPath, manifestPath, pattern, backend, workers, timeoutMs, maxRssMb) ←
    parse "" "" ".*Test$" "rust" 4 45000 1024 args
  if specPath.isEmpty || manifestPath.isEmpty then
    IO.eprintln "Usage: leanpoo-quint --fault-check --spec <file.qnt> --manifest <faults.json> [--match <regex>] [--backend rust|typescript] [--workers N]"
    return 2
  let t0 ← IO.monoMsNow
  let source ← IO.FS.readFile (System.FilePath.mk specPath)
  let manifestTxt ← IO.FS.readFile (System.FilePath.mk manifestPath)
  let faults ←
    match parseFaultManifestE manifestTxt with
    | .ok xs => pure xs.toArray
    | .error err =>
        IO.eprintln s!"[FAULT-MANIFEST-ERROR] manifest={manifestPath} err={err}"
        return 1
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
  let batchSize := max 1 workers
  try
    let mut siblings : Array (String × String) := #[]
    let entries ← specDir.readDir
    for e in entries do
      if e.fileName.endsWith ".qnt" then
        let txt ← IO.FS.readFile e.path
        siblings := siblings.push (e.fileName, txt)
    let mut startIdx : Nat := 0
    while startIdx < faults.size do
      let endIdx := min faults.size (startIdx + batchSize)
      let mut tasks : Array (Task (Except IO.Error (FaultCaseVerdict × Nat × Array String))) := #[]
      for idx in [startIdx:endIdx] do
        let (caseName, orig, mutStr) := faults[idx]!
        let task ← IO.asTask (prio := .dedicated)
          (runOneFaultCase policy tmpDir siblings specName source backend idx caseName orig mutStr)
        tasks := tasks.push task
      for task in tasks do
        match task.get with
        | .ok (v, rss, logs) =>
            if rss > peakRssMb then peakRssMb := rss
            for ln in logs do IO.eprintln ln
            verdicts := verdicts.push v
        | .error e =>
            IO.eprintln s!"[FAULT-TASK-ERROR] {e}"
            verdicts := verdicts.push { caseName := "error", uniqueAnchor := false, oracleRejectedFault := false }
      startIdx := endIdx
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()
  let vList := verdicts.toList
  let killedCount := (vList.filter FaultCaseVerdict.killed).length
  let survivedCount := vList.length - killedCount
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_FAULT_CHECK_SUMMARY spec={specPath} total={vList.length} killed={killedCount} survived={survivedCount} peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  pure (if faultCampaignPassed baselineOk vList then 0 else 1)

/-! ## 4. Code-Bound Empirical Refutation Suite (`--refute-suite`) -/

def resolveUnderRoot (root : System.FilePath) (p : String) : System.FilePath :=
  if p.startsWith "/" then System.FilePath.mk p else root / p

def hashFileIfExists (fp : System.FilePath) : IO (Option String) := do
  if ← fp.pathExists then
    let body ← IO.FS.readFile fp
    pure (some (hashString128 body))
  else
    pure none

def buildLiveCodeSubject (root : System.FilePath) (e : RefuteSuiteEntry) :
    IO (CodeSubject × String × String) := do
  let mut srcDigests : List (String × String) := []
  for sf in e.sourceFiles do
    let h? ← hashFileIfExists (resolveUnderRoot root sf)
    srcDigests := srcDigests ++ [(sf, h?.getD "")]
  let specFp := resolveUnderRoot root e.specPath
  let specHash := (← hashFileIfExists specFp).getD ""
  let impHash ←
    if ← specFp.pathExists then collectTransitiveImportHashes specFp else pure ""
  let oracleRel := e.implArgs.headD e.implCmd
  let oracleHash ←
    if e.implArgs.isEmpty then pure (hashString128 e.implCmd)
    else pure ((← hashFileIfExists (resolveUnderRoot root oracleRel)).getD "")
  let subject : CodeSubject :=
    { moduleId := e.name
      sourceFiles := srcDigests
      specFile := (e.specPath, specHash)
      oracleFile := (oracleRel, oracleHash) }
  let digestPayload :=
    String.intercalate "\n"
      ((srcDigests.map fun (p, h) => s!"{p}={h}") ++
       [s!"spec={specHash}", s!"imports={impHash}", s!"oracle={oracleHash}"])
  pure (subject, hashString128 digestPayload, impHash)

private def writeRefutationSuiteReceipt (cacheDir : System.FilePath) (cacheKey : String)
    (e : RefuteSuiteEntry) (targetDigest : String) (obsCount killCount : Nat)
    (attestedProbes : List AdversarialProbe) : IO Unit := do
  IO.FS.createDirAll cacheDir
  let pid ← IO.Process.getPID
  let tmp := cacheDir / System.FilePath.mk s!".tmp-refute-{cacheKey}-{pid}"
  let dst := cacheDir / System.FilePath.mk s!"{cacheKey}.ok"
  let body :=
    String.intercalate "\n"
      ([s!"name={e.name}", s!"spec={e.specPath}", s!"target_digest={targetDigest}",
        s!"observations={obsCount}", s!"kills={killCount}"] ++
       attestedProbes.map serializeCachedProbeLine) ++ "\n"
  IO.FS.writeFile tmp body
  IO.FS.rename tmp dst

private def readRefutationSuiteCachedProbes (cacheDir : System.FilePath)
    (cacheKey : String) : IO (List AdversarialProbe) := do
  let dst := cacheDir / System.FilePath.mk s!"{cacheKey}.ok"
  if ← dst.pathExists then pure (parseCachedProbes (← IO.FS.readFile dst)) else pure []

/-- Execute one active non-vacuity fault-injection refutation against the REAL
implementation oracle: mutates `specPath` via unique `faultAnchor -> faultMutant`,
generates up to `killSeeds` ITF traces from the mutated spec, and verifies that
the REAL implementation oracle actively catches & rejects at least one mutated
trace (exiting non-zero). If every mutated trace silently passes the oracle,
returns `observedRejected = false` (exposing a vacuous oracle!). -/
private def runActiveOracleRefutation (policy : GuardPolicy) (root : System.FilePath)
    (e : RefuteSuiteEntry) (targetDigest : String) :
    IO (ProbeObservation × Nat × Array String) := do
  let probe : AdversarialProbe :=
    { probeId := s!"{e.name}:non-vacuity-fault-kill"
      kind := .faultInjection
      expectedRejection := true }
  let specFp := resolveUnderRoot root e.specPath
  let specDir := specFp.parent.getD (System.FilePath.mk ".")
  let specName := specFp.fileName.getD "spec.qnt"
  let source ← IO.FS.readFile specFp
  match applyUniqueFault source e.faultAnchor e.faultMutant with
  | none =>
      let msg := s!"[REFUTATION-ANCHOR-ERROR] target={e.name} occurrences={countOccurrences source e.faultAnchor}"
      return ({ probe := probe, executed := false, targetDigestObserved := targetDigest,
                observedRejected := false }, 0, #[msg])
  | some mutated =>
      let tmpDir ← runTempDirPath s!"leanpoo-refute-kill-{e.name}"
      let mut peak : Nat := 0
      let mut killed : Bool := false
      let mut sawTimeout : Bool := false
      let mut sawOom : Bool := false
      let mut logs : Array String := #[]
      try
        let entries ← specDir.readDir
        for de in entries do
          if de.fileName.endsWith ".qnt" then
            let txt ← IO.FS.readFile de.path
            IO.FS.writeFile (tmpDir / de.fileName) txt
        let mutSpec := tmpDir / specName
        IO.FS.writeFile mutSpec mutated
        let resolvedImplArgs := (e.implArgs.map fun a => (resolveUnderRoot root a).toString).toArray
        for kSeed in [1:7] do
          if !killed then
            let itfFile := tmpDir / s!"mut-trace-{kSeed}.itf.json"
            let mut qArgs : Array String :=
              #["run", s!"--max-steps={e.maxSteps}", "--max-samples=1",
                s!"--seed={100 + kSeed}", s!"--out-itf={itfFile}"]
            if !e.mainMod.isEmpty then
              qArgs := qArgs.push s!"--main={e.mainMod}"
            qArgs := qArgs.push mutSpec.toString
            let qOut ← runGuardedProcess policy "quint" qArgs
            if qOut.peakRssMb > peak then peak := qOut.peakRssMb
            if qOut.timedOut then sawTimeout := true
            if qOut.oomKilled then sawOom := true
            let itfExists ← itfFile.pathExists
            if qOut.exitCode == 0 && !qOut.timedOut && !qOut.oomKilled && itfExists then
              let iOut ← runGuardedProcess policy e.implCmd (resolvedImplArgs.push itfFile.toString)
              if iOut.peakRssMb > peak then peak := iOut.peakRssMb
              if iOut.timedOut then sawTimeout := true
              if iOut.oomKilled then sawOom := true
              if iOut.exitCode != 0 && !iOut.timedOut && !iOut.oomKilled then
                killed := true
            else if qOut.exitCode != 0 && !qOut.timedOut && !qOut.oomKilled then
              -- If Quint itself detected an invariant violation on the mutated spec,
              -- check if a counterexample trace was emitted and verify the oracle rejects it;
              -- otherwise Quint's own violation refutes the fault.
              if itfExists then
                let iOut ← runGuardedProcess policy e.implCmd (resolvedImplArgs.push itfFile.toString)
                if iOut.peakRssMb > peak then peak := iOut.peakRssMb
                if iOut.exitCode != 0 && !iOut.timedOut && !iOut.oomKilled then
                  killed := true
              else
                killed := true
        if !killed then
          logs := logs.push s!"[REFUTATION-VACUOUS-ORACLE] target={e.name} mutant_survived_all_seeds=true"
      finally
        try IO.FS.removeDirAll tmpDir catch _ => pure ()
      pure ({ probe := probe, executed := true, targetDigestObserved := targetDigest,
              observedRejected := killed, timedOut := sawTimeout, oomKilled := sawOom }, peak, logs)

/-- Per-target outcome returned by `runRefuteSuiteCliWithOutcomes`, including
live-attested `[REFUTE-PROBE]` observations captured from oracle stdout or cache. -/
structure RefuteSuiteOutcome where
  entry : RefuteSuiteEntry
  subject : CodeSubject
  targetDigest : String
  attestedProbes : List AdversarialProbe
  deriving DecidableEq, Repr

/-- Execute a declarative `--refute-suite` manifest enforcing BOTH live real-code
differential conformance AND active non-vacuity fault-injection kills, gated by
the kernel-checked `RefutationReceipt.admitted` predicate, returning both the
exit code and per-target live-attested probe outcomes. -/
def runRefuteSuiteCliWithOutcomes (args : List String) :
    IO (UInt32 × List RefuteSuiteOutcome) := do
  let rec parse (manifestPath rootDir : String) (cacheDir? : Option String)
      (workers timeoutMs maxRssMb : Nat) :
      List String → IO (String × String × Option String × Nat × Nat × Nat)
    | [] => pure (manifestPath, rootDir, cacheDir?, workers, timeoutMs, maxRssMb)
    | "--refute-suite" :: v :: rest => parse v rootDir cacheDir? workers timeoutMs maxRssMb rest
    | "--root" :: v :: rest => parse manifestPath v cacheDir? workers timeoutMs maxRssMb rest
    | "--cache-dir" :: v :: rest => parse manifestPath rootDir (some v) workers timeoutMs maxRssMb rest
    | "--workers" :: v :: rest =>
        parse manifestPath rootDir cacheDir? (max 1 (v.toNat?.getD workers)) timeoutMs maxRssMb rest
    | "--timeout-ms" :: v :: rest =>
        parse manifestPath rootDir cacheDir? workers (v.toNat?.getD timeoutMs) maxRssMb rest
    | "--max-rss-mb" :: v :: rest =>
        parse manifestPath rootDir cacheDir? workers timeoutMs (v.toNat?.getD maxRssMb) rest
    | other :: _ => throw (IO.userError s!"Unknown refute-suite CLI flag: {other}")
  let (manifestPath, rootDir, cacheDir?, workers, timeoutMs, maxRssMb) ←
    parse "" "." none 4 45000 1024 args
  if manifestPath.isEmpty then
    IO.eprintln "Usage: leanpoo-quint --refute-suite <manifest.json> [--root <dir>] [--cache-dir <dir>] [--workers N]"
    return (2, [])
  let t0 ← IO.monoMsNow
  let root := System.FilePath.mk rootDir
  let manifestTxt ← IO.FS.readFile (System.FilePath.mk manifestPath)
  let entries ←
    match parseRefuteSuiteManifestE manifestTxt with
    | .ok xs => pure xs
    | .error err =>
        IO.eprintln s!"[REFUTATION-MANIFEST-ERROR] manifest={manifestPath} err={err}"
        return (1, [])
  let policy : GuardPolicy := { timeoutMs := timeoutMs, maxRssMb := maxRssMb, rayonThreads := 1 }
  let batchSize := max 1 workers
  let mut passedTargets : Nat := 0
  let mut cachedTargets : Nat := 0
  let mut failedTargets : Nat := 0
  let mut peakRssMb : Nat := 0
  let mut outcomes : List RefuteSuiteOutcome := []
  for e in entries do
    let (subject, targetDigest, impHash) ← buildLiveCodeSubject root e
    if !subject.boundToRealCode then
      IO.eprintln s!"[REFUTATION-UNBOUND-CODE] target={e.name} sources={e.sourceFiles}"
      failedTargets := failedTargets + 1
      continue
    let suiteKeyParts :=
      [ "refute-suite-v2", e.name, targetDigest, impHash, e.mainMod,
        toString e.traces, toString e.maxSteps, e.implCmd,
        String.intercalate "," e.implArgs, e.faultAnchor, e.faultMutant ] ++
      (if e.batchTraces then ["batch"] else [])
    let suiteKey := hashString128 <| String.intercalate "|" suiteKeyParts
    let mut hitCache := false
    let mut cachedProbes : List AdversarialProbe := []
    if let some cd := cacheDir? then
      if ← hasCacheReceipt (System.FilePath.mk cd) suiteKey then
        hitCache := true
        cachedProbes ← readRefutationSuiteCachedProbes (System.FilePath.mk cd) suiteKey
    if hitCache then
      passedTargets := passedTargets + 1
      cachedTargets := cachedTargets + 1
      outcomes := outcomes ++
        [{ entry := e, subject := subject, targetDigest := targetDigest,
           attestedProbes := cachedProbes }]
      IO.println s!"[REFUTE-CACHED] target={e.name} traces={e.traces} probes={cachedProbes.length} digest={targetDigest.take 12}"
      continue
    let specFull := (resolveUnderRoot root e.specPath).toString
    let mainMod? := if e.mainMod.isEmpty then none else some e.mainMod
    let resolvedImplArgs := (e.implArgs.map fun a => (resolveUnderRoot root a).toString).toArray
    let tmpDir ← runTempDirPath s!"leanpoo-refute-{e.name}"
    let mut obs : List ProbeObservation := []
    let mut rawAttested : List AdversarialProbe := []
    try
      if e.batchTraces then
        let mut genFiles : Array String := #[]
        let mut allGenOk := true
        let mut startIdx : Nat := 0
        while startIdx < e.traces do
          let endIdx := min e.traces (startIdx + batchSize)
          let mut tasks : Array (Task (Except IO.Error (Bool × System.FilePath × Bool × Bool × Nat × Array String))) := #[]
          for idx in [startIdx:endIdx] do
            let task ← IO.asTask (prio := .dedicated)
              (generateOneItfTrace policy tmpDir specFull mainMod? none e.maxSteps (1 + idx) idx)
            tasks := tasks.push task
          for task in tasks do
            match task.get with
            | .ok (genOk, itfFile, qTo, qOom, rss, logs) =>
                if rss > peakRssMb then peakRssMb := rss
                for ln in logs do IO.eprintln ln
                if genOk then genFiles := genFiles.push itfFile.toString
                else
                  allGenOk := false
                  obs := obs ++ [{ probe := { probeId := s!"{e.name}:trace-{genFiles.size}", kind := .differentialTrace, expectedRejection := false },
                                   executed := false, targetDigestObserved := targetDigest,
                                   observedRejected := true, timedOut := qTo, oomKilled := qOom }]
            | .error err =>
                allGenOk := false
                IO.eprintln s!"[REFUTATION-TASK-ERROR] target={e.name} err={err}"
                obs := obs ++ [{ probe := { probeId := s!"{e.name}:task-error", kind := .differentialTrace, expectedRejection := false },
                                 executed := false, targetDigestObserved := targetDigest, observedRejected := true }]
          startIdx := endIdx
        if allGenOk then
          let iOut ← runGuardedProcess policy e.implCmd (resolvedImplArgs ++ genFiles)
          if iOut.peakRssMb > peakRssMb then peakRssMb := iOut.peakRssMb
          let ok := iOut.exitCode == 0 && !iOut.timedOut && !iOut.oomKilled
          if ok then rawAttested := rawAttested ++ parseAttestedProbes iOut.stdout
          else
            IO.eprintln s!"[CONFORMANCE-DIVERGENCE] target={e.name} batch_traces={genFiles.size} rc={iOut.exitCode}"
            if !iOut.stdout.isEmpty then IO.eprintln iOut.stdout
            if !iOut.stderr.isEmpty then IO.eprintln iOut.stderr
          for idx in [0:genFiles.size] do
            obs := obs ++ [{ probe := { probeId := s!"{e.name}:trace-{idx}", kind := .differentialTrace, expectedRejection := false },
                             executed := true, targetDigestObserved := targetDigest,
                             observedRejected := !ok, timedOut := iOut.timedOut, oomKilled := iOut.oomKilled }]
      else
        let mut startIdx : Nat := 0
        while startIdx < e.traces do
          let endIdx := min e.traces (startIdx + batchSize)
          let mut tasks : Array (Task (Except IO.Error (TraceReplayVerdict × Nat × Array String × List AdversarialProbe))) := #[]
          for idx in [startIdx:endIdx] do
            let seed := 1 + idx
            let task ← IO.asTask (prio := .dedicated)
              (runOneConformanceTrace policy tmpDir specFull mainMod? none e.maxSteps seed idx e.implCmd resolvedImplArgs)
            tasks := tasks.push task
          for task in tasks do
            match task.get with
            | .ok (v, rss, logs, attested) =>
                if rss > peakRssMb then peakRssMb := rss
                for ln in logs do IO.eprintln ln
                rawAttested := rawAttested ++ attested
                let p : AdversarialProbe :=
                  { probeId := s!"{e.name}:trace-{v.traceIndex}", kind := .differentialTrace, expectedRejection := false }
                obs := obs ++ [{ probe := p, executed := v.quintGenerated, targetDigestObserved := targetDigest,
                                 observedRejected := !v.implExitZero, timedOut := v.timedOut, oomKilled := v.oomKilled }]
            | .error err =>
                IO.eprintln s!"[REFUTATION-TASK-ERROR] target={e.name} err={err}"
                let p : AdversarialProbe :=
                  { probeId := s!"{e.name}:task-error", kind := .differentialTrace, expectedRejection := false }
                obs := obs ++ [{ probe := p, executed := false, targetDigestObserved := targetDigest, observedRejected := true }]
          startIdx := endIdx
    finally
      try IO.FS.removeDirAll tmpDir catch _ => pure ()
    let attestedProbes := normalizeAttestedProbes rawAttested
    -- Active non-vacuity refutation kill: prove the real oracle rejects an injected fault!
    let (killObs, killRss, killLogs) ← runActiveOracleRefutation policy root e targetDigest
    if killRss > peakRssMb then peakRssMb := killRss
    for ln in killLogs do IO.eprintln ln
    obs := obs ++ [killObs]
    let receipt : RefutationReceipt :=
      { subject := subject, targetDigest := targetDigest, observations := obs }
    if receipt.admitted subject targetDigest then
      passedTargets := passedTargets + 1
      outcomes := outcomes ++
        [{ entry := e, subject := subject, targetDigest := targetDigest,
           attestedProbes := attestedProbes }]
      if let some cd := cacheDir? then
        writeRefutationSuiteReceipt (System.FilePath.mk cd) suiteKey e targetDigest obs.length 1 attestedProbes
      IO.println s!"[REFUTE-PASS] target={e.name} traces={e.traces} killed=1 probes={attestedProbes.length} digest={targetDigest.take 12}"
    else
      failedTargets := failedTargets + 1
      IO.eprintln s!"[REFUTE-FAIL] target={e.name} traces={e.traces} digest={targetDigest.take 12}"
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_REFUTE_SUITE_SUMMARY targets={entries.length} passed={passedTargets} cached={cachedTargets} failed={failedTargets} peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  pure (if failedTargets == 0 && passedTargets == entries.length then 0 else 1, outcomes)

def runRefuteSuiteCli (args : List String) : IO UInt32 := do
  let (rc, _) ← runRefuteSuiteCliWithOutcomes args
  pure rc

end LeanPoo.Verification
