import LeanPoo.Verification.ConformanceModel
import LeanPoo.Verification.AdversarialSearch
import LeanPoo.Verification.ProcessGuard
import LeanPoo.Verification.ProbeAttestation
import LeanPoo.Verification.ManifestProto
import LeanPoo.Verification.RefinementPremises
import LeanPoo.Functional.EmpiricalRefutation

/-!
  Anti-Confirmation-Bias Verification Engine (`LeanPoo.Verification.Conformance`).

  Builds on the pure zero-IO verdicts and soundness theorems in
  `LeanPoo.Verification.ConformanceModel` with guarded live runners:
  1. **Model-to-Implementation Differential Conformance (`--conformance`)**:
     Generates concrete randomized ITF traces under `ProcessGuard` and replays
     them against a real implementation oracle command (single-trace or
     batched `--batch-traces`).
  2. **Guarded Fault-Injection & Vacuity Refutation (`--fault-manifest`)**:
     Applies unique expression faults in isolated temp copies under
     `ProcessGuard` + content-addressed caching, requiring the oracle to kill
     every injected mutant.
  3. **Code-Bound Empirical Refutation Suite (`--refute-suite`)**:
     Runs the full JSON suite with content-addressed receipt caching and live
     `[REFUTE-PROBE]` attestation harvesting.
-/

namespace LeanPoo.Verification

open LeanPoo.Quint
open LeanPoo.Functional.EmpiricalRefutation

/-! ## 1. Guarded Model-to-Implementation Differential Conformance CLI (`--conformance`) -/

private def runTempDirPath (prefixTag : String) : IO System.FilePath := do
  let now ← IO.monoNanosNow
  let pid ← IO.Process.getPID
  let p := System.FilePath.mk s!"/tmp/{prefixTag}-{pid}-{now}"
  IO.FS.createDirAll p
  pure p

/-- Recursively collect and hash all transitive local `(include "...")` /
`#include "..."` helpers referenced by an oracle file (cycle-safe via realPath). -/
partial def collectTransitiveOracleIncludeHashes (oracleFp : System.FilePath) :
    IO (List (String × String)) := do
  let rootNorm ←
    try IO.FS.realPath oracleFp
    catch _ => pure oracleFp
  let rootKey := rootNorm.toString
  let rec visit (queue : List (String × System.FilePath)) (seen : List String)
      (acc : List (String × String)) : IO (List (String × String)) := do
    match queue with
    | [] => pure acc
    | (label, cur) :: rest =>
        let norm ←
          try IO.FS.realPath cur
          catch _ => pure cur
        let key := norm.toString
        if seen.contains key then
          visit rest seen acc
        else
          let seen' := key :: seen
          if !(← cur.pathExists) then
            let acc' := if key == rootKey then acc else (label, "MISSING") :: acc
            visit rest seen' acc'
          else
            let body ← IO.FS.readFile cur
            let acc' := if key == rootKey then acc else (label, hashString128 body) :: acc
            let dir := cur.parent.getD (System.FilePath.mk ".")
            let nexts := (extractOracleIncludeTargets body).map fun rel => (rel, dir / System.FilePath.mk rel)
            visit (rest ++ nexts) seen' acc'
  visit [("", oracleFp)] [] []

/-- Hash an oracle file together with any transitively included local helpers.
Reduces identically to `hashFileIfExists` when the file has no local includes. -/
def hashOracleWithIncludes (fp : System.FilePath) : IO (Option String) := do
  if ← fp.pathExists then
    let body ← IO.FS.readFile fp
    let incHashes ← collectTransitiveOracleIncludeHashes fp
    pure (some (oracleBundleHash body incHashes))
  else
    pure none

private def hashWatchedPaths (paths : Array String) : IO String := do
  let mut entries : List (String × String) := []
  for p in paths do
    let fp := System.FilePath.mk p
    match ← hashOracleWithIncludes fp with
    | some h => entries := (p, h) :: entries
    | none => entries := (p, "MISSING") :: entries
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
    IO.eprintln "Usage: leanpoo-verify --conformance --spec <file.qnt> [--main <mod>] [--invariant <inv>] [--max-steps N] [--traces N] [--workers N] [--cache-dir <dir>] [--watch <file>]... -- <impl-cmd> [args...]"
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
  try
    let results ← runParallelQueue workers (Array.range traces) fun _ idx =>
      runOneConformanceTrace policy tmpDir specPath mainMod? invariant? maxSteps (seedStart + idx) idx implCmd implArgs
    for r in results do
      match r with
      | .ok (v, rss, logs, _) =>
          if rss > peakRssMb then peakRssMb := rss
          for ln in logs do IO.eprintln ln
          verdicts := verdicts.push v
      | .error e =>
          IO.eprintln s!"[CONFORMANCE-TASK-ERROR] {e}"
          verdicts := verdicts.push
            { traceIndex := verdicts.size, quintGenerated := false, implExitZero := false }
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
    IO.eprintln "Usage: leanpoo-verify --fault-check --spec <file.qnt> --manifest <faults.json> [--match <regex>] [--backend rust|typescript] [--workers N]"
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
  try
    let mut siblings : Array (String × String) := #[]
    let entries ← specDir.readDir
    for e in entries do
      if e.fileName.endsWith ".qnt" then
        let txt ← IO.FS.readFile e.path
        siblings := siblings.push (e.fileName, txt)
    let results ← runParallelQueue workers faults fun idx (caseName, orig, mutStr) =>
      runOneFaultCase policy tmpDir siblings specName source backend idx caseName orig mutStr
    for r in results do
      match r with
      | .ok (v, rss, logs) =>
          if rss > peakRssMb then peakRssMb := rss
          for ln in logs do IO.eprintln ln
          verdicts := verdicts.push v
      | .error e =>
          IO.eprintln s!"[FAULT-TASK-ERROR] {e}"
          verdicts := verdicts.push { caseName := "error", uniqueAnchor := false, oracleRejectedFault := false }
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

/-- Resolve an oracle/test CLI argument list against `root`, converting relative
file arguments that exist on disk under `root` to full paths while preserving
flags (`-q`, `--test`) and subcommands (`test`, `./...`) verbatim. -/
def resolveOracleArgs (root : System.FilePath) (args : List String) : IO (Array String) := do
  let mut out : Array String := #[]
  for a in args do
    if a.startsWith "-" || a.startsWith "/" then
      out := out.push a
    else
      let cand := root / a
      if ← cand.pathExists then
        out := out.push cand.toString
      else
        out := out.push a
  pure out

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
  let oracleRel := e.oracleRelPath
  let oracleHash ←
    if e.implArgs.isEmpty && e.oracleFile.isNone then pure (hashString128 e.implCmd)
    else pure ((← hashOracleWithIncludes (resolveUnderRoot root oracleRel)).getD "")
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

set_option genSizeOf false in
set_option genInjectivity false in
/-- Per-target outcome returned by `runRefuteSuiteCliWithOutcomes`, including
live-attested `[REFUTE-PROBE]` observations captured from oracle stdout or cache. -/
structure RefuteSuiteOutcome where
  entry : RefuteSuiteEntry
  subject : CodeSubject
  targetDigest : String
  attestedProbes : List AdversarialProbe
  effectiveProfile : RefutationProfile := RefutationProfile.balanced
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Full structured return payload of `runRefuteSuiteCliFull`. -/
structure RefuteSuiteRunResult where
  exitCode : UInt32
  outcomes : List RefuteSuiteOutcome
  profile : RefutationProfile
  timings : List TargetTiming
  exploratoryFindings : List ExploratoryFinding
  peakRssMb : Nat
  targetsTotal : Nat
  targetsPassed : Nat
  targetsCached : Nat
  targetsFailed : Nat
  filtered : Bool := false
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
private structure OneTargetExecResult where
  passed : Bool
  cached : Bool
  outcome? : Option RefuteSuiteOutcome
  findings : List ExploratoryFinding
  timing : TargetTiming
  stdoutLines : Array String
  stderrLines : Array String

private def executeOneUncachedTarget (policy : GuardPolicy) (root : System.FilePath)
    (cacheDir? : Option String) (profile : RefutationProfile) (innerWorkers : Nat)
    (e : RefuteSuiteEntry) (subject : CodeSubject) (targetDigest suiteKey : String) :
    IO OneTargetExecResult := do
  let tStart ← IO.monoMsNow
  let mut peakRssMb : Nat := 0
  let mut stdoutLines : Array String := #[]
  let mut stderrLines : Array String := #[]
  let specFull := (resolveUnderRoot root e.specPath).toString
  let mainMod? := if e.mainMod.isEmpty then none else some e.mainMod
  let resolvedImplArgs ← resolveOracleArgs root e.implArgs
  if e.kind == .nativeTest then
    let iOut ← runGuardedProcess policy e.implCmd resolvedImplArgs (some root)
    if iOut.peakRssMb > peakRssMb then peakRssMb := iOut.peakRssMb
    let baseOk := iOut.exitCode == 0 && !iOut.timedOut && !iOut.oomKilled
    let (quintObs, quintProbes, quintFindings, quintRss, quintLogs) ←
      if baseOk && e.specPath.endsWith ".qnt" then
        runDirectQuintSpecCheckWithProfile policy root e.name e.specPath e.mainMod
          e.adversarialGoals targetDigest profile innerWorkers
      else
        pure ([], [], [], 0, #[])
    if quintRss > peakRssMb then peakRssMb := quintRss
    stderrLines := stderrLines ++ quintLogs
    let quintOk := quintObs.all (ProbeObservation.satisfied targetDigest)
    let (attackObs, attackProbes, attackFindings, attackRss, attackLogs) ←
      if baseOk && quintOk then
        runAttackReplaysWithProfile policy root e.name e.implCmd resolvedImplArgs
          e.attackReplays targetDigest profile innerWorkers
      else
        pure ([], [], [], 0, #[])
    if attackRss > peakRssMb then peakRssMb := attackRss
    stderrLines := stderrLines ++ attackLogs
    let attacksOk := attackObs.all (ProbeObservation.satisfied targetDigest)
    let ok := baseOk && quintOk && attacksOk
    let findings := quintFindings ++ attackFindings
    let attestedProbes :=
      if ok then normalizeAttestedProbes (parseAttestedProbes iOut.stdout ++ quintProbes ++ attackProbes) else []
    let elapsed := (← IO.monoMsNow) - tStart
    if ok then
      if findings.isEmpty then
        if let some cd := cacheDir? then
          writeRefutationSuiteReceipt (System.FilePath.mk cd) suiteKey e targetDigest 1 0 attestedProbes
      stdoutLines := stdoutLines.push
        s!"[REFUTE-NATIVE-PASS] target={e.name} profile={profile.name} cmd={e.implCmd} probes={attestedProbes.length} findings={findings.length} digest={targetDigest.take 12}"
      return { passed := true, cached := false,
               outcome? := some { entry := e, subject := subject, targetDigest := targetDigest, attestedProbes := attestedProbes, effectiveProfile := profile },
               findings := findings,
               timing := { target := e.name, cached := false, elapsedMs := elapsed, peakRssMb := peakRssMb, profile := profile.name },
               stdoutLines, stderrLines }
    else
      stderrLines := stderrLines.push
        s!"[REFUTE-NATIVE-FAIL] target={e.name} profile={profile.name} cmd={e.implCmd} rc={iOut.exitCode} digest={targetDigest.take 12}"
      if !iOut.stdout.isEmpty then stderrLines := stderrLines.push iOut.stdout
      if !iOut.stderr.isEmpty then stderrLines := stderrLines.push iOut.stderr
      return { passed := false, cached := false, outcome? := none, findings := findings,
               timing := { target := e.name, cached := false, elapsedMs := elapsed, peakRssMb := peakRssMb, profile := profile.name },
               stdoutLines, stderrLines }
  let effTraces := scaleBudget e.traces profile.traceScalePct
  let tmpDir ← runTempDirPath s!"leanpoo-refute-{e.name}"
  let mut obs : List ProbeObservation := []
  let mut rawAttested : List AdversarialProbe := []
  try
    let idxs := Array.range effTraces
    if e.batchTraces then
      let genResults ← runParallelQueue innerWorkers idxs fun _ idx =>
        generateOneItfTrace policy tmpDir specFull mainMod? none e.maxSteps (1 + idx) idx
      let mut genFiles : Array String := #[]
      let mut allGenOk := true
      for r in genResults do
        match r with
        | .ok (genOk, itfFile, qTo, qOom, rss, logs) =>
            if rss > peakRssMb then peakRssMb := rss
            stderrLines := stderrLines ++ logs
            if genOk then genFiles := genFiles.push itfFile.toString
            else
              allGenOk := false
              obs := obs ++ [{ probe := { probeId := s!"{e.name}:trace-{genFiles.size}", kind := .differentialTrace, expectedRejection := false },
                               executed := false, targetDigestObserved := targetDigest,
                               observedRejected := true, timedOut := qTo, oomKilled := qOom }]
        | .error err =>
            allGenOk := false
            stderrLines := stderrLines.push s!"[REFUTATION-TASK-ERROR] target={e.name} err={err}"
            obs := obs ++ [{ probe := { probeId := s!"{e.name}:task-error", kind := .differentialTrace, expectedRejection := false },
                             executed := false, targetDigestObserved := targetDigest, observedRejected := true }]
      if allGenOk then
        let iOut ← runGuardedProcess policy e.implCmd (resolvedImplArgs ++ genFiles)
        if iOut.peakRssMb > peakRssMb then peakRssMb := iOut.peakRssMb
        let ok := iOut.exitCode == 0 && !iOut.timedOut && !iOut.oomKilled
        if ok then rawAttested := rawAttested ++ parseAttestedProbes iOut.stdout
        else
          stderrLines := stderrLines.push s!"[CONFORMANCE-DIVERGENCE] target={e.name} batch_traces={genFiles.size} rc={iOut.exitCode}"
          if !iOut.stdout.isEmpty then stderrLines := stderrLines.push iOut.stdout
          if !iOut.stderr.isEmpty then stderrLines := stderrLines.push iOut.stderr
        for idx in [0:genFiles.size] do
          obs := obs ++ [{ probe := { probeId := s!"{e.name}:trace-{idx}", kind := .differentialTrace, expectedRejection := false },
                           executed := true, targetDigestObserved := targetDigest,
                           observedRejected := !ok, timedOut := iOut.timedOut, oomKilled := iOut.oomKilled }]
    else
      let traceResults ← runParallelQueue innerWorkers idxs fun _ idx =>
        runOneConformanceTrace policy tmpDir specFull mainMod? none e.maxSteps (1 + idx) idx e.implCmd resolvedImplArgs
      for r in traceResults do
        match r with
        | .ok (v, rss, logs, attested) =>
            if rss > peakRssMb then peakRssMb := rss
            stderrLines := stderrLines ++ logs
            rawAttested := rawAttested ++ attested
            let p : AdversarialProbe :=
              { probeId := s!"{e.name}:trace-{v.traceIndex}", kind := .differentialTrace, expectedRejection := false }
            obs := obs ++ [{ probe := p, executed := v.quintGenerated, targetDigestObserved := targetDigest,
                             observedRejected := !v.implExitZero, timedOut := v.timedOut, oomKilled := v.oomKilled }]
        | .error err =>
            stderrLines := stderrLines.push s!"[REFUTATION-TASK-ERROR] target={e.name} err={err}"
            let p : AdversarialProbe :=
              { probeId := s!"{e.name}:task-error", kind := .differentialTrace, expectedRejection := false }
            obs := obs ++ [{ probe := p, executed := false, targetDigestObserved := targetDigest, observedRejected := true }]
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()
  let (goalObs, goalProbes, goalFindings, goalRss, goalLogs) ←
    runAdversarialGoalsWithProfile policy e.name specFull mainMod? e.implCmd resolvedImplArgs
      e.adversarialGoals targetDigest profile innerWorkers
  if goalRss > peakRssMb then peakRssMb := goalRss
  stderrLines := stderrLines ++ goalLogs
  obs := obs ++ goalObs
  let (attackObs, attackProbes, attackFindings, attackRss, attackLogs) ←
    runAttackReplaysWithProfile policy root e.name e.implCmd resolvedImplArgs
      e.attackReplays targetDigest profile innerWorkers
  if attackRss > peakRssMb then peakRssMb := attackRss
  stderrLines := stderrLines ++ attackLogs
  obs := obs ++ attackObs
  let attestedProbes := normalizeAttestedProbes (rawAttested ++ goalProbes ++ attackProbes)
  let (killObs, killRss, killLogs) ←
    runActiveOracleRefutation policy root e.name e.specPath e.mainMod e.faultAnchor e.faultMutant
      e.implCmd e.maxSteps resolvedImplArgs targetDigest
  if killRss > peakRssMb then peakRssMb := killRss
  stderrLines := stderrLines ++ killLogs
  obs := obs ++ [killObs]
  let findings := goalFindings ++ attackFindings
  let receipt : RefutationReceipt :=
    { subject := subject, targetDigest := targetDigest, observations := obs }
  let elapsed := (← IO.monoMsNow) - tStart
  if receipt.admitted subject targetDigest then
    if findings.isEmpty then
      if let some cd := cacheDir? then
        writeRefutationSuiteReceipt (System.FilePath.mk cd) suiteKey e targetDigest obs.length 1 attestedProbes
    stdoutLines := stdoutLines.push
      s!"[REFUTE-PASS] target={e.name} profile={profile.name} traces={effTraces} killed=1 probes={attestedProbes.length} findings={findings.length} digest={targetDigest.take 12}"
    pure { passed := true, cached := false,
           outcome? := some { entry := e, subject := subject, targetDigest := targetDigest, attestedProbes := attestedProbes, effectiveProfile := profile },
           findings := findings,
           timing := { target := e.name, cached := false, elapsedMs := elapsed, peakRssMb := peakRssMb, profile := profile.name },
           stdoutLines, stderrLines }
  else
    stderrLines := stderrLines.push s!"[REFUTE-FAIL] target={e.name} profile={profile.name} traces={effTraces} digest={targetDigest.take 12}"
    pure { passed := false, cached := false, outcome? := none, findings := findings,
           timing := { target := e.name, cached := false, elapsedMs := elapsed, peakRssMb := peakRssMb, profile := profile.name },
           stdoutLines, stderrLines }

/-- Execute a declarative `--refute-suite` manifest in parallel via a dynamic
work queue, honoring declarative `RefutationProfile` presets (`--profile`),
`NoisePolicy` triage, and kernel-checked `RefutationReceipt.admitted`. -/
def runRefuteSuiteCliFull (args : List String) : IO RefuteSuiteRunResult := do
  let rec parse (manifestPath rootDir : String) (cacheDir? profileName? : Option String)
      (targetFilters domainFilters : List String) (workers timeoutMs maxRssMb : Nat)
      (srcOv : SourceBindingOverrides) :
      List String → IO (String × String × Option String × Option String × List String × List String × Nat × Nat × Nat × SourceBindingOverrides)
    | [] => pure (manifestPath, rootDir, cacheDir?, profileName?, targetFilters.reverse, domainFilters.reverse, workers, timeoutMs, maxRssMb, srcOv)
    | "--refute-suite" :: v :: rest => parse v rootDir cacheDir? profileName? targetFilters domainFilters workers timeoutMs maxRssMb srcOv rest
    | "--root" :: v :: rest => parse manifestPath v cacheDir? profileName? targetFilters domainFilters workers timeoutMs maxRssMb srcOv rest
    | "--cache-dir" :: v :: rest => parse manifestPath rootDir (some v) profileName? targetFilters domainFilters workers timeoutMs maxRssMb srcOv rest
    | "--profile" :: v :: rest => parse manifestPath rootDir cacheDir? (some v) targetFilters domainFilters workers timeoutMs maxRssMb srcOv rest
    | "--target" :: v :: rest => parse manifestPath rootDir cacheDir? profileName? (v :: targetFilters) domainFilters workers timeoutMs maxRssMb srcOv rest
    | "--domain" :: v :: rest => parse manifestPath rootDir cacheDir? profileName? targetFilters (v :: domainFilters) workers timeoutMs maxRssMb srcOv rest
    | "--workers" :: v :: rest =>
        parse manifestPath rootDir cacheDir? profileName? targetFilters domainFilters (max 1 (v.toNat?.getD workers)) timeoutMs maxRssMb srcOv rest
    | "--timeout-ms" :: v :: rest =>
        parse manifestPath rootDir cacheDir? profileName? targetFilters domainFilters workers (v.toNat?.getD timeoutMs) maxRssMb srcOv rest
    | "--max-rss-mb" :: v :: rest =>
        parse manifestPath rootDir cacheDir? profileName? targetFilters domainFilters workers timeoutMs (v.toNat?.getD maxRssMb) srcOv rest
    | "--source-root" :: v :: rest =>
        parse manifestPath rootDir cacheDir? profileName? targetFilters domainFilters workers timeoutMs maxRssMb (applySourceRootArg srcOv v) rest
    | "--source-binding-file" :: v :: rest =>
        parse manifestPath rootDir cacheDir? profileName? targetFilters domainFilters workers timeoutMs maxRssMb { srcOv with bindingFile? := some v } rest
    | "--allow-branch-mismatch" :: rest =>
        parse manifestPath rootDir cacheDir? profileName? targetFilters domainFilters workers timeoutMs maxRssMb { srcOv with allowBranchMismatch := true } rest
    | other :: _ => throw (IO.userError s!"Unknown refute-suite CLI flag: {other}")
  let (manifestPath, rootDir, cacheDir?, profileName?, targetFilters, domainFilters, workers, timeoutMs, maxRssMb, srcOv) ←
    parse "" "." none none [] [] 4 45000 1024 {} args
  let isFiltered := !targetFilters.isEmpty || !domainFilters.isEmpty
  let emptyFail (rc : UInt32) : RefuteSuiteRunResult :=
    { exitCode := rc, outcomes := [], profile := RefutationProfile.balanced, timings := [],
      exploratoryFindings := [], peakRssMb := 0, targetsTotal := 0, targetsPassed := 0,
      targetsCached := 0, targetsFailed := 0, filtered := isFiltered }
  if manifestPath.isEmpty then
    IO.eprintln "Usage: leanpoo-verify --refute-suite <manifest.json> [--root <dir>] [--source-root [name=]<dir>] [--source-binding-file <tmp.json>] [--allow-branch-mismatch] [--cache-dir <dir>] [--profile <name>] [--target <name>...] [--domain <name>...] [--workers N]"
    return emptyFail 2
  let t0 ← IO.monoMsNow
  let root ← try IO.FS.realPath (System.FilePath.mk rootDir) catch _ => pure (System.FilePath.mk rootDir)
  let manifest ←
    match ← loadRefuteSuiteManifestProtoIO root manifestPath srcOv with
    | .ok m => pure m
    | .error err =>
        IO.eprintln s!"[REFUTATION-MANIFEST-ERROR] manifest={manifestPath} err={err}"
        return emptyFail 1
  if !(← runUnifiedSuitePremisesIO root manifest srcOv) then
    IO.eprintln s!"[REFUTATION-PREMISE-FAIL] manifest={manifestPath} whole-codebase refinement premises failed"
    return emptyFail 1
  let defaultProf ← match resolveRefutationProfile manifest.profiles manifest.defaultProfile with
    | .ok p => pure p | .error err => IO.eprintln s!"[REFUTATION-PROFILE-ERROR] manifest={manifestPath} err={err}"; return emptyFail 1
  let cliOverride? ← match profileName? with
    | none => pure none
    | some pn => match resolveRefutationProfile manifest.profiles pn with
        | .ok p => pure (some p) | .error err => IO.eprintln s!"[REFUTATION-PROFILE-ERROR] manifest={manifestPath} err={err}"; return emptyFail 1
  let profile := cliOverride?.getD defaultProf
  let effTargetFilters := if targetFilters.isEmpty then manifest.select.targets else targetFilters
  let effDomainFilters := if domainFilters.isEmpty then manifest.select.domains else domainFilters
  let isFiltered := !effTargetFilters.isEmpty || !effDomainFilters.isEmpty
  let byName ← match selectTargetsByNames RefuteSuiteEntry.name effTargetFilters manifest.entries with
    | .ok xs => pure xs | .error err => IO.eprintln s!"[REFUTATION-TARGET-FILTER-ERROR] manifest={manifestPath} err={err}"; return emptyFail 1
  let entries ← match selectTargetsByDomains RefuteSuiteEntry.domains effDomainFilters byName with
    | .ok xs => pure xs | .error err => IO.eprintln s!"[REFUTATION-DOMAIN-FILTER-ERROR] manifest={manifestPath} err={err}"; return emptyFail 1
  let policy : GuardPolicy := { timeoutMs := timeoutMs, maxRssMb := maxRssMb, rayonThreads := 1 }
  let mut preResults : Array (Option OneTargetExecResult) := Array.replicate entries.length none
  let mut uncachedJobs : Array (Nat × RefuteSuiteEntry × RefutationProfile × CodeSubject × String × String) := #[]
  let mut idx : Nat := 0
  for e in entries do
    let tProf := resolveTargetEffectiveProfile defaultProf manifest.domainProfiles e.domains e.profile? cliOverride?
    let profTag := tProf.suiteCacheTag
    let tChk ← IO.monoMsNow
    let (subject, targetDigest, impHash) ← buildLiveCodeSubject root e
    if !subject.boundToRealCode then
      let elapsed := (← IO.monoMsNow) - tChk
      preResults := preResults.set! idx (some
        { passed := false, cached := false, outcome? := none, findings := [],
          timing := { target := e.name, cached := false, elapsedMs := elapsed, peakRssMb := 0, profile := tProf.name },
          stdoutLines := #[], stderrLines := #[s!"[REFUTATION-UNBOUND-CODE] target={e.name} sources={e.sourceFiles}"] })
    else
      let attackHash ← hashAttackReplayInputs root e.attackReplays
      let suiteKeyParts :=
        [ "refute-suite-v2", e.name, targetDigest, impHash, e.mainMod,
          toString e.traces, toString e.maxSteps, e.implCmd,
          String.intercalate "," e.implArgs, e.faultAnchor, e.faultMutant ] ++
        (if e.kind == .nativeTest then ["kind:native-test"] else []) ++
        (if e.batchTraces then ["batch"] else []) ++
        (if e.adversarialGoals.isEmpty then []
         else ["goals:" ++ String.intercalate ";" (e.adversarialGoals.map AdversarialGoalSpec.canonicalString)]) ++
        (if e.attackReplays.isEmpty then [] else [s!"attacks:{attackHash}"]) ++
        (if profTag.isEmpty then [] else [s!"profile:{profTag}"])
      let suiteKey := hashString128 <| String.intercalate "|" suiteKeyParts
      let mut hitCache := false
      let mut cachedProbes : List AdversarialProbe := []
      if let some cd := cacheDir? then
        if ← hasCacheReceipt (System.FilePath.mk cd) suiteKey then
          hitCache := true
          cachedProbes ← readRefutationSuiteCachedProbes (System.FilePath.mk cd) suiteKey
      if hitCache then
        let elapsed := (← IO.monoMsNow) - tChk
        preResults := preResults.set! idx (some
          { passed := true, cached := true,
            outcome? := some { entry := e, subject := subject, targetDigest := targetDigest, attestedProbes := cachedProbes, effectiveProfile := tProf },
            findings := [],
            timing := { target := e.name, cached := true, elapsedMs := elapsed, peakRssMb := 0, profile := tProf.name },
            stdoutLines := #[s!"[REFUTE-CACHED] target={e.name} profile={tProf.name} traces={scaleBudget e.traces tProf.traceScalePct} probes={cachedProbes.length} digest={targetDigest.take 12}"],
            stderrLines := #[] })
      else
        uncachedJobs := uncachedJobs.push (idx, e, tProf, subject, targetDigest, suiteKey)
    idx := idx + 1
  if !uncachedJobs.isEmpty then
    let outerWorkers := min (max 1 workers) uncachedJobs.size
    let innerWorkers := max 1 (workers / outerWorkers)
    let execResults ← runParallelQueue outerWorkers uncachedJobs fun _ (_, e, tProf, subject, targetDigest, suiteKey) =>
      executeOneUncachedTarget policy root cacheDir? tProf innerWorkers e subject targetDigest suiteKey
    for jIdx in [0:uncachedJobs.size] do
      if h : jIdx < uncachedJobs.size then
        let (slot, e, tProf, _, _, _) := uncachedJobs[jIdx]
        match execResults[jIdx]? with
        | some (.ok r) => preResults := preResults.set! slot (some r)
        | some (.error err) =>
            preResults := preResults.set! slot (some
              { passed := false, cached := false, outcome? := none, findings := [],
                timing := { target := e.name, cached := false, elapsedMs := 0, peakRssMb := 0, profile := tProf.name },
                stdoutLines := #[], stderrLines := #[s!"[REFUTATION-TARGET-TASK-ERROR] target={e.name} err={err}"] })
        | none => pure ()
  let mut passedTargets : Nat := 0
  let mut cachedTargets : Nat := 0
  let mut failedTargets : Nat := 0
  let mut peakRssMb : Nat := 0
  let mut outcomes : List RefuteSuiteOutcome := []
  let mut timings : List TargetTiming := []
  let mut allFindings : List ExploratoryFinding := []
  for r? in preResults do
    if let some r := r? then
      if !r.passed || !r.findings.isEmpty then
        for ln in r.stderrLines do IO.eprintln ln
        for ln in r.stdoutLines do IO.println ln
      if r.timing.peakRssMb > peakRssMb then peakRssMb := r.timing.peakRssMb
      timings := timings ++ [r.timing]
      allFindings := allFindings ++ r.findings
      if r.passed then
        passedTargets := passedTargets + 1
        if r.cached then cachedTargets := cachedTargets + 1
        if let some o := r.outcome? then outcomes := outcomes ++ [o]
      else
        failedTargets := failedTargets + 1
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_REFUTE_SUITE_SUMMARY profile={profile.name} noise_policy={profile.noisePolicy.tag} targets={entries.length} passed={passedTargets} cached={cachedTargets} failed={failedTargets} exploratory_findings={allFindings.length} peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  let rc : UInt32 := if failedTargets == 0 && passedTargets == entries.length then 0 else 1
  pure { exitCode := rc, outcomes := outcomes, profile := profile, timings := timings,
         exploratoryFindings := allFindings, peakRssMb := peakRssMb,
         targetsTotal := entries.length, targetsPassed := passedTargets,
         targetsCached := cachedTargets, targetsFailed := failedTargets,
         filtered := isFiltered }

/-- Backwards-compatible wrapper returning `(exitCode, outcomes)`. -/
def runRefuteSuiteCliWithOutcomes (args : List String) :
    IO (UInt32 × List RefuteSuiteOutcome) := do
  let res ← runRefuteSuiteCliFull args
  pure (res.exitCode, res.outcomes)

def runRefuteSuiteCli (args : List String) : IO UInt32 := do
  let res ← runRefuteSuiteCliFull args
  pure res.exitCode

end LeanPoo.Verification
