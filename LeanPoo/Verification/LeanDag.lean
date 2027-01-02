import LeanPoo.Verification.LeanDagModel
import LeanPoo.Quint.Loader
import LeanPoo.Verification.ProcessGuard
import LeanPoo.Quint.Runner

/-!
  Content-addressed, `ProcessGuard`-protected Parallel Lean 4 Dependency-DAG
  Verifier, Incremental `.olean` Builder, and Whole-Repo Formal Coverage Auditor
  (`LeanPoo.Verification.LeanDag`).

  Builds on the pure zero-IO wave planner and cache theorems in
  `LeanPoo.Verification.LeanDagModel` with filesystem discovery, parallel
  `ProcessGuard`-bounded wave execution, incremental `.olean` emission, and
  unified whole-repo formal coverage auditing (`runFormalAuditCli`).
-/

namespace LeanPoo.Verification

open LeanPoo.Quint
open LeanPoo.Functional.ConstructionCache
open LeanPoo.Functional.Transformation

/-! ## 1. Filesystem Discovery, Closure Filtering & Parallel Guarded Executor -/

private def normalizeRelPath (p : String) : String :=
  if p.startsWith "./" then (p.drop 2).toString else p

private def relPathToLeanModule (relPath : String) : String × Bool :=
  let noExt := if relPath.endsWith ".lean" then (relPath.dropEnd 5).toString else relPath
  let segments := noExt.splitOn "/"
  let hasInvalidSeg := segments.any fun seg =>
    seg.isEmpty || seg.contains '-' || seg.contains ' '
  (String.intercalate "." segments, !hasInvalidSeg)

private partial def walkFilesWithExt (baseDir curRel ext : String) : IO (List String) := do
  let fullDir := if curRel.isEmpty then baseDir else s!"{baseDir}/{curRel}"
  if !(← System.FilePath.pathExists fullDir) then
    return []
  let entries ← System.FilePath.readDir fullDir
  let sorted := entries.toList.mergeSort (fun a b => a.fileName < b.fileName)
  let mut acc : Array String := #[]
  for entry in sorted do
    let name := entry.fileName
    if name.startsWith "." then
      continue
    let nextRel := if curRel.isEmpty then name else s!"{curRel}/{name}"
    let fullPath := System.FilePath.mk s!"{baseDir}/{nextRel}"
    if ← fullPath.isDir then
      let sub ← walkFilesWithExt baseDir nextRel ext
      for s in sub do
        acc := acc.push s
    else if name.endsWith ext then
      acc := acc.push nextRel
  pure acc.toList

/-- Compute a fast per-module metadata fingerprint `(byteSize, mtimeSec, mtimeNsec)`
for each external module actually imported by the selected Lean files. Files that
import only built-in `Init`/`Std`/`Lean` receive `"builtin"` so rebuilding
unrelated upstream libraries never invalidates standalone proofs. -/
private def fingerprintImportedExternals (leanPaths : List String)
    (nodes : List LeanNode) : IO (Std.HashMap String String) := do
  let mut localSet : Std.HashSet String := {}
  for nd in nodes do
    localSet := localSet.insert nd.moduleName
  let mut fpMap : Std.HashMap String String := {}
  for nd in nodes do
    for imp in nd.imports do
      if !localSet.contains imp && !fpMap.contains imp then
        let relOlean := String.intercalate "/" (imp.splitOn ".") ++ ".olean"
        let mut found : Option String := none
        for dir in leanPaths do
          if found.isNone then
            let p := System.FilePath.mk s!"{dir}/{relOlean}"
            if ← p.pathExists then
              try
                let md ← p.metadata
                found := some s!"{imp}:{md.byteSize}:{md.modified.sec}:{md.modified.nsec}"
              catch _ =>
                found := some s!"{imp}:err"
        if let some fp := found then
          fpMap := fpMap.insert imp fp
  pure fpMap

/-- Check whether `modName` is a built-in Lean/Std module or has a compiled
`.olean` on one of the configured `leanPaths`. -/
private def externalModuleExists (leanPaths : List String) (modName : String) : IO Bool := do
  if modName == "Init" || modName == "Std" || modName == "Lean" || modName == "Lake" ||
     modName.startsWith "Init." || modName.startsWith "Std." ||
     modName.startsWith "Lean." || modName.startsWith "Lake." then
    return true
  let relOlean := String.intercalate "/" (modName.splitOn ".") ++ ".olean"
  for dir in leanPaths do
    if ← System.FilePath.pathExists (System.FilePath.mk s!"{dir}/{relOlean}") then
      return true
  pure false

/-- Restrict `nodes` to the transitive dependency closure of nodes matching `pred`. -/
def filterWithTransitiveDeps (nodes : List LeanNode) (pred : LeanNode → Bool) : List LeanNode :=
  Id.run do
    let mut byMod : Std.HashMap String LeanNode := {}
    for nd in nodes do
      byMod := byMod.insert nd.moduleName nd
    let mut keep : Std.HashSet String := {}
    let mut queue : List String := []
    for nd in nodes do
      if pred nd && !keep.contains nd.moduleName then
        keep := keep.insert nd.moduleName
        queue := nd.moduleName :: queue
    let mut fuel := nodes.length * nodes.length + nodes.length + 1
    while !queue.isEmpty && fuel > 0 do
      fuel := fuel - 1
      match queue with
      | [] => pure ()
      | m :: rest =>
          queue := rest
          if let some nd := byMod.get? m then
            for imp in nd.imports do
              if byMod.contains imp && !keep.contains imp then
                keep := keep.insert imp
                queue := imp :: queue
    nodes.filter (fun nd => keep.contains nd.moduleName)

structure LeanDagConfig where
  leanRoot : String := "dev/proofs/lean"
  leanPaths : List String := []
  oleanDir : String := ".cache/lean-olean"
  cacheDir : String := ".cache/lean-verify"
  leanExe : String := "lean"
  workers : Nat := 4
  useCache : Bool := true
  quiet : Bool := false
  timeoutMs : Nat := 120000
  maxRssMb : Nat := 2048
  failOnExternalMissing : Bool := false
  deriving Repr

structure LeanJobOutcome where
  moduleName : String
  relPath : String
  passed : Bool
  cached : Bool := false
  timedOut : Bool := false
  oomKilled : Bool := false
  peakRssMb : Nat := 0
  elapsedMs : Nat := 0
  detail : String := ""
  deriving Repr

/-- Resolve an `ELAN_TOOLCHAIN` value if any `--lean-path` entry lies inside a
Lake project containing a `lean-toolchain` file (e.g. `<lp>/.lake/build/lib/lean`
→ `<lp>/lean-toolchain`), preventing `.olean` header mismatches when invoked
from a consumer repository with a different default elan toolchain. -/
private def detectElanToolchain (leanPaths : List String) : IO (Option String) := do
  for dir in leanPaths do
    let mut cur := System.FilePath.mk dir
    for _ in [0:6] do
      let tcFile := cur / "lean-toolchain"
      if ← tcFile.pathExists then
        let txt := (← IO.FS.readFile tcFile).trimAscii.toString
        if !txt.isEmpty then
          return some txt
      match cur.parent with
      | some p => cur := p
      | none => break
  pure none

private def detectLeanVersion (leanExe : String) (toolchain? : Option String) : IO String := do
  try
    let envVars : Array (String × Option String) :=
      match toolchain? with
      | some tc => #[("ELAN_TOOLCHAIN", some tc)]
      | none => #[]
    let out ← IO.Process.output { cmd := leanExe, args := #["--version"], env := envVars }
    pure (out.stdout.splitOn "\n" |>.head?.getD "unknown" |>.trimAscii.toString)
  catch _ =>
    pure "unknown"

private def oleanPathFor (oleanDir relPath : String) : System.FilePath :=
  let noExt := if relPath.endsWith ".lean" then (relPath.dropEnd 5).toString else relPath
  System.FilePath.mk s!"{oleanDir}/{noExt}.olean"

private def writeLeanReceipt (cacheDir : System.FilePath) (cacheKey detail : String) : IO Unit := do
  IO.FS.createDirAll cacheDir
  let p := cacheDir / s!"{cacheKey}.ok"
  IO.FS.writeFile p (detail ++ "\n")

private def runOneLeanNode (cfg : LeanDagConfig) (leanVersion upstreamHash leanPathEnv : String)
    (toolchain? : Option String)
    (nd : LeanNode) (sourceHash depsHash : String) : IO LeanJobOutcome := do
  let id : LeanCheckIdentity :=
    { leanVersion := leanVersion
      upstreamHash := upstreamHash
      moduleName := nd.moduleName
      sourceHash := sourceHash
      depsHash := depsHash
      emitsOlean := nd.canEmitOlean }
  let cacheKey := hashString128 id.canonicalString
  let oleanFile := oleanPathFor cfg.oleanDir nd.relPath
  if cfg.useCache then
    let hasRec ← hasCacheReceipt cfg.cacheDir cacheKey
    let oleanReady ← if nd.canEmitOlean then oleanFile.pathExists else pure true
    if hasRec && oleanReady then
      return { moduleName := nd.moduleName, relPath := nd.relPath, passed := true, cached := true }
  let absFile := s!"{cfg.leanRoot}/{nd.relPath}"
  let args ←
    if nd.canEmitOlean then
      if let some parent := oleanFile.parent then
        IO.FS.createDirAll parent
      pure #["-R", cfg.leanRoot, "-DwarningAsError=true", "-o", oleanFile.toString, absFile]
    else
      pure #["-DwarningAsError=true", absFile]
  let policy : GuardPolicy :=
    { timeoutMs := cfg.timeoutMs
      maxRssMb := cfg.maxRssMb
      rayonThreads := 1 }
  let extraEnv : Array (String × Option String) :=
    #[("LEAN_PATH", some leanPathEnv)] ++
    (match toolchain? with | some tc => #[("ELAN_TOOLCHAIN", some tc)] | none => #[])
  let out ← runGuardedProcess policy cfg.leanExe args none extraEnv
  let passed := out.exitCode == 0 && !out.timedOut && !out.oomKilled
  if passed && cfg.useCache then
    writeLeanReceipt cfg.cacheDir cacheKey id.canonicalString
  let detail :=
    if passed then ""
    else
      let prefixTag :=
        if out.timedOut then s!"[TIMEOUT after {out.elapsedMs}ms]\n"
        else if out.oomKilled then s!"[OOM peak={out.peakRssMb}MB]\n"
        else ""
      let combined := (out.stdout ++ "\n" ++ out.stderr).trimAscii.toString
      prefixTag ++ combined
  pure {
    moduleName := nd.moduleName
    relPath := nd.relPath
    passed := passed
    cached := false
    timedOut := out.timedOut
    oomKilled := out.oomKilled
    peakRssMb := out.peakRssMb
    elapsedMs := out.elapsedMs
    detail := detail
  }

/-- Execute one wave of independent Lean modules in parallel using a bounded
work-stealing worker pool. -/
private def runWaveParallel (cfg : LeanDagConfig) (leanVersion leanPathEnv : String)
    (toolchain? : Option String)
    (items : Array (LeanNode × String × String × String)) : IO (List LeanJobOutcome) := do
  if items.isEmpty then return []
  let wCount := min (max 1 cfg.workers) items.size
  if wCount <= 1 then
    let mut out : Array LeanJobOutcome := #[]
    for (nd, upH, srcH, depH) in items do
      out := out.push (← runOneLeanNode cfg leanVersion upH leanPathEnv toolchain? nd srcH depH)
    return out.toList
  let cursor ← IO.mkRef (0 : Nat)
  let results ← IO.mkRef (Array.replicate items.size (none : Option LeanJobOutcome))
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [0:wCount] do
    let t ← IO.asTask (prio := .dedicated) do
      let mut running := true
      while running do
        let idx ← cursor.modifyGet fun i => (i, i + 1)
        if idx >= items.size then
          running := false
        else
          let (nd, upH, srcH, depH) := items[idx]!
          let res ← runOneLeanNode cfg leanVersion upH leanPathEnv toolchain? nd srcH depH
          results.modify fun arr => arr.set! idx (some res)
    tasks := tasks.push t
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error err => throw err
  let arr ← results.get
  pure (arr.toList.filterMap id)

/-- Discover all `.lean` files under `leanRoot` and parse their `import` headers. -/
def discoverLeanNodes (leanRoot : String) : IO (List LeanNode) := do
  let rels ← walkFilesWithExt leanRoot "" ".lean"
  let mut nodes : Array LeanNode := #[]
  for rel in rels do
    let content ← IO.FS.readFile (System.FilePath.mk s!"{leanRoot}/{rel}")
    let (modName, canOlean) := relPathToLeanModule rel
    let imports := scanLeanImports content
    nodes := nodes.push { relPath := rel, moduleName := modName, imports := imports, canEmitOlean := canOlean }
  pure nodes.toList

/-- Compute the static external-module availability predicate over `leanPaths` for
all distinct imports referenced by `nodes`. -/
private def buildExternalAvailSet (leanPaths : List String) (nodes : List LeanNode) :
    IO (Std.HashSet String) := do
  let mut localSet : Std.HashSet String := {}
  for nd in nodes do
    localSet := localSet.insert nd.moduleName
  let mut checked : Std.HashSet String := {}
  let mut avail : Std.HashSet String := {}
  for nd in nodes do
    for imp in nd.imports do
      if !localSet.contains imp && !checked.contains imp then
        checked := checked.insert imp
        if ← externalModuleExists leanPaths imp then
          avail := avail.insert imp
  pure avail

/-- CLI entrypoint for `--lean-scan` / `--lean-file` parallel guarded Lean 4
dependency-DAG verification. -/
def runLeanDagCli (args : List String) : IO UInt32 := do
  let rec parse (cfg : LeanDagConfig) (only? : Option String) (explicitFiles : List String)
      (subDir? : Option String) : List String → IO (LeanDagConfig × Option String × List String × Option String)
    | [] => pure (cfg, only?, explicitFiles, subDir?)
    | "--lean-scan" :: v :: rest => parse { cfg with leanRoot := v } only? explicitFiles subDir? rest
    | "--lean-subdir" :: v :: rest => parse cfg only? explicitFiles (some (normalizeRelPath v)) rest
    | "--lean-file" :: v :: rest => parse cfg only? (explicitFiles ++ [normalizeRelPath v]) subDir? rest
    | "--lean-only" :: v :: rest => parse cfg (some v) explicitFiles subDir? rest
    | "--lean-path" :: v :: rest => parse { cfg with leanPaths := cfg.leanPaths ++ [v] } only? explicitFiles subDir? rest
    | "--olean-dir" :: v :: rest => parse { cfg with oleanDir := v } only? explicitFiles subDir? rest
    | "--cache-dir" :: v :: rest => parse { cfg with cacheDir := v } only? explicitFiles subDir? rest
    | "--lean-exe" :: v :: rest => parse { cfg with leanExe := v } only? explicitFiles subDir? rest
    | "--workers" :: v :: rest =>
        let next := match v.toNat? with | some n => { cfg with workers := max 1 n } | none => cfg
        parse next only? explicitFiles subDir? rest
    | "--timeout-ms" :: v :: rest =>
        let next := match v.toNat? with | some n => { cfg with timeoutMs := n } | none => cfg
        parse next only? explicitFiles subDir? rest
    | "--max-rss-mb" :: v :: rest =>
        let next := match v.toNat? with | some n => { cfg with maxRssMb := n } | none => cfg
        parse next only? explicitFiles subDir? rest
    | "--no-cache" :: rest => parse { cfg with useCache := false } only? explicitFiles subDir? rest
    | "--quiet" :: rest => parse { cfg with quiet := true } only? explicitFiles subDir? rest
    | "--strict-external" :: rest => parse { cfg with failOnExternalMissing := true } only? explicitFiles subDir? rest
    | other :: _ => throw (IO.userError s!"Unknown Lean DAG CLI flag: {other}")
  let (cfg, only?, explicitFiles, subDir?) ← parse {} none [] none args
  let t0 ← IO.monoMsNow
  let allNodes ← discoverLeanNodes cfg.leanRoot
  let selectedNodes :=
    if !explicitFiles.isEmpty then
      let normPrefix := if cfg.leanRoot.endsWith "/" then cfg.leanRoot else cfg.leanRoot ++ "/"
      let stripRoot (p : String) : String :=
        if p.startsWith normPrefix then (p.drop normPrefix.length).toString else p
      let targets := explicitFiles.map stripRoot
      filterWithTransitiveDeps allNodes fun nd =>
        targets.any fun t => nd.relPath == t || nd.moduleName == t
    else if let some sd := subDir? then
      let pfx := if sd.endsWith "/" then sd else sd ++ "/"
      filterWithTransitiveDeps allNodes fun nd =>
        nd.relPath.startsWith pfx &&
        match only? with
        | none => true
        | some needle => (nd.relPath.splitOn needle).length > 1 || (nd.moduleName.splitOn needle).length > 1
    else if let some needle := only? then
      filterWithTransitiveDeps allNodes fun nd =>
        (nd.relPath.splitOn needle).length > 1 || (nd.moduleName.splitOn needle).length > 1
    else
      allNodes
  if selectedNodes.isEmpty then
    IO.eprintln s!"LEANPOO_LEAN_VERIFY_EMPTY (root={cfg.leanRoot})"
    return 1
  let extAvail ← buildExternalAvailSet cfg.leanPaths selectedNodes
  let plan := planLeanWaves selectedNodes (fun m => extAvail.contains m)
  let toolchain? ← if cfg.leanExe == "lean" then detectElanToolchain cfg.leanPaths else pure none
  let leanVersion ← detectLeanVersion cfg.leanExe toolchain?
  let extFpMap ← fingerprintImportedExternals cfg.leanPaths selectedNodes
  IO.FS.createDirAll (System.FilePath.mk cfg.oleanDir)
  let existingLeanPath := (← IO.getEnv "LEAN_PATH").getD ""
  let lpParts := cfg.leanPaths ++ [cfg.oleanDir] ++ (if existingLeanPath.isEmpty then [] else [existingLeanPath])
  let leanPathEnv := String.intercalate ":" lpParts
  let mut srcHashMap : Std.HashMap String String := {}
  for w in plan.waves do
    for nd in w do
      let bytes ← IO.FS.readFile (System.FilePath.mk s!"{cfg.leanRoot}/{nd.relPath}")
      srcHashMap := srcHashMap.insert nd.moduleName (hashString128 bytes)
  let mut transDigestMap : Std.HashMap String String := {}
  let mut failedMods : Std.HashSet String := {}
  let mut verified : Nat := 0
  let mut cached : Nat := 0
  let mut executed : Nat := 0
  let mut failed : Nat := 0
  let mut timedOut : Nat := 0
  let mut oomKilled : Nat := 0
  let mut peakRssMb : Nat := 0
  for wave in plan.waves do
    let mut waveItems : Array (LeanNode × String × String × String) := #[]
    for nd in wave do
      let hasFailedDep := nd.imports.any (fun imp => failedMods.contains imp)
      if hasFailedDep then
        failedMods := failedMods.insert nd.moduleName
        failed := failed + 1
        IO.eprintln s!"[FAIL-DEP] {nd.relPath} (upstream local dependency failed)"
      else
        let srcH := srcHashMap.getD nd.moduleName ""
        let extFps := nd.imports.filterMap (fun imp => extFpMap.get? imp)
        let upH :=
          if extFps.isEmpty then "builtin"
          else hashString128 (String.intercalate "\n" (extFps.mergeSort (· < ·)))
        let depDigs := nd.imports.filterMap fun imp =>
          (transDigestMap.get? imp).map (fun d => s!"{imp}={d}")
        let depsH := hashString128 (String.intercalate "\n" (depDigs.mergeSort (· < ·)))
        let transH := hashString128 s!"{upH}|{srcH}|{depsH}"
        transDigestMap := transDigestMap.insert nd.moduleName transH
        waveItems := waveItems.push (nd, upH, srcH, depsH)
    let outcomes ← runWaveParallel cfg leanVersion leanPathEnv toolchain? waveItems
    for o in outcomes do
      if o.peakRssMb > peakRssMb then peakRssMb := o.peakRssMb
      if o.passed then
        verified := verified + 1
        if o.cached then cached := cached + 1 else executed := executed + 1
        if !cfg.quiet then
          let tag := if o.cached then "CACHE-HIT" else "PASS"
          IO.println s!"[{tag}] {o.relPath}"
      else
        failed := failed + 1
        if o.timedOut then timedOut := timedOut + 1
        if o.oomKilled then oomKilled := oomKilled + 1
        failedMods := failedMods.insert o.moduleName
        IO.eprintln s!"[FAIL] {o.relPath}"
        if !o.detail.isEmpty then
          IO.eprintln o.detail
  for cyc in plan.cyclic do
    failed := failed + 1
    IO.eprintln s!"[CYCLE] {cyc.relPath}"
  if cfg.failOnExternalMissing then
    for (nd, rs) in plan.externalMissing do
      failed := failed + 1
      IO.eprintln s!"[EXTERNAL-DEP-MISSING] {nd.relPath}: {String.intercalate ", " rs}"
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_LEAN_VERIFY_SUMMARY total={selectedNodes.length} verified={verified} cached={cached} executed={executed} failed={failed} external_skipped={plan.externalMissing.length} cyclic={plan.cyclic.length} timed_out={timedOut} oom_killed={oomKilled} peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  pure (if failed == 0 then 0 else 1)

/-! ## 5. Unified Whole-Repo Formal Coverage Audit (`--audit`) -/

/-- Scan both Quint and Lean formal proof trees in a single sub-second pass and
emit a complete machine-verifiable coverage summary (zero silent drops). -/
def runFormalAuditCli (args : List String) : IO UInt32 := do
  let rec parse (rootDir quintDir leanDir : String) (leanPaths : List String) :
      List String → IO (String × String × String × List String)
    | [] => pure (rootDir, quintDir, leanDir, leanPaths)
    | "--audit" :: rest => parse rootDir quintDir leanDir leanPaths rest
    | "--root" :: v :: rest => parse v quintDir leanDir leanPaths rest
    | "--scan" :: v :: rest => parse rootDir v leanDir leanPaths rest
    | "--lean-scan" :: v :: rest => parse rootDir quintDir v leanPaths rest
    | "--lean-path" :: v :: rest => parse rootDir quintDir leanDir (leanPaths ++ [v]) rest
    | other :: _ => throw (IO.userError s!"Unknown audit CLI flag: {other}")
  let (rootDir, quintDir, leanDir, leanPaths) ← parse "." "dev/proofs/quint" "dev/proofs/lean" [] args
  let t0 ← IO.monoMsNow
  let qPaths ← discoverQuintPaths rootDir quintDir
  let mut qModules : Nat := 0
  let mut qJobs : Nat := 0
  let mut qAdvFiles : Nat := 0
  let mut qManagedFiles : Nat := 0
  let prof : DiscoveryProfile := { includeTest := true, includeSim := true, includeMutants := true }
  for qp in qPaths do
    let content ← IO.FS.readFile (System.FilePath.mk s!"{rootDir}/{qp}")
    let analysis := scanQuintSource qp content
    qModules := qModules + analysis.modules.length
    let jobs := analysis.toCheckJobs prof
    qJobs := qJobs + jobs.length
    let hasNeg := analysis.modules.any (fun m => m.isNegativeMutant || !m.inlineMutantSteps.isEmpty)
    if hasNeg || (qp.splitOn "adversarial").length > 1 then
      qAdvFiles := qAdvFiles + 1
    if (content.splitOn "LeanPoo.Quint").length > 1 then
      qManagedFiles := qManagedFiles + 1
  let leanAbsDir := if leanDir.startsWith "/" then leanDir else s!"{rootDir}/{leanDir}"
  let lNodes ← discoverLeanNodes leanAbsDir
  let extAvail ← buildExternalAvailSet leanPaths lNodes
  let lPlan := planLeanWaves lNodes (fun m => extAvail.contains m)
  let lVerifiable := lPlan.waves.foldl (fun acc w => acc + w.length) 0
  let lImportsLeanPoo := lNodes.foldl (fun acc nd =>
    if nd.imports.any (fun imp => imp == "LeanPoo" || imp.startsWith "LeanPoo.") then acc + 1 else acc) 0
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_FORMAL_AUDIT_SUMMARY quint_files={qPaths.length} quint_modules={qModules} quint_jobs={qJobs} quint_adversarial_files={qAdvFiles} quint_managed={qManagedFiles} lean_files={lNodes.length} lean_verifiable={lVerifiable} lean_waves={lPlan.waves.length} lean_imports_leanpoo={lImportsLeanPoo} lean_external_dep={lPlan.externalMissing.length} lean_cyclic={lPlan.cyclic.length} elapsed_ms={elapsed}"
  pure (if lPlan.cyclic.isEmpty then 0 else 1)

end LeanPoo.Verification
