import LeanPoo.Quint.Cache
import LeanPoo.Quint.Loader
import LeanPoo.Verification.ProcessGuard
import LeanPoo.Quint.Runner

/-!
  Content-addressed, `ProcessGuard`-protected Parallel Lean 4 Dependency-DAG
  Verifier, Incremental `.olean` Builder, and Whole-Repo Formal Coverage Auditor
  for `LeanPoo.Quint`.

  Unifies Lean 4 proof verification and Quint model checking onto one shared
  `LeanPoo` substrate:
  1. Pure UTF-8 `ByteArray` Lean `import` scanner (`scanLeanImports`) handling
     `--` line comments and nested `/- ... -/` block comments with zero external
     parser dependencies.
  2. Total topological wave planner (`planLeanWaves`) classifying every `.lean`
     file into verifiable topological waves, missing-external-dependency nodes,
     or cyclic nodes, with kernel-checked soundness and partition theorems.
  3. Transitive content-addressed cache identity (`LeanCheckIdentity`) bridged
     directly to `LeanPoo.Functional.ConstructionCache.TestIdentity` (`buildAdmitted`).
  4. Parallel wave execution under `LeanPoo.Quint.ProcessGuard` (`setsid`, RSS
     OOM ceiling, wall-clock deadline, orphan reaping) + incremental `.olean`
     materialization for downstream modules.
  5. Unified whole-repo formal audit (`runFormalAuditCli`) reporting complete
     `.qnt` + `.lean` coverage with zero silent skips.
-/

namespace LeanPoo.Verification

open LeanPoo.Quint
open LeanPoo.Functional.ConstructionCache
open LeanPoo.Functional.Transformation

/-! ## 1. Pure UTF-8 Lean Import Scanner -/

private def isLeanWsB (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

private def isLeanModCharB (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  (b >= 48 && b <= 57) || b == 95 || b == 46 || b == 39

private def isLeanIdentStartB (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95

private def skipLeanWsAndComments (bs : ByteArray) (start : Nat) : Nat :=
  let n := bs.size
  Id.run do
    let mut i := start
    let mut progressing := true
    while i < n && progressing do
      progressing := false
      while i < n && isLeanWsB (bs.get! i) do
        i := i + 1
        progressing := true
      if i + 1 < n && bs.get! i == 45 && bs.get! (i + 1) == 45 then -- "--"
        i := i + 2
        while i < n && bs.get! i != 10 do
          i := i + 1
        progressing := true
      else if i + 1 < n && bs.get! i == 47 && bs.get! (i + 1) == 45 then -- "/-"
        i := i + 2
        let mut depth : Nat := 1
        while i < n && depth > 0 do
          if i + 1 < n && bs.get! i == 47 && bs.get! (i + 1) == 45 then
            depth := depth + 1
            i := i + 2
          else if i + 1 < n && bs.get! i == 45 && bs.get! (i + 1) == 47 then
            depth := depth - 1
            i := i + 2
          else
            i := i + 1
        progressing := true
    i

private def readLeanTokenB (bs : ByteArray) (start : Nat) : String × Nat :=
  let n := bs.size
  Id.run do
    let mut i := start
    while i < n && isLeanModCharB (bs.get! i) do
      i := i + 1
    (String.fromUTF8! (bs.extract start i), i)

/-- Scan the leading Lean 4 module header (`module`, `prelude`, `import ...`,
`public import ...`, `private import ...`, `meta import ...`) and return the
ordered, deduplicated list of imported module names. -/
def scanLeanImports (src : String) : List String :=
  let bs := src.toUTF8
  let n := bs.size
  Id.run do
    let mut out : Array String := #[]
    let mut i := skipLeanWsAndComments bs 0
    let mut inHeader := true
    while i < n && inHeader do
      if !isLeanIdentStartB (bs.get! i) then
        inHeader := false
      else
        let (tok, nextI) := readLeanTokenB bs i
        if tok == "module" || tok == "prelude" then
          i := skipLeanWsAndComments bs nextI
        else if tok == "public" || tok == "private" || tok == "meta" then
          let j := skipLeanWsAndComments bs nextI
          let (tok2, nextJ) := readLeanTokenB bs j
          if tok2 == "import" then
            let k := skipLeanWsAndComments bs nextJ
            let (modTok, nextK) := readLeanTokenB bs k
            let modName :=
              if modTok == "all" then
                let k2 := skipLeanWsAndComments bs nextK
                (readLeanTokenB bs k2).1
              else
                modTok
            let afterMod :=
              if modTok == "all" then
                let k2 := skipLeanWsAndComments bs nextK
                (readLeanTokenB bs k2).2
              else
                nextK
            if !modName.isEmpty && !out.contains modName then
              out := out.push modName
            i := skipLeanWsAndComments bs afterMod
          else
            inHeader := false
        else if tok == "import" then
          let j := skipLeanWsAndComments bs nextI
          let (modTok, nextJ) := readLeanTokenB bs j
          let (modName, afterMod) :=
            if modTok == "all" then
              let k := skipLeanWsAndComments bs nextJ
              readLeanTokenB bs k
            else
              (modTok, nextJ)
          if !modName.isEmpty && !out.contains modName then
            out := out.push modName
          i := skipLeanWsAndComments bs afterMod
        else
          inHeader := false
    out.toList

/-! ## 2. Content-Addressed Lean Verification Identity & Cache Theorems -/

/-- Exact source-, dependency-, upstream-library-, and toolchain-bound identity
of one Lean 4 module verification unit. -/
structure LeanCheckIdentity where
  leanVersion : String
  upstreamHash : String
  moduleName : String
  sourceHash : String
  depsHash : String
  emitsOlean : Bool
  deriving DecidableEq, Repr

/-- Deterministic canonical key string for `LeanCheckIdentity`. -/
def LeanCheckIdentity.canonicalString (id : LeanCheckIdentity) : String :=
  String.intercalate "|"
    [ "lean-v1",
      id.leanVersion,
      id.upstreamHash,
      id.moduleName,
      if id.emitsOlean then "olean" else "check",
      id.sourceHash,
      id.depsHash ]

/-- Project `LeanCheckIdentity` into `LeanPoo.Functional.ConstructionCache.TestIdentity`. -/
def LeanCheckIdentity.toTestIdentity (id : LeanCheckIdentity) (group : String) : TestIdentity :=
  let lib : LibraryIdentity :=
    { toolchain := s!"{id.leanVersion}|{id.upstreamHash}"
      sources := id.depsHash
      generation := s!"{id.moduleName}|{if id.emitsOlean then "olean" else "check"}" }
  { library := lib, snapshot := id.sourceHash, group := group }

/-- Exact Lean identity + current revision admits safe O(1) cache reuse. -/
theorem lean_cache_admitted_reuse (id : LeanCheckIdentity) (group : String)
    (producer revision : Nat) :
    buildAdmitted (id.toTestIdentity group) revision
      ⟨id.toTestIdentity group, producer, revision⟩ :=
  buildAdmitted_reuse (id.toTestIdentity group) producer revision

/-- Any edit to the `.lean` source file invalidates cached verification receipts. -/
theorem lean_cache_invalidated_by_source_change
    (oldId newId : LeanCheckIdentity) (group : String) (revision : Nat)
    (artifact : BuildArtifact)
    (hArt : artifact.identity = oldId.toTestIdentity group)
    (hDiff : oldId.sourceHash ≠ newId.sourceHash) :
    ¬ buildAdmitted (newId.toTestIdentity group) revision artifact := by
  intro hAdm
  have hSnap := buildAdmitted_snapshot (newId.toTestIdentity group) revision artifact hAdm
  rw [hArt] at hSnap
  exact hDiff hSnap

/-- Any edit to a transitive local dependency invalidates downstream cached receipts. -/
theorem lean_cache_invalidated_by_deps_change
    (oldId newId : LeanCheckIdentity) (group : String) (revision : Nat)
    (artifact : BuildArtifact)
    (hArt : artifact.identity = oldId.toTestIdentity group)
    (hDiff : oldId.depsHash ≠ newId.depsHash) :
    ¬ buildAdmitted (newId.toTestIdentity group) revision artifact := by
  intro hAdm
  have hEq : artifact.identity = newId.toTestIdentity group := hAdm.1
  rw [hArt] at hEq
  have hSrc := congrArg (fun t => t.library.sources) hEq
  exact hDiff hSrc

/-! ## 3. Pure Topological Wave Planner & Soundness Theorems -/

/-- One discovered `.lean` file in a Lean proof workspace. -/
structure LeanNode where
  relPath : String
  moduleName : String
  imports : List String
  canEmitOlean : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Complete partition of all discovered `.lean` files into verifiable
topological waves, missing-external-dependency nodes, and cyclic nodes. -/
structure LeanDagPlan where
  waves : List (List LeanNode)
  externalMissing : List (LeanNode × List String)
  cyclic : List LeanNode
  deriving DecidableEq, Repr

/-- A single topological extraction step: partition `remaining` into nodes whose
local dependencies are all present in `resolved` (`ready`) and the rest (`rest`). -/
def topoWavePartition (localMods resolved : List String) (remaining : List LeanNode) :
    List LeanNode × List LeanNode :=
  remaining.partition fun nd =>
    nd.imports.all fun imp => !localMods.contains imp || resolved.contains imp

/-- Soundness of one wave extraction: every local dependency of every node in
the ready wave is already resolved in strictly earlier waves. -/
theorem topoWavePartition_deps_resolved (localMods resolved : List String)
    (remaining : List LeanNode) (nd : LeanNode) (imp : String)
    (hReady : nd ∈ (topoWavePartition localMods resolved remaining).1)
    (hImp : imp ∈ nd.imports)
    (hLocal : localMods.contains imp = true) :
    resolved.contains imp = true := by
  unfold topoWavePartition at hReady
  rw [List.partition_eq_filter_filter] at hReady
  simp only [List.mem_filter] at hReady
  have hAll := hReady.2
  rw [List.all_eq_true] at hAll
  have hCheck := hAll imp hImp
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hCheck
  rcases hCheck with hNotLocal | hRes
  · rw [hLocal] at hNotLocal
    cases hNotLocal
  · exact hRes

/-- Conservation of nodes across one wave extraction step. -/
theorem topoWavePartition_mem_iff (localMods resolved : List String)
    (remaining : List LeanNode) (nd : LeanNode) :
    nd ∈ remaining ↔
      nd ∈ (topoWavePartition localMods resolved remaining).1 ∨
      nd ∈ (topoWavePartition localMods resolved remaining).2 := by
  unfold topoWavePartition
  rw [List.partition_eq_filter_filter]
  simp only [List.mem_filter]
  constructor
  · intro hMem
    cases hPred : nd.imports.all (fun imp => !localMods.contains imp || resolved.contains imp)
    · exact Or.inr ⟨hMem, by simp only [Function.comp_apply, hPred]; rfl⟩
    · exact Or.inl ⟨hMem, rfl⟩
  · rintro (⟨hMem, _⟩ | ⟨hMem, _⟩) <;> exact hMem

private def buildWavesAux (localMods : List String) :
    Nat → List String → List LeanNode → List (List LeanNode) →
    List (List LeanNode) × List LeanNode
  | 0, _, remaining, acc => (acc.reverse, remaining)
  | fuel + 1, resolved, remaining, acc =>
      if remaining.isEmpty then
        (acc.reverse, [])
      else
        let (ready, rest) := topoWavePartition localMods resolved remaining
        if ready.isEmpty then
          (acc.reverse, remaining)
        else
          let nextResolved := resolved ++ ready.map (·.moduleName)
          buildWavesAux localMods fuel nextResolved rest (ready :: acc)

/-- Every node passed to `buildWavesAux` is preserved in either an emitted wave
or the leftover cyclic list (zero silent drops). -/
theorem buildWavesAux_complete (localMods : List String) :
    ∀ (fuel : Nat) (resolved : List String) (remaining : List LeanNode)
      (acc : List (List LeanNode)) (nd : LeanNode),
      (nd ∈ remaining ∨ ∃ w ∈ acc, nd ∈ w) →
      (∃ w ∈ (buildWavesAux localMods fuel resolved remaining acc).1, nd ∈ w) ∨
      nd ∈ (buildWavesAux localMods fuel resolved remaining acc).2
  | 0, _, remaining, acc, nd, h => by
      simp only [buildWavesAux]
      rcases h with hRem | ⟨w, hw, hnd⟩
      · exact Or.inr hRem
      · exact Or.inl ⟨w, List.mem_reverse.mpr hw, hnd⟩
  | fuel + 1, resolved, remaining, acc, nd, h => by
      simp only [buildWavesAux]
      by_cases hEmpty : remaining.isEmpty = true
      · simp only [hEmpty, ↓reduceIte]
        rcases h with hRem | ⟨w, hw, hnd⟩
        · cases remaining with
          | nil => cases hRem
          | cons _ _ => simp at hEmpty
        · exact Or.inl ⟨w, List.mem_reverse.mpr hw, hnd⟩
      · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
        by_cases hReadyEmpty : (topoWavePartition localMods resolved remaining).1.isEmpty = true
        · simp only [hReadyEmpty, ↓reduceIte]
          rcases h with hRem | ⟨w, hw, hnd⟩
          · exact Or.inr hRem
          · exact Or.inl ⟨w, List.mem_reverse.mpr hw, hnd⟩
        · simp only [hReadyEmpty, Bool.false_eq_true, ↓reduceIte]
          apply buildWavesAux_complete localMods fuel
            (resolved ++ (topoWavePartition localMods resolved remaining).1.map (·.moduleName))
            (topoWavePartition localMods resolved remaining).2
            ((topoWavePartition localMods resolved remaining).1 :: acc) nd
          rcases h with hRem | ⟨w, hw, hnd⟩
          · have hSplit := (topoWavePartition_mem_iff localMods resolved remaining nd).mp hRem
            rcases hSplit with hInReady | hInRest
            · exact Or.inr ⟨(topoWavePartition localMods resolved remaining).1, List.mem_cons_self, hInReady⟩
            · exact Or.inl hInRest
          · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hnd⟩

/-- Plan topological verification waves for all discovered `.lean` nodes.
A node is marked `externalMissing` if it directly or transitively imports a
module that is neither local nor satisfied by `externalAvailable`. -/
def planLeanWaves (nodes : List LeanNode) (externalAvailable : String → Bool) : LeanDagPlan :=
  let allLocalNames := nodes.map (·.moduleName)
  -- Fixed-point propagation of nodes with missing direct or transitive external deps.
  let rec markMissing (fuel : Nat) (bad : List String) : List String :=
    match fuel with
    | 0 => bad
    | f + 1 =>
        let newlyBad := nodes.filterMap fun nd =>
          if bad.contains nd.moduleName then none
          else
            let hasMissing := nd.imports.any fun imp =>
              bad.contains imp || (!allLocalNames.contains imp && !externalAvailable imp)
            if hasMissing then some nd.moduleName else none
        if newlyBad.isEmpty then bad
        else markMissing f (bad ++ newlyBad)
  let badNames := markMissing nodes.length []
  let (missingNodes, okNodes) := nodes.partition (fun nd => badNames.contains nd.moduleName)
  let missingWithReasons := missingNodes.map fun nd =>
    let reasons := nd.imports.filter fun imp =>
      badNames.contains imp || (!allLocalNames.contains imp && !externalAvailable imp)
    (nd, reasons)
  let okLocalNames := okNodes.map (·.moduleName)
  let (waves, cyclic) := buildWavesAux okLocalNames okNodes.length [] okNodes []
  { waves := waves
    externalMissing := missingWithReasons
    cyclic := cyclic }

/-- Completeness of `planLeanWaves`: every input `.lean` node appears in one of
`waves`, `externalMissing`, or `cyclic` (zero silent drops). -/
theorem planLeanWaves_complete (nodes : List LeanNode) (externalAvailable : String → Bool)
    (nd : LeanNode) (hMem : nd ∈ nodes) :
    (∃ w ∈ (planLeanWaves nodes externalAvailable).waves, nd ∈ w) ∨
    (∃ rs, (nd, rs) ∈ (planLeanWaves nodes externalAvailable).externalMissing) ∨
    nd ∈ (planLeanWaves nodes externalAvailable).cyclic := by
  unfold planLeanWaves
  dsimp only
  generalize hBadDef : planLeanWaves.markMissing nodes externalAvailable (nodes.map (·.moduleName)) nodes.length [] = badNames
  by_cases hBad : badNames.contains nd.moduleName = true
  · right; left
    refine ⟨nd.imports.filter (fun imp =>
      badNames.contains imp || (!(nodes.map (·.moduleName)).contains imp && !externalAvailable imp)), ?_⟩
    rw [List.partition_eq_filter_filter]
    apply List.mem_map.mpr
    exact ⟨nd, List.mem_filter.mpr ⟨hMem, hBad⟩, rfl⟩
  · have hOk : nd ∈ (nodes.partition (fun x => badNames.contains x.moduleName)).2 := by
      rw [List.partition_eq_filter_filter]
      refine List.mem_filter.mpr ⟨hMem, ?_⟩
      cases hC : badNames.contains nd.moduleName
      · simp only [Function.comp_apply, hC]; rfl
      · exact False.elim (hBad hC)
    have hRes := buildWavesAux_complete
      ((nodes.partition (fun x => badNames.contains x.moduleName)).2.map (·.moduleName))
      (nodes.partition (fun x => badNames.contains x.moduleName)).2.length
      [] (nodes.partition (fun x => badNames.contains x.moduleName)).2 [] nd (Or.inl hOk)
    rcases hRes with ⟨w, hw, hnd⟩ | hCyc
    · exact Or.inl ⟨w, hw, hnd⟩
    · exact Or.inr (Or.inr hCyc)

/-! ## 4. Filesystem Discovery, Closure Filtering & Parallel Guarded Executor -/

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
