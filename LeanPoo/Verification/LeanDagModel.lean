import LeanPoo.Quint.Cache

/-!
  Pure UTF-8 Lean 4 Import Scanner, Content-Addressed Verification Identity,
  and Topological Wave Planner (`LeanPoo.Verification.LeanDagModel`).

  Zero-IO formal core for `LeanPoo.Verification.LeanDag`:
  1. Pure UTF-8 `ByteArray` Lean `import` scanner (`scanLeanImports`) handling
     `--` line comments and nested `/- ... -/` block comments with zero external
     parser dependencies.
  2. Transitive content-addressed cache identity (`LeanCheckIdentity`) bridged
     directly to `LeanPoo.Functional.ConstructionCache.TestIdentity`
     (`buildAdmitted`), with kernel-proved cache-invalidation theorems.
  3. Total topological wave planner (`planLeanWaves`) classifying every `.lean`
     file into verifiable topological waves, missing-external-dependency nodes,
     or cyclic nodes, with kernel-proved soundness and completeness theorems.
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

end LeanPoo.Verification
