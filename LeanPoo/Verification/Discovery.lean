import LeanPoo.Quint.Cache
import LeanPoo.Verification.Feature
import LeanPoo.Verification.ProcessGuard
import LeanPoo.Verification.SourceMutation

/-!
  Whole-Repository Production-to-Oracle Graph Discovery & Parallel Real-Code
  Mutation Verification (`LeanPoo.Verification.Discovery`).

  Eliminates piecemeal manual target registration and redundant test wrappers:
  1. **Pure Package-Import Extractor (`extractPackageImports`)**:
     Scans existing test suites (e.g., `t/yanxu/`, `t/integration/`,
     `t/conformance/`) for `:pkg/prefix/<module-path>` imports and builds the
     exact `(productionFile -> existingNativeTestOracles)` graph automatically.
  2. **Parallel Cached Whole-Repo Source Mutation Verification (`--verify-mutations`)**:
     Runs existing native `gxtest` suites directly against isolated shadow
     overlays of auto-discovered production-code mutations under `ProcessGuard`
     + content-addressed caching, reporting exact surviving production mutants
     (untested branches / missing invariants / latent defects) with zero custom
     Scheme hunter frameworks and zero live working-tree modifications.
  3. **Kernel-Proved Graph Soundness Theorems** (`0 sorryAx`, `0 native_decide`):
     - `extractPackageImports_all_nonempty`
     - `buildProductionOracleGraph_no_empty_oracles`
-/

namespace LeanPoo.Verification

open LeanPoo.Quint

/-! ## 1. Pure Package-Import Scanner & Production-Oracle Graph + Kernel Theorems -/

private def isSchemeIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '/' || c == '-' || c == '_' || c == '.'

private partial def takeIdentChars (acc : List Char) : List Char → String × List Char
  | c :: rest =>
      if isSchemeIdentChar c then takeIdentChars (c :: acc) rest
      else (String.ofList acc.reverse, c :: rest)
  | [] => (String.ofList acc.reverse, [])

private partial def skipSchemeLineComment : List Char → List Char
  | [] => []
  | '\n' :: rest => rest
  | _ :: rest => skipSchemeLineComment rest

private partial def scanColonTokens (acc : List String) : List Char → List String
  | [] => acc.reverse
  | ';' :: rest => scanColonTokens acc (skipSchemeLineComment rest)
  | ':' :: rest =>
      let (tok, rest') := takeIdentChars [] rest
      if tok.isEmpty then scanColonTokens acc rest'
      else scanColonTokens (tok :: acc) rest'
  | _ :: rest => scanColonTokens acc rest

private def dedupStrings (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private partial def lexSchemeString (acc : List Char) : List Char → String × List Char
  | [] => (String.ofList acc.reverse, [])
  | '\\' :: '"' :: rest => lexSchemeString ('"' :: acc) rest
  | '\\' :: '\\' :: rest => lexSchemeString ('\\' :: acc) rest
  | '"' :: rest => (String.ofList acc.reverse, rest)
  | c :: rest => lexSchemeString (c :: acc) rest

private partial def scanQuotedSsPaths (acc : List String) : List Char → List String
  | [] => acc.reverse
  | ';' :: rest => scanQuotedSsPaths acc (skipSchemeLineComment rest)
  | '"' :: rest =>
      let (s, rest') := lexSchemeString [] rest
      if s.endsWith ".ss" then scanQuotedSsPaths (s :: acc) rest'
      else scanQuotedSsPaths acc rest'
  | _ :: rest => scanQuotedSsPaths acc rest

private def normalizeRelPath (baseDir rel : String) : Option String :=
  let baseParts := (baseDir.splitOn "/").filter (fun p => !p.isEmpty && p != ".")
  let relParts := (rel.splitOn "/").filter (fun p => !p.isEmpty && p != ".")
  let resolved :=
    relParts.foldl (fun (st : Option (List String)) part =>
      match st with
      | none => none
      | some acc =>
          if part == ".." then
            if acc.isEmpty then none else some acc.dropLast
          else
            some (acc ++ [part])) (some baseParts)
  match resolved with
  | some parts =>
      if parts.isEmpty then none else some (String.intercalate "/" parts)
  | none => none

/-- Extract relative `".../*.ss"` imports resolved against `testRelPath`'s directory. -/
def extractRelativeImports (testRelPath content : String) : List String :=
  let dirParts := ((testRelPath.splitOn "/").filter (fun p => !p.isEmpty)).dropLast
  let baseDir := String.intercalate "/" dirParts
  dedupStrings ((scanQuotedSsPaths [] content.toList).filterMap (normalizeRelPath baseDir))

private def parseOneImportToken (pref tok : String) : Option String :=
  if tok.startsWith pref then
    let sub := (tok.drop pref.length).toString
    if sub.isEmpty then none
    else some (if sub.endsWith ".ss" then sub else sub ++ ".ss")
  else none

/-- Extract unique relative production module paths (`<rel>.ss`) imported from
`pkgPrefix` (e.g., `"tao3k/kontinuum"`) in a Gerbil Scheme test file. -/
def extractPackageImports (pkgPrefix content : String) : List String :=
  let pref := if pkgPrefix.endsWith "/" then pkgPrefix else pkgPrefix ++ "/"
  dedupStrings ((scanColonTokens [] content.toList).filterMap (parseOneImportToken pref))

private theorem append_ss_nonempty (s : String) : (s ++ ".ss").isEmpty = false := by
  cases h : (s ++ ".ss").isEmpty with
  | false => rfl
  | true =>
      have hEq : s ++ ".ss" = "" := String.isEmpty_iff.mp h
      have hLen := congrArg String.length hEq
      simp at hLen

private theorem parseOneImportToken_nonempty (pref tok y : String)
    (h : parseOneImportToken pref tok = some y) : y.isEmpty = false := by
  unfold parseOneImportToken at h
  generalize hDrop : (tok.drop pref.length).toString = sub at h
  split at h
  · dsimp only at h
    split at h
    · exact absurd h (by simp)
    · rename_i hSubEmpty
      have hy := Option.some.inj h
      rw [← hy]
      split
      · exact Bool.eq_false_iff.mpr hSubEmpty
      · exact append_ss_nonempty sub
  · exact absurd h (by simp)

/-- Every extracted production source path is non-empty. -/
theorem extractPackageImports_all_nonempty (pkgPrefix content : String)
    (p : String) (hMem : p ∈ extractPackageImports pkgPrefix content) :
    p.isEmpty = false := by
  have hSub : ∀ (xs acc : List String),
      (∀ y ∈ acc, y.isEmpty = false) →
      (∀ y ∈ xs, y.isEmpty = false) →
      ∀ y ∈ xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc,
        y.isEmpty = false := by
    intro xs
    induction xs with
    | nil => intro acc hAcc _ y hy; exact hAcc y hy
    | cons hd rest ih =>
        intro acc hAcc hXs y hy
        apply ih (if acc.contains hd then acc else acc ++ [hd])
        · intro z hz
          split at hz
          · exact hAcc z hz
          · rcases List.mem_append.mp hz with hA | hX
            · exact hAcc z hA
            · have hEq : z = hd := List.mem_singleton.mp hX
              rw [hEq]
              exact hXs hd List.mem_cons_self
        · intro z hz; exact hXs z (List.mem_cons_of_mem _ hz)
        · exact hy
  unfold extractPackageImports dedupStrings at hMem
  apply hSub _ [] (fun _ h => by cases h) _ p hMem
  intro y hy
  rw [List.mem_filterMap] at hy
  rcases hy with ⟨tok, _, hMap⟩
  exact parseOneImportToken_nonempty _ tok y hMap

/-- One auto-discovered binding from a real production source file to the
existing native test suites that import and exercise it. -/
structure ProductionOracleBinding where
  sourcePath : String
  testFiles : List String
  deriving DecidableEq, Repr, Inhabited

/-- Exclude test/dev helper files from discovered production source targets. -/
def isProductionSourcePath (relPath : String) : Bool :=
  !relPath.startsWith "t/" && !relPath.startsWith "dev/" && !relPath.startsWith "benchmarks/"

private def pathStemLower (p : String) : String :=
  let base := (p.splitOn "/").getLast?.getD p
  let stem := if base.endsWith ".ss" then (base.dropEnd 3).toString else base
  stem.toLower

private def hasSubstr (haystack needle : String) : Bool :=
  !needle.isEmpty && (haystack.splitOn needle).length > 1

private def splitAffinityTokens (s : String) : List String :=
  (s.splitOn "-").filter fun tok =>
    tok.length >= 3 && tok != "objects" && tok != "types" && tok != "interface"

/-- Lower score = tighter affinity between a production module `src` and an
existing test file `testFile` (prefers exact stem match, then stem/parent-dir
token overlap, then subsystem dir match, then unit/PBT over heavy E2E tests). -/
def oracleAffinityScore (src testFile : String) : Nat :=
  let tLow := testFile.toLower
  let stem := pathStemLower src
  let parts := (src.splitOn "/").map String.toLower
  let topDir := parts.headD ""
  let subDir := (parts.drop 1).headD ""
  let parentDir := (parts.dropLast.reverse).headD ""
  let stemHits := ((splitAffinityTokens stem).filter (fun tok => hasSubstr tLow tok)).length
  let parentHits := ((splitAffinityTokens parentDir).filter (fun tok => hasSubstr tLow tok)).length
  let stemBonus :=
    if hasSubstr tLow stem then 0
    else 40 - min 36 (stemHits * 12)
  let parentBonus :=
    if !parentDir.isEmpty && hasSubstr tLow parentDir then 0
    else 24 - min 20 (parentHits * 10)
  let subBonus := if !subDir.isEmpty && hasSubstr tLow subDir then 0 else 20
  let topBonus := if !topDir.isEmpty && hasSubstr tLow topDir then 0 else 10
  let suitePenalty :=
    if tLow.startsWith "t/conformance/" then 0
    else if hasSubstr tLow "pbt" || hasSubstr tLow "unit" then 5
    else 10
  stemBonus + parentBonus + subBonus + topBonus + suitePenalty

private def buildOneBinding (testImports : List (String × List String)) (src : String) :
    Option ProductionOracleBinding :=
  let tests := dedupStrings
    (testImports.filterMap fun (tf, imps) => if imps.contains src then some tf else none)
  let sortedTests := tests.mergeSort fun a b =>
    let sa := oracleAffinityScore src a
    let sb := oracleAffinityScore src b
    if sa == sb then a <= b else sa < sb
  if sortedTests.isEmpty then none
  else some { sourcePath := src, testFiles := sortedTests }

/-- Invert a list of `(testFile, importedProductionFiles)` pairs into a sorted,
deduplicated list of `ProductionOracleBinding`s. Every emitted binding has at
least one real test file (`!b.testFiles.isEmpty`). -/
def buildProductionOracleGraph (testImports : List (String × List String)) :
    List ProductionOracleBinding :=
  let allSrcs := dedupStrings (testImports.flatMap Prod.snd)
  let sortedSrcs := allSrcs.mergeSort (fun a b => a <= b)
  sortedSrcs.filterMap (buildOneBinding testImports)

/-- Soundness of graph construction: no discovered production binding ever has
an empty oracle list. -/
theorem buildProductionOracleGraph_no_empty_oracles
    (testImports : List (String × List String)) (b : ProductionOracleBinding)
    (hMem : b ∈ buildProductionOracleGraph testImports) :
    b.testFiles.isEmpty = false := by
  unfold buildProductionOracleGraph at hMem
  rw [List.mem_filterMap] at hMem
  rcases hMem with ⟨src, _, hF⟩
  unfold buildOneBinding at hF
  dsimp only at hF
  split at hF
  · cases hF
  · rename_i hNotEmpty
    cases hF
    exact Bool.eq_false_iff.mpr hNotEmpty

/-- Map a relative Scheme source file (e.g. `std/algorithms/foo.ss`) to its
compiled Gerbil `.ssi` artifact under `<libDir>/<pkgPrefix>/...`. -/
def compiledArtifactPath (libDir pkgPrefix sourcePath : String) : String :=
  let stem :=
    if sourcePath.endsWith ".ss" then
      (sourcePath.dropEnd 3).toString
    else
      sourcePath
  let libClean := if libDir.endsWith "/" then (libDir.dropEnd 1).toString else libDir
  let prefClean := if pkgPrefix.endsWith "/" then (pkgPrefix.dropEnd 1).toString else pkgPrefix
  libClean ++ "/" ++ prefClean ++ "/" ++ stem ++ ".ssi"

theorem compiledArtifactPath_nonempty (libDir pkgPrefix sourcePath : String) :
    (compiledArtifactPath libDir pkgPrefix sourcePath).isEmpty = false := by
  unfold compiledArtifactPath
  cases h : ((if libDir.endsWith "/" then (libDir.dropEnd 1).toString else libDir) ++ "/" ++
             (if pkgPrefix.endsWith "/" then (pkgPrefix.dropEnd 1).toString else pkgPrefix) ++ "/" ++
             (if sourcePath.endsWith ".ss" then (sourcePath.dropEnd 3).toString else sourcePath) ++ ".ssi").isEmpty with
  | false => rfl
  | true =>
      have hEq := String.isEmpty_iff.mp h
      have hLen := congrArg String.length hEq
      simp at hLen

/-- Top-level subsystem name for a relative source path (e.g. `std`, `runtime`, `kernel`). -/
def subsystemOfPath (sourcePath : String) : String :=
  match sourcePath.splitOn "/" with
  | top :: _ => if top.isEmpty then "root" else top
  | [] => "root"

/-! ## 2. Whole-Repo Discovery & Guarded Parallel Mutation Verification CLI -/

private partial def collectSchemeFilesRec (rootDir dir : System.FilePath) (testSuffix : String)
    (acc : Array String) : IO (Array String) := do
  if !(← dir.pathExists) then return acc
  let mut out := acc
  let entries ← dir.readDir
  let rootPrefix := rootDir.toString ++ "/"
  for ent in entries do
    let p := ent.path
    if ← p.isDir then
      out ← collectSchemeFilesRec rootDir p testSuffix out
    else if ent.fileName.endsWith testSuffix then
      let full := p.toString
      let rel := if full.startsWith rootPrefix then (full.drop rootPrefix.length).toString else full
      out := out.push rel
  pure out

/-- Discover `(production .ss -> existing test .ss[])` bindings across `testDirs`.
When `compiledLibDir?` is provided, returns `(allBindings, compiledReadyBindings)`
where `compiledReadyBindings` retains only compiled production sources and ranks
compiled-ready test files (whose imported `pkgPrefix` production modules all have
compiled `.ssi` artifacts) ahead of partially-compiled tests. -/
def discoverProductionOracleGraphWithCompiled (rootDir : System.FilePath) (pkgPrefix : String)
    (testDirs : List String) (compiledLibDir? : Option String)
    (testSuffix : String := "-test.ss") :
    IO (List ProductionOracleBinding × List ProductionOracleBinding) := do
  let mut testFiles : Array String := #[]
  for td in testDirs do
    let dirFp := if td.startsWith "/" then System.FilePath.mk td else rootDir / td
    testFiles ← collectSchemeFilesRec rootDir dirFp testSuffix testFiles
  let mut pairs : List (String × List String) := []
  for tf in testFiles do
    let fp := rootDir / tf
    let body ← IO.FS.readFile fp
    let imps := dedupStrings (extractPackageImports pkgPrefix body ++ extractRelativeImports tf body)
    let mut existing : List String := []
    for src in imps do
      if isProductionSourcePath src then
        if ← (rootDir / src).pathExists then
          existing := src :: existing
    if !existing.isEmpty then
      pairs := (tf, existing.reverse) :: pairs
  let allBindings := buildProductionOracleGraph pairs
  match compiledLibDir? with
  | none => pure (allBindings, allBindings)
  | some libDir =>
      let libBase := if libDir.startsWith "/" then libDir else (rootDir / libDir).toString
      let mut compiledMap : Array (String × Bool) := #[]
      let mut compiledSrcs : List String := []
      for b in allBindings do
        let ok ← (System.FilePath.mk (compiledArtifactPath libBase pkgPrefix b.sourcePath)).pathExists
        compiledMap := compiledMap.push (b.sourcePath, ok)
        if ok then compiledSrcs := b.sourcePath :: compiledSrcs
      let isCompiled (src : String) : Bool :=
        match compiledMap.find? (fun p => p.1 == src) with
        | some (_, ok) => ok
        | none => false
      let readyTests := pairs.filterMap fun (tf, imps) =>
        if imps.all isCompiled then some tf else none
      let isReadyTest (tf : String) : Bool := readyTests.contains tf
      let mut compiledBindings : List ProductionOracleBinding := []
      for b in allBindings do
        if compiledSrcs.contains b.sourcePath then
          let ready := b.testFiles.filter isReadyTest
          let rest := b.testFiles.filter (fun tf => !isReadyTest tf)
          compiledBindings := { sourcePath := b.sourcePath, testFiles := ready ++ rest } :: compiledBindings
      pure (allBindings, compiledBindings.reverse)

/-- Discover all `(production .ss -> existing test .ss[])` bindings across `testDirs`
where the test filename ends with `testSuffix` (default `"-test.ss"` for `gxtest`)
and the imported production `.ss` file exists on disk under `rootDir`. -/
def discoverProductionOracleGraph (rootDir : System.FilePath) (pkgPrefix : String)
    (testDirs : List String) (testSuffix : String := "-test.ss") :
    IO (List ProductionOracleBinding) := do
  let (allBindings, _) ← discoverProductionOracleGraphWithCompiled rootDir pkgPrefix testDirs none testSuffix
  pure allBindings

private structure DiscoveredMutationResult where
  sourcePath : String
  oracleTest : String
  baselineOk : Bool
  cached : Bool
  mutantsKilled : Nat
  mutantsTotal : Nat
  peakRssMb : Nat
  elapsedMs : Nat
  logs : Array String

private def makeMutTempDir (tag : String) : IO System.FilePath := do
  let now ← IO.monoNanosNow
  let pid ← IO.Process.getPID
  let p := System.FilePath.mk s!"/tmp/{tag}-{pid}-{now}"
  IO.FS.createDirAll p
  pure p

private def runOneDiscoveredMutationTarget (policy : GuardPolicy) (rootDir : System.FilePath)
    (cacheDir? : Option System.FilePath) (oracleCmd : String) (oraclePrefixArgs : Array String)
    (mutantsPerFile taskIdx : Nat) (b : ProductionOracleBinding) : IO DiscoveredMutationResult := do
  let t0 ← IO.monoMsNow
  let srcBody ← IO.FS.readFile (rootDir / b.sourcePath)
  let srcHash := hashString128 srcBody
  let mutants := discoverUniqueSourceMutants b.sourcePath srcBody mutantsPerFile
  let candidates := b.testFiles.take 12
  let primaryTest := candidates.headD ""
  if mutants.isEmpty then
    let elapsed := (← IO.monoMsNow) - t0
    return { sourcePath := b.sourcePath, oracleTest := primaryTest, baselineOk := true,
             cached := false, mutantsKilled := 0, mutantsTotal := 0,
             peakRssMb := 0, elapsedMs := elapsed, logs := #[] }
  -- 1. Check content-addressed cache across ranked candidate oracles first.
  if let some cd := cacheDir? then
    for cand in candidates do
      let candFp := rootDir / cand
      if ← candFp.pathExists then
        let testBody ← IO.FS.readFile candFp
        let oArgs := oraclePrefixArgs.push cand
        let cid : SourceMutationCacheIdentity :=
          { sourcePath := b.sourcePath
            sourceHash := srcHash
            oracleHash := hashString128 testBody
            oracleCmd := oracleCmd
            oracleArgs := oArgs.toList
            mutantsPerFile := mutantsPerFile }
        let key := hashString128 cid.canonicalString
        if ← (cd / System.FilePath.mk s!"{key}.ok").pathExists then
          let elapsed := (← IO.monoMsNow) - t0
          return { sourcePath := b.sourcePath, oracleTest := cand, baselineOk := true,
                   cached := true, mutantsKilled := mutants.length, mutantsTotal := mutants.length,
                   peakRssMb := 0, elapsedMs := elapsed, logs := #[] }
  -- 2. Select the highest-affinity candidate oracle whose baseline passes cleanly.
  let mut selected? : Option (String × Array String × SourceMutationCacheIdentity × String) := none
  let mut peak : Nat := 0
  let mut firstFailLogs : Array String := #[]
  for cand in candidates do
    if selected?.isNone then
      let candFp := rootDir / cand
      if ← candFp.pathExists then
        let testBody ← IO.FS.readFile candFp
        let oArgs := oraclePrefixArgs.push cand
        let baseOut ← runGuardedProcess policy oracleCmd oArgs (some rootDir)
        if baseOut.peakRssMb > peak then peak := baseOut.peakRssMb
        let baseOk := baseOut.exitCode == 0 && !baseOut.timedOut && !baseOut.oomKilled
        if baseOk then
          let cid : SourceMutationCacheIdentity :=
            { sourcePath := b.sourcePath
              sourceHash := srcHash
              oracleHash := hashString128 testBody
              oracleCmd := oracleCmd
              oracleArgs := oArgs.toList
              mutantsPerFile := mutantsPerFile }
          selected? := some (cand, oArgs, cid, hashString128 cid.canonicalString)
        else if firstFailLogs.isEmpty then
          firstFailLogs := firstFailLogs.push s!"[MUTATE-BASELINE-FAIL] src={b.sourcePath} test={cand} rc={baseOut.exitCode}"
          if !baseOut.stderr.isEmpty then firstFailLogs := firstFailLogs.push baseOut.stderr
  match selected? with
  | none =>
      let elapsed := (← IO.monoMsNow) - t0
      pure { sourcePath := b.sourcePath, oracleTest := primaryTest, baselineOk := false,
             cached := false, mutantsKilled := 0, mutantsTotal := mutants.length,
             peakRssMb := peak, elapsedMs := elapsed, logs := firstFailLogs }
  | some (oracleTest, oracleArgs, id, key) =>
      let mut logs : Array String := #[]
      let tmpDir ← makeMutTempDir s!"leanpoo-verify-mut-{taskIdx}"
      let mut verdicts : Array SourceMutantVerdict := #[]
      let fallbackCands := (candidates.filter (fun c => c != oracleTest)).take 2
      let mut fallbackChecked : Bool := false
      let mut fallbackReady : Array (String × Array String) := #[]
      try
        let mut idx : Nat := 0
        for m in mutants do
          let (mv0, rss, mLogs0) ← runGerbilSourceMutant policy rootDir tmpDir idx m oracleCmd oracleArgs
          if rss > peak then peak := rss
          let mut mv := mv0
          let mut mLogs := mLogs0
          -- Only if a mutant survives the primary oracle, verify against up to 2
          -- next-highest-affinity passing candidate oracles (zero extra cost on kills).
          if !mv.passed && !fallbackCands.isEmpty then
            if !fallbackChecked then
              fallbackChecked := true
              for fc in fallbackCands do
                let fcFp := rootDir / fc
                if ← fcFp.pathExists then
                  let fcArgs := oraclePrefixArgs.push fc
                  let fcBase ← runGuardedProcess policy oracleCmd fcArgs (some rootDir)
                  if fcBase.peakRssMb > peak then peak := fcBase.peakRssMb
                  if fcBase.exitCode == 0 && !fcBase.timedOut && !fcBase.oomKilled then
                    fallbackReady := fallbackReady.push (fc, fcArgs)
            let mut fIdx : Nat := 0
            for (fc, fcArgs) in fallbackReady do
              if !mv.passed then
                let (fmv, frss, fmLogs) ←
                  runGerbilSourceMutant policy rootDir tmpDir (idx * 10 + fIdx + 100) m oracleCmd fcArgs
                if frss > peak then peak := frss
                if fmv.passed then
                  mv := fmv
                  mLogs := fmLogs.push s!"[MUTATE-KILLED-FALLBACK] src={b.sourcePath} mutant={m.name} oracle={fc}"
              fIdx := fIdx + 1
          logs := logs ++ mLogs
          verdicts := verdicts.push mv
          idx := idx + 1
      finally
        try IO.FS.removeDirAll tmpDir catch _ => pure ()
      let vList := verdicts.toList
      let killed := (vList.filter SourceMutantVerdict.passed).length
      let passed := sourceMutationCampaignPassed true vList
      if passed then
        if let some cd := cacheDir? then
          IO.FS.createDirAll cd
          let pid ← IO.Process.getPID
          let tmp := cd / System.FilePath.mk s!".tmp-{key}-{pid}"
          let dst := cd / System.FilePath.mk s!"{key}.ok"
          IO.FS.writeFile tmp s!"source={b.sourcePath}\noracle={oracleTest}\nkilled={killed}/{vList.length}\nidentity={id.canonicalString}\n"
          IO.FS.rename tmp dst
      let elapsed := (← IO.monoMsNow) - t0
      pure { sourcePath := b.sourcePath, oracleTest := oracleTest, baselineOk := true,
             cached := false, mutantsKilled := killed, mutantsTotal := vList.length,
             peakRssMb := peak, elapsedMs := elapsed, logs := logs }

private def matchesOnlyFilters (filters : List String) (path : String) : Bool :=
  if filters.isEmpty then true
  else filters.any fun pat => (path.splitOn pat).length > 1

/-- CLI mode `--verify-mutations`: auto-discovers `(production .ss -> existing test)`
mappings across the repository and runs isolated real-code mutation verification
directly against existing native tests (`gxtest` / `gxi`) under `ProcessGuard`. -/
def runVerifyMutationsCli (args : List String) : IO UInt32 := do
  let rec parse (rootStr pkgPrefix oracleCmd : String) (oraclePrefix : Array String)
      (testDirs : Array String) (onlyFilters : Array String)
      (compiledLibDir? cacheDir? : Option String)
      (maxFiles mutantsPerFile workers timeoutMs maxRssMb : Nat)
      (listOnly noCache strict quiet : Bool) :
      List String →
        IO (String × String × String × Array String × Array String × Array String ×
            Option String × Option String × Nat × Nat × Nat × Nat × Nat × Bool × Bool × Bool × Bool)
    | [] =>
        pure (rootStr, pkgPrefix, oracleCmd, oraclePrefix, testDirs, onlyFilters, compiledLibDir?,
              cacheDir?, maxFiles, mutantsPerFile, workers, timeoutMs, maxRssMb, listOnly, noCache, strict, quiet)
    | "--verify-mutations" :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--root" :: v :: rest =>
        parse v pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--pkg-prefix" :: v :: rest =>
        parse rootStr v oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--test-dir" :: v :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix (testDirs.push v) onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--oracle-cmd" :: v :: rest =>
        parse rootStr pkgPrefix v oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--oracle-arg" :: v :: rest =>
        parse rootStr pkgPrefix oracleCmd (oraclePrefix.push v) testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--only" :: v :: rest =>
        let parts := (v.splitOn ",").filter (fun s => !s.isEmpty)
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs (onlyFilters ++ parts.toArray) compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--compiled-lib-dir" :: v :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters (some v) cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--cache-dir" :: v :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? (some v) maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--max-files" :: v :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? (v.toNat?.getD maxFiles) mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--mutants-per-file" :: v :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles (max 1 (v.toNat?.getD mutantsPerFile)) workers timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--workers" :: v :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile (max 1 (v.toNat?.getD workers)) timeoutMs maxRssMb listOnly noCache strict quiet rest
    | "--timeout-ms" :: v :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers (v.toNat?.getD timeoutMs) maxRssMb listOnly noCache strict quiet rest
    | "--max-rss-mb" :: v :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs (v.toNat?.getD maxRssMb) listOnly noCache strict quiet rest
    | "--list" :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb true noCache strict quiet rest
    | "--no-cache" :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly true strict quiet rest
    | "--strict" :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache true quiet rest
    | "--quiet" :: rest =>
        parse rootStr pkgPrefix oracleCmd oraclePrefix testDirs onlyFilters compiledLibDir? cacheDir? maxFiles mutantsPerFile workers timeoutMs maxRssMb listOnly noCache strict true rest
    | other :: _ =>
        throw (IO.userError s!"Unknown --verify-mutations CLI flag: {other}")
  let (rootStr, pkgPrefix, oracleCmd, oraclePrefix, testDirs, onlyFilters, compiledLibDir?, cacheDir?,
       maxFiles, mutantsPerFile, workers, timeoutMs, maxRssMb, listOnly, noCache, strict, quiet) ←
    parse "." "" "gxtest" #[] #[] #[] none none 0 2 4 60000 2048 false false false false args
  if pkgPrefix.isEmpty || testDirs.isEmpty then
    IO.eprintln "Usage: leanpoo-verify --verify-mutations --pkg-prefix <pkg> --test-dir <dir>... [--root <dir>] [--compiled-lib-dir <dir>] [--oracle-cmd gxtest] [--only <substr>...] [--max-files N] [--mutants-per-file K] [--cache-dir <dir>] [--workers N] [--list] [--strict]"
    return 2
  let t0 ← IO.monoMsNow
  let rootDir := System.FilePath.mk rootStr
  let (allBindings, compiledBindings) ←
    discoverProductionOracleGraphWithCompiled rootDir pkgPrefix testDirs.toList compiledLibDir?
  let filtered := compiledBindings.filter fun b => matchesOnlyFilters onlyFilters.toList b.sourcePath
  let selected := if maxFiles > 0 then filtered.take maxFiles else filtered
  if listOnly then
    for b in selected do
      IO.println s!"  {b.sourcePath} -> {b.testFiles.length} test(s) [primary={b.testFiles.headD ""}]"
    let elapsed := (← IO.monoMsNow) - t0
    IO.println s!"LEANPOO_VERIFY_DISCOVERY_SUMMARY total_bound_sources={allBindings.length} compiled={compiledBindings.length} selected={selected.length} elapsed_ms={elapsed}"
    return 0
  if selected.isEmpty then
    IO.eprintln s!"[VERIFY-MUTATIONS-ERROR] No production-to-test bindings matched in {rootStr}"
    return 1
  let policy : GuardPolicy := { timeoutMs := timeoutMs, maxRssMb := maxRssMb, rayonThreads := 1 }
  let effCache? := if noCache then none else cacheDir?.map System.FilePath.mk
  let arr := selected.toArray
  let batchSize := max 1 workers
  let mut results : Array DiscoveredMutationResult := #[]
  let mut startIdx : Nat := 0
  while startIdx < arr.size do
    let endIdx := min arr.size (startIdx + batchSize)
    let mut tasks : Array (Task (Except IO.Error DiscoveredMutationResult)) := #[]
    for i in [startIdx:endIdx] do
      let b := arr[i]!
      let task ← IO.asTask (prio := .dedicated)
        (runOneDiscoveredMutationTarget policy rootDir effCache? oracleCmd oraclePrefix mutantsPerFile i b)
      tasks := tasks.push task
    for task in tasks do
      match task.get with
      | .ok r => results := results.push r
      | .error e =>
          IO.eprintln s!"[VERIFY-MUTATIONS-TASK-ERROR] {e}"
          results := results.push
            { sourcePath := "<error>", oracleTest := "", baselineOk := false,
              cached := false, mutantsKilled := 0, mutantsTotal := 1,
              peakRssMb := 0, elapsedMs := 0, logs := #[] }
    startIdx := endIdx
  let mut totalKilled : Nat := 0
  let mut totalMutants : Nat := 0
  let mut baseFails : Nat := 0
  let mut cachedCount : Nat := 0
  let mut peakRssMb : Nat := 0
  let mut subNames : List String := []
  for r in results do
    totalKilled := totalKilled + r.mutantsKilled
    totalMutants := totalMutants + r.mutantsTotal
    if !r.baselineOk then baseFails := baseFails + 1
    if r.cached then cachedCount := cachedCount + 1
    if r.peakRssMb > peakRssMb then peakRssMb := r.peakRssMb
    let sub := subsystemOfPath r.sourcePath
    if !subNames.contains sub then subNames := subNames ++ [sub]
    for ln in r.logs do IO.eprintln ln
    if !quiet || !r.baselineOk || r.mutantsKilled < r.mutantsTotal then
      let tag :=
        if !r.baselineOk then "BASE-FAIL"
        else if r.mutantsKilled == r.mutantsTotal then "KILLED"
        else "SURVIVED"
      IO.println s!"  [{tag}] {r.sourcePath} oracle={r.oracleTest} mutants={r.mutantsKilled}/{r.mutantsTotal} cached={r.cached} rss={r.peakRssMb}MB elapsed_ms={r.elapsedMs}"
  for sub in subNames do
    let rs := results.toList.filter (fun r => subsystemOfPath r.sourcePath == sub)
    let sk := rs.foldl (fun acc r => acc + r.mutantsKilled) 0
    let sm := rs.foldl (fun acc r => acc + r.mutantsTotal) 0
    let sb := (rs.filter (fun r => !r.baselineOk)).length
    IO.println s!"  [SUBSYSTEM] {sub} tested={rs.length} baseline_failed={sb} killed={sk}/{sm} survived={sm - sk}"
  let survivors := totalMutants - totalKilled
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_VERIFY_MUTATIONS_SUMMARY discovered={allBindings.length} compiled={compiledBindings.length} tested={results.size} cached={cachedCount} baseline_failed={baseFails} killed={totalKilled}/{totalMutants} survived={survivors} peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  let ok := baseFails == 0 && (!strict || survivors == 0)
  pure (if ok then 0 else 1)

end LeanPoo.Verification
