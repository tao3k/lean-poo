import LeanPoo.Quint.Cache
import LeanPoo.Verification.Feature
import LeanPoo.Verification.ProcessGuard
import LeanPoo.Verification.Conformance

/-!
  Real Production-Code Mutation Refutation & Native Isolated Overlay Engine
  (`LeanPoo.Verification.SourceMutation`).

  Part of `LeanPoo.Verification` (NOT a separate wrapper framework):
  1. **Automatic Unique-Anchor Production Mutation Discovery**:
     Scans real production source files (`.ss`, `.c`, `.rs`, `.lean`, etc.)
     for boundary/guard operators and retains ONLY mutants whose original line
     occurs strictly once (`discoverUniqueSourceMutants_all_unique`).
  2. **Native Lean Isolated Shadow-Symlink Overlay Execution**:
     Builds an ephemeral read-only symlink shadow tree under `/tmp` replacing
     strictly ONE production file with its mutated copy, compiles that single
     file into `<overlay>/lib` (for Gerbil Scheme via `gxc`), and executes the
     EXISTING native test/conformance oracle with `<overlay>/lib` prepended to
     `GERBIL_LOADPATH` under `ProcessGuard` — ZERO live working-tree edits and
     ZERO external Scheme wrapper scripts.
  3. **Kernel-Proved Soundness Theorems** (`0 sorryAx`, `0 native_decide`):
     - `discoverUniqueSourceMutants_all_unique`
     - `sourceMutationCampaign_sound_rejects_survivor`
     - `sourceMutationCache_invalidated_by_source_change`
     - `sourceMutationCache_invalidated_by_oracle_change`
-/

namespace LeanPoo.Verification

open LeanPoo.Quint

/-! ## 1. Pure Unique-Anchor Production Mutation Models & Kernel Theorems -/

/-- One concrete mutation applied to a real production source file. -/
structure SourceMutantSpec where
  name : String
  sourcePath : String
  original : String
  mutant : String
  deriving DecidableEq, Repr

/-- High-signal non-equivalent guard/comparison mutation operators
(Scheme/Lisp + C/Rust/Lean). Avoids equivalent clamp mutations (`>` -> `>=` on
`if x > cap then cap else x`) while ruthlessly catching untested guards. -/
def defaultSourceMutantOperators : List (String × String × String) :=
  [ ("fxle-to-fxgt", "fx<=", "fx>"),
    ("fxge-to-fxlt", "fx>=", "fx<"),
    ("fxlt-to-fxgt", "fx<", "fx>"),
    ("fxgt-to-fxlt", "fx>", "fx<"),
    ("fxmin-to-fxmax", "(fxmin ", "(fxmax "),
    ("fxmax-to-fxmin", "(fxmax ", "(fxmin "),
    ("flle-to-flgt", "fl<=", "fl>"),
    ("flge-to-fllt", "fl>=", "fl<"),
    ("fllt-to-flgt", "fl<", "fl>"),
    ("flgt-to-fllt", "fl>", "fl<"),
    ("le-to-gt", "<=", ">"),
    ("ge-to-lt", ">=", "<"),
    ("eq-to-ne", "==", "!=") ]

/-- Skip blank lines and comment lines across Scheme, Lean, C/Rust, and Python. -/
def isNonCodeLine (trimmed : String) : Bool :=
  trimmed.isEmpty ||
    trimmed.startsWith ";" ||
    trimmed.startsWith "--" ||
    trimmed.startsWith "//" ||
    trimmed.startsWith "#" ||
    trimmed.startsWith "/*" ||
    trimmed.startsWith "*"

/-- Split a single source line into `(codePrefix, trailingComment)` at the first
unquoted inline comment marker (`;`, `--`, or `//`), respecting string literals
and backslash escapes so operators inside trailing comments are never mutated. -/
def splitInlineComment (line : String) : String × String :=
  let rec go (inStr esc : Bool) (acc : List Char) : List Char → String × String
    | [] => (String.ofList acc.reverse, "")
    | c :: rest =>
        if inStr then
          if esc then go true false (c :: acc) rest
          else if c == '\\' then go true true (c :: acc) rest
          else if c == '"' then go false false (c :: acc) rest
          else go true false (c :: acc) rest
        else
          if c == '"' then go true false (c :: acc) rest
          else if c == ';' then (String.ofList acc.reverse, String.ofList (c :: rest))
          else
            match rest with
            | c2 :: _ =>
                if (c == '-' && c2 == '-') || (c == '/' && c2 == '/') then
                  (String.ofList acc.reverse, String.ofList (c :: rest))
                else
                  go false false (c :: acc) rest
            | [] => (String.ofList (c :: acc).reverse, "")
  go false false [] line.toList

/-- Find the first safe single-occurrence operator mutation on a single code line,
searching ONLY the executable code prefix before any trailing inline comment. -/
def firstSourceLineMutation? (line : String) : Option (String × String) :=
  let (codePart, commentSuffix) := splitInlineComment line
  let trimmed := codePart.trimAscii.toString
  if isNonCodeLine trimmed || trimmed.length < 8 then
    none
  else
    defaultSourceMutantOperators.findSome? fun (tag, needle, repl) =>
      if countOccurrences codePart needle == 1 then
        let mutatedCode := codePart.replace needle repl
        if mutatedCode != codePart then some (tag, mutatedCode ++ commentSuffix) else none
      else
        none

/-- Discover EVERY unique-anchor mutation across the entire source file. -/
def discoverAllUniqueSourceMutants (sourcePath source : String) :
    List SourceMutantSpec :=
  let rec go (idx : Nat) (acc : List SourceMutantSpec) : List String → List SourceMutantSpec
    | [] => acc.reverse
    | line :: rest =>
        match firstSourceLineMutation? line with
        | none => go (idx + 1) acc rest
        | some (tag, mutatedLine) =>
            if countOccurrences source line == 1 then
              let spec : SourceMutantSpec :=
                { name := s!"mut-{tag}-L{idx + 1}"
                  sourcePath := sourcePath
                  original := line
                  mutant := mutatedLine }
              go (idx + 1) (spec :: acc) rest
            else
              go (idx + 1) acc rest
  go 0 [] (source.splitOn "\n")

/-- Evenly stratify up to `maxMutants` candidates across the whole file
(first, evenly spaced interior, last) instead of clustering only near line 1. -/
def selectSpreadMutants (cands : List SourceMutantSpec) (maxMutants : Nat) :
    List SourceMutantSpec :=
  let n := cands.length
  if maxMutants == 0 || n == 0 then
    []
  else if n <= maxMutants then
    cands
  else if maxMutants == 1 then
    cands.take 1
  else
    let arr := cands.toArray
    (List.range maxMutants).filterMap fun k =>
      let pos := (k * (n - 1)) / (maxMutants - 1)
      arr[pos]?

/-- Deterministically discover up to `maxMutants` whole-file stratified
unique-anchor mutations in `source`. Every returned mutant satisfies
`countOccurrences source m.original = 1`. -/
def discoverUniqueSourceMutants (sourcePath source : String) (maxMutants : Nat) :
    List SourceMutantSpec :=
  selectSpreadMutants (discoverAllUniqueSourceMutants sourcePath source) maxMutants

private theorem discoverAllUniqueSourceMutants_go_unique (sourcePath source : String)
    (idx : Nat) (acc : List SourceMutantSpec) (lines : List String)
    (hAcc : ∀ m ∈ acc, countOccurrences source m.original = 1) :
    ∀ m ∈ discoverAllUniqueSourceMutants.go sourcePath source idx acc lines,
      countOccurrences source m.original = 1 := by
  induction lines generalizing idx acc with
  | nil =>
      intro m hm
      simp only [discoverAllUniqueSourceMutants.go, List.mem_reverse] at hm
      exact hAcc m hm
  | cons line rest ih =>
      unfold discoverAllUniqueSourceMutants.go
      cases hMut : firstSourceLineMutation? line with
      | none =>
          exact ih (idx + 1) acc hAcc
      | some pair =>
          rcases pair with ⟨tag, mutatedLine⟩
          dsimp only
          split
          · rename_i hCnt
            have hEq1 : countOccurrences source line = 1 := beq_iff_eq.mp hCnt
            apply ih (idx + 1)
            intro m hm
            rcases List.mem_cons.mp hm with rfl | hOld
            · exact hEq1
            · exact hAcc m hOld
          · exact ih (idx + 1) acc hAcc

theorem selectSpreadMutants_subset (cands : List SourceMutantSpec) (maxMutants : Nat)
    (m : SourceMutantSpec) (hMem : m ∈ selectSpreadMutants cands maxMutants) :
    m ∈ cands := by
  unfold selectSpreadMutants at hMem
  dsimp only at hMem
  split at hMem
  · cases hMem
  · split at hMem
    · exact hMem
    · split at hMem
      · exact List.mem_of_mem_take hMem
      · rw [List.mem_filterMap] at hMem
        rcases hMem with ⟨k, _, hGet⟩
        exact List.mem_of_getElem? (by simpa using hGet)

/-- Soundness of automatic production-source mutant discovery: every discovered
stratified mutant matches strictly once in `source`. -/
theorem discoverUniqueSourceMutants_all_unique (sourcePath source : String)
    (maxMutants : Nat) (m : SourceMutantSpec)
    (hMem : m ∈ discoverUniqueSourceMutants sourcePath source maxMutants) :
    countOccurrences source m.original = 1 := by
  have hAll : m ∈ discoverAllUniqueSourceMutants sourcePath source :=
    selectSpreadMutants_subset _ maxMutants m hMem
  unfold discoverAllUniqueSourceMutants at hAll
  exact discoverAllUniqueSourceMutants_go_unique sourcePath source 0 []
    (source.splitOn "\n") (fun _ h => by cases h) m hAll

/-- Outcome of executing one real-code production mutant against an existing oracle. -/
structure SourceMutantVerdict where
  name : String
  sourcePath : String
  uniqueAnchor : Bool
  killed : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- A production-source mutant check passes iff its anchor was unique, the
oracle actively killed it, and neither resource guard tripped. -/
def SourceMutantVerdict.passed (v : SourceMutantVerdict) : Bool :=
  v.uniqueAnchor && v.killed && !v.timedOut && !v.oomKilled

/-- A real-code mutation refutation campaign passes iff baseline passed, at least
one production mutant ran, and EVERY production mutant was killed. -/
def sourceMutationCampaignPassed (baselinePassed : Bool)
    (verdicts : List SourceMutantVerdict) : Bool :=
  baselinePassed && !verdicts.isEmpty && verdicts.all SourceMutantVerdict.passed

/-- Anti-confirmation-bias soundness theorem: any surviving production-code mutant
(or ambiguous anchor / timeout / OOM) fails the mutation campaign. -/
theorem sourceMutationCampaign_sound_rejects_survivor (baselinePassed : Bool)
    (verdicts : List SourceMutantVerdict) (v : SourceMutantVerdict) (hMem : v ∈ verdicts)
    (hBad : v.killed = false ∨ v.uniqueAnchor = false ∨ v.timedOut = true ∨ v.oomKilled = true) :
    sourceMutationCampaignPassed baselinePassed verdicts = false := by
  unfold sourceMutationCampaignPassed
  have hNotPassed : v.passed = false := by
    unfold SourceMutantVerdict.passed
    rcases hBad with h | h | h | h <;> simp [h]
  have hAllFalse : verdicts.all SourceMutantVerdict.passed = false := by
    rw [List.all_eq_false]
    exact ⟨v, hMem, by simp [hNotPassed]⟩
  simp [hAllFalse]

/-- Exact source- and oracle-bound cache identity for production-code mutation refutation. -/
structure SourceMutationCacheIdentity where
  sourcePath : String
  sourceHash : String
  oracleHash : String
  oracleCmd : String
  oracleArgs : List String
  mutantsPerFile : Nat
  deriving DecidableEq, Repr

def SourceMutationCacheIdentity.canonicalString (id : SourceMutationCacheIdentity) : String :=
  String.intercalate "|"
    [ "src-mutation-v3",
      id.sourcePath,
      id.sourceHash,
      id.oracleHash,
      id.oracleCmd,
      String.intercalate "," id.oracleArgs,
      toString id.mutantsPerFile ]

theorem sourceMutationCache_invalidated_by_source_change (id1 id2 : SourceMutationCacheIdentity)
    (hNe : id1.sourceHash ≠ id2.sourceHash) : id1 ≠ id2 := by
  intro hEq
  exact hNe (congrArg SourceMutationCacheIdentity.sourceHash hEq)

theorem sourceMutationCache_invalidated_by_oracle_change (id1 id2 : SourceMutationCacheIdentity)
    (hNe : id1.oracleHash ≠ id2.oracleHash) : id1 ≠ id2 := by
  intro hEq
  exact hNe (congrArg SourceMutationCacheIdentity.oracleHash hEq)

/-- Lift a production-code mutation campaign into the top-level `VerificationVerdict`. -/
def toSourceMutationVerdict (targetName : String) (baselinePassed : Bool)
    (verdicts : List SourceMutantVerdict) : VerificationVerdict :=
  let killed := (verdicts.filter SourceMutantVerdict.passed).length
  let ok := sourceMutationCampaignPassed baselinePassed verdicts
  { featureName := "source-mutation:" ++ targetName
    kind := .sourceMutation
    targetsRun := 1
    targetsPassed := if ok then 1 else 0
    targetsFailed := if ok then 0 else 1
    mutantsKilled := killed
    mutantsTotal := verdicts.length }

/-! ## 2. Native Lean Shadow-Symlink Overlay Builder & Gerbil Overlay Executor -/

private def splitRelPath (relPath : String) : List String :=
  (relPath.splitOn "/").filter (fun p => !p.isEmpty && p != ".")

private def createSymlink (target linkPath : System.FilePath) : IO Unit := do
  let out ← IO.Process.output { cmd := "ln", args := #["-sfn", target.toString, linkPath.toString] }
  if out.exitCode != 0 then
    throw (IO.userError s!"ln -sfn failed ({target} -> {linkPath}): {out.stderr}")

/-- Build a read-only shadow symlink tree under `shadowRoot` mirroring `repoRoot`,
expanding only the directory chain along `relPath` and substituting strictly the
leaf file with `mutantFile` (NEVER modifying `repoRoot`). -/
def buildShadowOverlayTree (repoRoot shadowRoot mutantFile : System.FilePath)
    (relPath : String) : IO System.FilePath := do
  let parts := splitRelPath relPath
  if parts.isEmpty then
    throw (IO.userError s!"Invalid empty relative source path: {relPath}")
  IO.FS.createDirAll shadowRoot
  let rec descend (curRepo curShadow : System.FilePath) : List String → IO System.FilePath
    | [] => pure curShadow
    | [leaf] => do
        let entries ← curRepo.readDir
        for ent in entries do
          if ent.fileName != leaf && ent.fileName != ".git" then
            createSymlink ent.path (curShadow / ent.fileName)
        let leafLink := curShadow / leaf
        createSymlink mutantFile leafLink
        pure leafLink
    | dir :: rest => do
        let entries ← curRepo.readDir
        for ent in entries do
          if ent.fileName != dir && ent.fileName != ".git" then
            createSymlink ent.path (curShadow / ent.fileName)
        let nextShadow := curShadow / dir
        IO.FS.createDirAll nextShadow
        descend (curRepo / dir) nextShadow rest
  descend repoRoot shadowRoot parts

/-- Return the file extension including leading dot (e.g. `".rs"`, `".py"`,
`".ss"`), or `""` when the filename has no dot. -/
private def fileExtensionOf (path : String) : String :=
  let base := (path.splitOn "/").getLastD path
  let parts := base.splitOn "."
  if parts.length <= 1 then "" else "." ++ parts.getLastD ""

/-- Build a declarative Gerbil Scheme `OverlayAdapter` (convenience preset used
by legacy `--verify-mutations` discovery; downstream manifests may declare ANY
language adapter via `"overlayAdapters"` / `"overlay"` in JSON). -/
def gerbilOverlayAdapter (oracleCmd : String) : OverlayAdapter :=
  let gxPrefix :=
    if oracleCmd == "gxtest" || oracleCmd.endsWith "/gxtest" then
      ["--cache-dir", "{case}/gxtest-cache", "--cas-dir", "{case}/gxtest-cas",
       "--no-daemon", "--no-zygote"]
    else []
  { buildCmd := some "gxc"
    buildArgs := ["-d", "{lib}", "{shadow}"]
    runInOverlay := false
    envPrepend := [("GERBIL_LOADPATH", "{lib}")]
    oraclePrefixArgs := gxPrefix }

/-- Run one language-agnostic production-source mutant inside an isolated `/tmp`
shadow-symlink overlay directory using the caller's declarative `OverlayAdapter`:
1. Replaces strictly ONE source file `{source}` (preserving its extension) in
   the ephemeral shadow tree `{overlay}` (NEVER touching `repoRoot`).
2. Expands `{overlay}`, `{lib}`, `{source}`, `{shadow}`, `{root}`, `{case}`
   placeholders across optional `buildArgs`, `envPrepend`, `envSet`, and
   `oraclePrefixArgs`.
3. Runs optional `buildCmd` (a compiler/typechecker error counts as killed).
4. Runs `oracleCmd` with `oraclePrefixArgs ++ oracleArgs` under `ProcessGuard`. -/
def runOverlaySourceMutant (policy : GuardPolicy) (repoRoot tmpRoot : System.FilePath)
    (idx : Nat) (m : SourceMutantSpec) (adapter : OverlayAdapter)
    (oracleCmd : String) (oracleArgs : Array String) :
    IO (SourceMutantVerdict × Nat × Array String) := do
  let origFp := repoRoot / m.sourcePath
  if !(← origFp.pathExists) then
    return ({ name := m.name, sourcePath := m.sourcePath, uniqueAnchor := false, killed := false },
            0, #[s!"[SRC-MUTANT-MISSING] file={m.sourcePath}"])
  let origBody ← IO.FS.readFile origFp
  match applyUniqueFault origBody m.original m.mutant with
  | none =>
      let occ := countOccurrences origBody m.original
      return ({ name := m.name, sourcePath := m.sourcePath, uniqueAnchor := false, killed := false },
              0, #[s!"[SRC-MUTANT-ANCHOR] mutant={m.name} file={m.sourcePath} occurrences={occ}"])
  | some mutatedBody =>
      let caseDir := tmpRoot / s!"src-mut-{idx}"
      let ext := fileExtensionOf m.sourcePath
      let mutFile := caseDir / s!"mutated{ext}"
      let srcRoot := caseDir / "src"
      let libRoot := caseDir / "lib"
      IO.FS.createDirAll libRoot
      IO.FS.writeFile mutFile mutatedBody
      let shadowTarget ← buildShadowOverlayTree repoRoot srcRoot mutFile m.sourcePath
      let vars : List (String × String) :=
        [ ("{overlay}", srcRoot.toString),
          ("{lib}", libRoot.toString),
          ("{source}", m.sourcePath),
          ("{shadow}", shadowTarget.toString),
          ("{root}", repoRoot.toString),
          ("{case}", caseDir.toString) ]
      let mut extraEnv : Array (String × Option String) := #[]
      for (k, rawVal) in adapter.envPrepend do
        let val := expandOverlayTemplate vars rawVal
        let cur := (← IO.getEnv k).getD ""
        let merged := if cur.isEmpty then val else s!"{val}:{cur}"
        extraEnv := extraEnv.push (k, some merged)
      for (k, rawVal) in adapter.envSet do
        extraEnv := extraEnv.push (k, some (expandOverlayTemplate vars rawVal))
      let workDir := if adapter.runInOverlay then srcRoot else repoRoot
      let mut peak : Nat := 0
      if let some bCmd := adapter.buildCmd then
        let bArgs := (adapter.buildArgs.map (expandOverlayTemplate vars)).toArray
        let cOut ← runGuardedProcess policy bCmd bArgs (some workDir) extraEnv
        peak := cOut.peakRssMb
        if cOut.timedOut || cOut.oomKilled then
          return ({ name := m.name, sourcePath := m.sourcePath, uniqueAnchor := true,
                    killed := false, timedOut := cOut.timedOut, oomKilled := cOut.oomKilled },
                  peak, #[s!"[SRC-MUTANT-COMPILE-GUARD] mutant={m.name} file={m.sourcePath} timedOut={cOut.timedOut} oom={cOut.oomKilled}"])
        if cOut.exitCode != 0 then
          return ({ name := m.name, sourcePath := m.sourcePath, uniqueAnchor := true, killed := true },
                  peak, #[])
      let prefixArgs := (adapter.oraclePrefixArgs.map (expandOverlayTemplate vars)).toArray
      let effectiveOracleArgs := prefixArgs ++ oracleArgs
      let rOut ← runGuardedProcess policy oracleCmd effectiveOracleArgs (some workDir) extraEnv
      if rOut.peakRssMb > peak then peak := rOut.peakRssMb
      let killed := rOut.exitCode != 0 && !rOut.timedOut && !rOut.oomKilled
      let logs :=
        if killed then #[]
        else #[s!"[SRC-MUTANT-SURVIVED] mutant={m.name} file={m.sourcePath} original={m.original.trimAscii.toString} => {m.mutant.trimAscii.toString}"]
      pure ({ name := m.name, sourcePath := m.sourcePath, uniqueAnchor := true, killed := killed,
              timedOut := rOut.timedOut, oomKilled := rOut.oomKilled }, peak, logs)

/-- Backwards-compatible Gerbil overlay preset delegating to `runOverlaySourceMutant`. -/
def runGerbilSourceMutant (policy : GuardPolicy) (repoRoot tmpRoot : System.FilePath)
    (idx : Nat) (m : SourceMutantSpec) (oracleCmd : String) (oracleArgs : Array String) :
    IO (SourceMutantVerdict × Nat × Array String) :=
  runOverlaySourceMutant policy repoRoot tmpRoot idx m (gerbilOverlayAdapter oracleCmd) oracleCmd oracleArgs

private def makeSuiteMutTempDir (tag : String) : IO System.FilePath := do
  let now ← IO.monoNanosNow
  let pid ← IO.Process.getPID
  let p := System.FilePath.mk s!"/tmp/{tag}-{pid}-{now}"
  IO.FS.createDirAll p
  pure p

private structure SuiteTargetMutationResult where
  verdicts : List VerificationVerdict
  totalKilled : Nat
  totalMutants : Nat
  cachedSources : Nat
  failedSources : Nat
  peakRssMb : Nat
  stdoutLines : Array String
  stderrLines : Array String

private def runOneSuiteTargetMutations (policy : GuardPolicy) (root : System.FilePath)
    (o : RefuteSuiteOutcome) (mutantsPerFile taskIdx : Nat)
    (cacheDir? : Option System.FilePath) : IO SuiteTargetMutationResult := do
  let e := o.entry
  let allSources := e.sourceFiles
  if allSources.isEmpty then
    return { verdicts := [], totalKilled := 0, totalMutants := 0, cachedSources := 0,
             failedSources := 0, peakRssMb := 0, stdoutLines := #[], stderrLines := #[] }
  let specFp := resolveUnderRoot root e.specPath
  let specHash ←
    if ← specFp.pathExists then
      pure (hashString128 (← IO.FS.readFile specFp))
    else
      pure "missing"
  let resolvedImplArgs ← resolveOracleArgs root e.implArgs
  let mut verdicts : List VerificationVerdict := []
  let mut totalKilled : Nat := 0
  let mut totalMutants : Nat := 0
  let mut cachedSources : Nat := 0
  let mut failedSources : Nat := 0
  let mut peakRssMb : Nat := 0
  let mut stdoutLines : Array String := #[]
  let mut stderrLines : Array String := #[]
  let mut uncached : List (String × OverlayAdapter × List SourceMutantSpec × String × SourceMutationCacheIdentity) := []
  for src in allSources do
    let srcFp := resolveUnderRoot root src
    if !(← srcFp.pathExists) then
      failedSources := failedSources + 1
      stderrLines := stderrLines.push s!"[SUITE-MUTATE-MISSING] target={e.name} source={src}"
      continue
    let srcBody ← IO.FS.readFile srcFp
    let muts := discoverUniqueSourceMutants src srcBody mutantsPerFile
    if muts.isEmpty then continue
    let baseCmd := commandBasename e.implCmd
    let hasDeclaredAdapter :=
      e.overlay.isSome ||
      e.overlayAdapters.any (fun (ext, _) => !ext.isEmpty && src.endsWith ext) ||
      e.commandAdapters.any (fun (k, _) => !k.isEmpty && (k == e.implCmd || k == baseCmd))
    let adapter : OverlayAdapter :=
      if hasDeclaredAdapter then
        resolveOverlayAdapterForCommand e.overlay e.overlayAdapters e.commandAdapters src e.implCmd
      else if src.endsWith ".ss" then
        gerbilOverlayAdapter e.implCmd
      else
        OverlayAdapter.defaultInOverlay
    let adapterTag :=
      if hasDeclaredAdapter then s!"|ad:{adapter.canonicalString}" else ""
    let cid : SourceMutationCacheIdentity :=
      { sourcePath := src
        sourceHash := hashString128 srcBody
        oracleHash := hashString128 s!"{o.targetDigest}|{specHash}|{e.kind.tag}|{e.mainMod}|{e.maxSteps}{adapterTag}"
        oracleCmd := e.implCmd
        oracleArgs := e.implArgs
        mutantsPerFile := mutantsPerFile }
    let key := hashString128 cid.canonicalString
    let mut hit := false
    if let some cd := cacheDir? then
      if ← (cd / System.FilePath.mk s!"{key}.ok").pathExists then
        hit := true
    if hit then
      cachedSources := cachedSources + 1
      totalKilled := totalKilled + muts.length
      totalMutants := totalMutants + muts.length
      let cachedVerdicts := muts.map fun m =>
        { name := m.name, sourcePath := m.sourcePath, uniqueAnchor := true, killed := true }
      verdicts := verdicts ++ [toSourceMutationVerdict s!"{e.name}:{src}" true cachedVerdicts]
      stdoutLines := stdoutLines.push s!"  [SUITE-MUTATE-CACHED] target={e.name} src={src} mutants={muts.length}/{muts.length}"
    else
      uncached := uncached ++ [(src, adapter, muts, key, cid)]
  if !uncached.isEmpty then
    let tmpDir ← makeSuiteMutTempDir s!"leanpoo-suite-mut-{taskIdx}-{e.name}"
    try
      let mut traceFiles : Array String := #[]
      let mut traceReady := true
      if e.kind == .quintItf then
        let seeds : List Nat := if e.batchTraces then [1, 2] else [1]
        for sd in seeds do
          if traceReady then
            let traceFile := tmpDir / s!"baseline-trace-{sd}.itf.json"
            let mut qArgs : Array String :=
              #["run", s!"--max-steps={e.maxSteps}", "--max-samples=1", s!"--seed={sd}",
                s!"--out-itf={traceFile}"]
            if !e.mainMod.isEmpty then
              qArgs := qArgs.push s!"--main={e.mainMod}"
            qArgs := qArgs.push specFp.toString
            let qOut ← runGuardedProcess policy "quint" qArgs
            if qOut.peakRssMb > peakRssMb then peakRssMb := qOut.peakRssMb
            let ok := qOut.exitCode == 0 && !qOut.timedOut && !qOut.oomKilled && (← traceFile.pathExists)
            if ok then
              traceFiles := traceFiles.push traceFile.toString
            else
              traceReady := false
              stderrLines := stderrLines.push s!"[SUITE-MUTATE-TRACE-FAIL] target={e.name} seed={sd} rc={qOut.exitCode}"
        if traceReady && e.batchTraces then
          let mainMod? := if e.mainMod.isEmpty then none else some e.mainMod
          let reachGoals := (e.adversarialGoals.filter fun g => g.mode == .reach).take 2
          let mut gIdx : Nat := 0
          for g in reachGoals do
            let (violated, itfExists, gFile, _, _, gRss, _) ←
              synthesizeAdversarialGoalTrace policy tmpDir specFp.toString mainMod? g gIdx
            if gRss > peakRssMb then peakRssMb := gRss
            if violated && itfExists then
              traceFiles := traceFiles.push gFile.toString
            gIdx := gIdx + 1
      if !traceReady then
        failedSources := failedSources + uncached.length
      else
        let mut srcIdx : Nat := 0
        for (src, adapter, muts, key, cid) in uncached do
          let srcTmp := tmpDir / s!"s-{srcIdx}"
          let baseOracleArgs :=
            if adapter.runInOverlay then e.implArgs.toArray else resolvedImplArgs
          let oracleArgs := baseOracleArgs ++ traceFiles
          let mut mVerdicts : Array SourceMutantVerdict := #[]
          let mut mIdx : Nat := 0
          for m in muts do
            let (mv, rss, mLogs) ← runOverlaySourceMutant policy root srcTmp mIdx m adapter e.implCmd oracleArgs
            if rss > peakRssMb then peakRssMb := rss
            stderrLines := stderrLines ++ mLogs
            mVerdicts := mVerdicts.push mv
            mIdx := mIdx + 1
          let vList := mVerdicts.toList
          let killed := (vList.filter SourceMutantVerdict.passed).length
          let passed := sourceMutationCampaignPassed true vList
          totalKilled := totalKilled + killed
          totalMutants := totalMutants + vList.length
          verdicts := verdicts ++ [toSourceMutationVerdict s!"{e.name}:{src}" true vList]
          if passed then
            if let some cd := cacheDir? then
              IO.FS.createDirAll cd
              let pid ← IO.Process.getPID
              let tmp := cd / System.FilePath.mk s!".tmp-{key}-{pid}-{taskIdx}"
              let dst := cd / System.FilePath.mk s!"{key}.ok"
              IO.FS.writeFile tmp s!"target={e.name}\nsource={src}\nkilled={killed}/{vList.length}\nidentity={cid.canonicalString}\n"
              IO.FS.rename tmp dst
            stdoutLines := stdoutLines.push s!"  [SUITE-MUTATE-KILLED] target={e.name} src={src} mutants={killed}/{vList.length}"
          else
            failedSources := failedSources + 1
            stdoutLines := stdoutLines.push s!"  [SUITE-MUTATE-SURVIVED] target={e.name} src={src} mutants={killed}/{vList.length}"
          srcIdx := srcIdx + 1
    finally
      try IO.FS.removeDirAll tmpDir catch _ => pure ()
  pure { verdicts, totalKilled, totalMutants, cachedSources, failedSources,
         peakRssMb, stdoutLines, stderrLines }

/-- Run real production-source mutation refutation across every `--refute-suite`
target's bound `.ss` files in parallel worker batches, executing each target's
live ITF differential oracle against a real generated Quint trace in an
isolated overlay directory. -/
def runSuiteSourceMutationSweep (policy : GuardPolicy) (root : System.FilePath)
    (outcomes : List RefuteSuiteOutcome) (mutantsPerFile : Nat)
    (cacheDir? : Option System.FilePath) (strict : Bool) (workers : Nat := 4) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let arr := outcomes.toArray
  let batchSize := max 1 workers
  let mut verdicts : List VerificationVerdict := []
  let mut totalKilled : Nat := 0
  let mut totalMutants : Nat := 0
  let mut cachedSources : Nat := 0
  let mut failedSources : Nat := 0
  let mut peakRssMb : Nat := 0
  let mut startIdx : Nat := 0
  while startIdx < arr.size do
    let endIdx := min arr.size (startIdx + batchSize)
    let mut tasks : Array (Task (Except IO.Error SuiteTargetMutationResult)) := #[]
    for i in [startIdx:endIdx] do
      if h : i < arr.size then
        let o := arr[i]
        let task ← IO.asTask (prio := .dedicated)
          (runOneSuiteTargetMutations policy root o mutantsPerFile i cacheDir?)
        tasks := tasks.push task
    for task in tasks do
      match task.get with
      | .ok r =>
          for ln in r.stderrLines do IO.eprintln ln
          for ln in r.stdoutLines do IO.println ln
          verdicts := verdicts ++ r.verdicts
          totalKilled := totalKilled + r.totalKilled
          totalMutants := totalMutants + r.totalMutants
          cachedSources := cachedSources + r.cachedSources
          failedSources := failedSources + r.failedSources
          if r.peakRssMb > peakRssMb then peakRssMb := r.peakRssMb
      | .error e =>
          failedSources := failedSources + 1
          IO.eprintln s!"[SUITE-MUTATE-TASK-ERROR] {e}"
    startIdx := endIdx
  let survivors := totalMutants - totalKilled
  let elapsed := (← IO.monoMsNow) - t0
  let campaignOk := verificationCampaignPassed verdicts && failedSources == 0
  IO.println s!"LEANPOO_SUITE_SOURCE_MUTATIONS_SUMMARY targets={outcomes.length} sources={verdicts.length} cached={cachedSources} killed={totalKilled}/{totalMutants} survived={survivors} campaign_ok={campaignOk} peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  pure (if !strict || campaignOk then 0 else 1)

end LeanPoo.Verification
