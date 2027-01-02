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

set_option genSizeOf false in
set_option genInjectivity false in
/-- One concrete mutation applied to a real production source file. -/
structure SourceMutantSpec where
  name : String
  sourcePath : String
  original : String
  mutant : String
  deriving BEq, Repr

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

/-- Split a line into `(codePrefix, trailingComment)` at the first unquoted `;`, `--`, or `//`. -/
def splitInlineComment (line : String) : String × String :=
  let rec go (inStr esc : Bool) (acc : List Char) : List Char → String × String
    | [] => (String.ofList acc.reverse, "")
    | c :: rest =>
        if inStr then
          go (esc || c != '"') (!esc && c == '\\') (c :: acc) rest
        else if c == '"' then go true false (c :: acc) rest
        else if c == ';' then (String.ofList acc.reverse, String.ofList (c :: rest))
        else match rest with
          | c2 :: _ =>
              if (c == '-' && c2 == '-') || (c == '/' && c2 == '/') then
                (String.ofList acc.reverse, String.ofList (c :: rest))
              else go false false (c :: acc) rest
          | [] => (String.ofList (c :: acc).reverse, "")
  go false false [] line.toList

/-- Replace `needle` with `repl` iff `needle` occurs strictly once outside `"..."` literals. -/
def replaceUniqueUnquoted? (code needle repl : String) : Option String :=
  match needle.toList with
  | [] => none
  | nc :: nrest =>
      let rrev := repl.toList.reverse
      let rec go (inStr esc : Bool) (hits : Nat) (acc : List Char) : (xs : List Char) → Option String
        | [] => if hits == 1 then some (String.ofList acc.reverse) else none
        | c :: rest =>
            if inStr then
              go (esc || c != '"') (!esc && c == '\\') hits (c :: acc) rest
            else if c == '"' then go true false hits (c :: acc) rest
            else if c == nc && rest.take nrest.length == nrest then
              if hits >= 1 then none
              else go false false (hits + 1) (rrev ++ acc) (rest.drop nrest.length)
            else go false false hits (c :: acc) rest
      termination_by xs => xs.length
      decreasing_by
        all_goals first | decreasing_tactic | (simp_wf; simp only [List.length_drop]; omega)
      go false false 0 [] code.toList

/-- Find the first unique unquoted operator mutation before any trailing inline comment. -/
def firstSourceLineMutation? (line : String) : Option (String × String) :=
  let (codePart, commentSuffix) := splitInlineComment line
  let trimmed := codePart.trimAscii.toString
  if isNonCodeLine trimmed || trimmed.length < 8 then none
  else defaultSourceMutantOperators.findSome? fun (tag, needle, repl) =>
    match replaceUniqueUnquoted? codePart needle repl with
    | some mutatedCode =>
        if mutatedCode != codePart then some (tag, mutatedCode ++ commentSuffix) else none
    | none => none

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

/-- Monotonic tiered mutant selection: preserves the EXACT `blockingCount`
baseline (`selectSpreadMutants cands (min blockingCount maxMutants)`) as the
leading `.blocking` prefix, followed by additional interior `.exploratory`
mutants from `selectSpreadMutants cands maxMutants`. Dialling up `maxMutants`
in an aggressive profile NEVER shifts which mutants are `.blocking`! -/
def selectTieredMutants (cands : List SourceMutantSpec) (maxMutants blockingCount : Nat) :
    List SourceMutantSpec :=
  let effBlock := min blockingCount maxMutants
  let blocking := selectSpreadMutants cands effBlock
  let full := selectSpreadMutants cands maxMutants
  let extra := full.filter fun m => !blocking.contains m
  blocking ++ extra

/-- Discover monotonic tiered production-source mutants (`blocking ++ extra`). -/
def discoverTieredSourceMutants (sourcePath source : String) (maxMutants blockingCount : Nat) :
    List SourceMutantSpec :=
  selectTieredMutants (discoverAllUniqueSourceMutants sourcePath source) maxMutants blockingCount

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

/-- Every mutant returned by `selectTieredMutants` belongs to `cands`. -/
theorem selectTieredMutants_subset (cands : List SourceMutantSpec)
    (maxMutants blockingCount : Nat) (m : SourceMutantSpec)
    (hMem : m ∈ selectTieredMutants cands maxMutants blockingCount) :
    m ∈ cands := by
  unfold selectTieredMutants at hMem
  rcases List.mem_append.mp hMem with hB | hE
  · exact selectSpreadMutants_subset cands _ m hB
  · exact selectSpreadMutants_subset cands maxMutants m (List.mem_filter.mp hE).1

/-- Monotonicity theorem: the leading blocking prefix of `selectTieredMutants`
is IDENTICAL to the standalone baseline `selectSpreadMutants cands (min blockingCount maxMutants)`. -/
theorem selectTieredMutants_blocking_prefix_eq (cands : List SourceMutantSpec)
    (maxMutants blockingCount : Nat) :
    let base := selectSpreadMutants cands (min blockingCount maxMutants)
    (selectTieredMutants cands maxMutants blockingCount).take base.length = base := by
  dsimp only [selectTieredMutants]
  exact List.take_left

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

set_option genSizeOf false in
set_option genInjectivity false in
/-- Outcome of executing one real-code production mutant against an existing oracle. -/
structure SourceMutantVerdict where
  name : String
  sourcePath : String
  uniqueAnchor : Bool
  killed : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving BEq, Repr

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

set_option genSizeOf false in
set_option genInjectivity false in
/-- Exact source- and oracle-bound cache identity for production-code mutation refutation. -/
structure SourceMutationCacheIdentity where
  sourcePath : String
  sourceHash : String
  oracleHash : String
  oracleCmd : String
  oracleArgs : List String
  mutantsPerFile : Nat
  deriving BEq, Repr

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
        else if rOut.timedOut || rOut.oomKilled then
          #[s!"[SRC-MUTANT-GUARD] mutant={m.name} file={m.sourcePath} timedOut={rOut.timedOut} oom={rOut.oomKilled} rss={rOut.peakRssMb}MB"]
        else
          #[s!"[SRC-MUTANT-SURVIVED] mutant={m.name} file={m.sourcePath} original={m.original.trimAscii.toString} => {m.mutant.trimAscii.toString}"]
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

/-- Structured summary returned by `runSuiteSourceMutationSweepWithProfile`. -/
structure SourceMutationSweepStats where
  exitCode : UInt32
  sourcesTotal : Nat
  cachedSources : Nat
  blockingKilled : Nat
  blockingTotal : Nat
  exploratoryKilled : Nat
  exploratoryTotal : Nat
  exploratoryFindings : List ExploratoryFinding
  peakRssMb : Nat
  deriving Repr

private structure UncachedSourcePlan where
  targetIdx : Nat
  targetName : String
  srcPath : String
  adapter : OverlayAdapter
  mutants : List SourceMutantSpec
  blockingCount : Nat
  noisePolicy : NoisePolicy
  cacheKey : String
  cid : SourceMutationCacheIdentity
  implCmd : String
  baseOracleArgs : Array String

private structure FlatMutantJob where
  planIdx : Nat
  mutantIdx : Nat
  targetName : String
  srcPath : String
  mutant : SourceMutantSpec
  adapter : OverlayAdapter
  implCmd : String
  oracleArgs : Array String

private def prepareTargetBaselineTraces (policy : GuardPolicy) (root tmpRoot : System.FilePath)
    (targetIdx : Nat) (o : RefuteSuiteOutcome) :
    IO (Bool × Array String × Nat × Array String) := do
  let e := o.entry
  if e.kind != .quintItf then
    return (true, #[], 0, #[])
  let specFp := resolveUnderRoot root e.specPath
  let tDir := tmpRoot / s!"traces-{targetIdx}-{e.name}"
  IO.FS.createDirAll tDir
  let mut traceFiles : Array String := #[]
  let mut traceReady := true
  let mut peakRssMb : Nat := 0
  let mut stderrLines : Array String := #[]
  let seeds : List Nat := if e.batchTraces then [1, 2] else [1]
  for sd in seeds do
    if traceReady then
      let traceFile := tDir / s!"baseline-trace-{sd}.itf.json"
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
    let reachGoals := (e.adversarialGoals.filter fun g => g.mode == .reach && g.tier == .blocking).take 2
    let mut gIdx : Nat := 0
    for g in reachGoals do
      let (violated, itfExists, gFile, _, _, gRss, _) ←
        synthesizeAdversarialGoalTrace policy tDir specFp.toString mainMod? g gIdx
      if gRss > peakRssMb then peakRssMb := gRss
      if violated && itfExists then
        traceFiles := traceFiles.push gFile.toString
      gIdx := gIdx + 1
  pure (traceReady, traceFiles, peakRssMb, stderrLines)

/-- Run real production-source mutation refutation across every `--refute-suite`
target's bound source files using a flattened global dynamic work-stealing queue
(`runParallelQueue`), honoring `profile` blocking/exploratory mutant tiers and
`NoisePolicy` triage. Eliminates multi-file target straggler stalls! -/
def runSuiteSourceMutationSweepWithProfile (policy : GuardPolicy) (root : System.FilePath)
    (outcomes : List RefuteSuiteOutcome) (mutantsPerFile : Nat)
    (cacheDir? : Option System.FilePath) (strict : Bool) (workers : Nat := 4)
    (profile : RefutationProfile := RefutationProfile.balanced) :
    IO SourceMutationSweepStats := do
  let t0 ← IO.monoMsNow
  let arr := outcomes.toArray
  let mut verdicts : List VerificationVerdict := []
  let mut blockingKilled : Nat := 0
  let mut blockingTotal : Nat := 0
  let mut exploratoryKilled : Nat := 0
  let mut exploratoryTotal : Nat := 0
  let mut cachedSources : Nat := 0
  let mut failedSources : Nat := 0
  let mut peakRssMb : Nat := 0
  let mut findings : List ExploratoryFinding := []
  let mut uncachedPlans : Array UncachedSourcePlan := #[]
  let mut needTraceTargets : Array (Nat × RefuteSuiteOutcome) := #[]
  -- Phase A: Instant cache scan & mutant discovery across all targets/sources.
  for tIdx in [0:arr.size] do
    if h : tIdx < arr.size then
      let o := arr[tIdx]
      let e := o.entry
      if e.sourceFiles.isEmpty then continue
      let tProf := o.effectiveProfile
      let tMutants := if mutantsPerFile > 0 then mutantsPerFile else if tProf.mutantsPerFile > 0 then tProf.mutantsPerFile else if e.kind == .nativeTest then 2 else 0
      if tMutants == 0 then continue
      let tBlocking := min tProf.blockingMutantsPerFile tMutants
      let specFp := resolveUnderRoot root e.specPath
      let specHash ←
        if ← specFp.pathExists then pure (hashString128 (← IO.FS.readFile specFp))
        else pure "missing"
      let resolvedImplArgs ← resolveOracleArgs root e.implArgs
      let mut targetHasUncached := false
      for src in e.sourceFiles do
        let srcFp := resolveUnderRoot root src
        if !(← srcFp.pathExists) then
          failedSources := failedSources + 1
          IO.eprintln s!"[SUITE-MUTATE-MISSING] target={e.name} source={src}"
          continue
        let srcBody ← IO.FS.readFile srcFp
        let muts := discoverTieredSourceMutants src srcBody tMutants tBlocking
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
        let adapterTag := if hasDeclaredAdapter then s!"|ad:{adapter.canonicalString}" else ""
        let cid : SourceMutationCacheIdentity :=
          { sourcePath := src
            sourceHash := hashString128 srcBody
            oracleHash := hashString128 s!"{o.targetDigest}|{specHash}|{e.kind.tag}|{e.mainMod}|{e.maxSteps}{adapterTag}"
            oracleCmd := e.implCmd
            oracleArgs := e.implArgs
            mutantsPerFile := tMutants }
        let key := hashString128 cid.canonicalString
        let mut hit := false
        if let some cd := cacheDir? then
          if ← (cd / System.FilePath.mk s!"{key}.ok").pathExists then
            hit := true
        if hit then
          cachedSources := cachedSources + 1
          let bCount := min tBlocking muts.length
          let eCount := muts.length - bCount
          blockingKilled := blockingKilled + bCount
          blockingTotal := blockingTotal + bCount
          exploratoryKilled := exploratoryKilled + eCount
          exploratoryTotal := exploratoryTotal + eCount
          let cachedVerdicts := muts.map fun m =>
            { name := m.name, sourcePath := m.sourcePath, uniqueAnchor := true, killed := true }
          verdicts := verdicts ++ [toSourceMutationVerdict s!"{e.name}:{src}" true cachedVerdicts]
          IO.println s!"  [SUITE-MUTATE-CACHED] target={e.name} profile={tProf.name} src={src} mutants={muts.length}/{muts.length}"
        else
          targetHasUncached := true
          let baseOracleArgs := if adapter.runInOverlay then e.implArgs.toArray else resolvedImplArgs
          uncachedPlans := uncachedPlans.push
            { targetIdx := tIdx, targetName := e.name, srcPath := src, adapter := adapter,
              mutants := muts, blockingCount := tBlocking, noisePolicy := tProf.noisePolicy,
              cacheKey := key, cid := cid, implCmd := e.implCmd,
              baseOracleArgs := baseOracleArgs }
      if targetHasUncached then
        needTraceTargets := needTraceTargets.push (tIdx, o)
  -- Phase B & C: Parallel baseline trace prep + flattened global mutant queue!
  if !uncachedPlans.isEmpty then
    let tmpRoot ← makeSuiteMutTempDir "leanpoo-suite-mut-pool"
    try
      let tracePrepResults ← runParallelQueue workers needTraceTargets fun _ (tIdx, o) =>
        prepareTargetBaselineTraces policy root tmpRoot tIdx o
      let mut traceMap : Array (Bool × Array String) := Array.replicate arr.size (true, #[])
      for i in [0:needTraceTargets.size] do
        if h : i < needTraceTargets.size then
          let (tIdx, o) := needTraceTargets[i]
          match tracePrepResults[i]? with
          | some (.ok (ready, files, rss, logs)) =>
              if rss > peakRssMb then peakRssMb := rss
              for ln in logs do IO.eprintln ln
              traceMap := traceMap.set! tIdx (ready, files)
          | some (.error err) =>
              IO.eprintln s!"[SUITE-MUTATE-TRACE-TASK-ERROR] target={o.entry.name} err={err}"
              traceMap := traceMap.set! tIdx (false, #[])
          | none => pure ()
      let mut flatJobs : Array FlatMutantJob := #[]
      for pIdx in [0:uncachedPlans.size] do
        if h : pIdx < uncachedPlans.size then
          let plan := uncachedPlans[pIdx]
          let (ready, tFiles) := traceMap.getD plan.targetIdx (false, #[])
          if ready then
            let mut mIdx : Nat := 0
            for m in plan.mutants do
              flatJobs := flatJobs.push
                { planIdx := pIdx, mutantIdx := mIdx, targetName := plan.targetName,
                  srcPath := plan.srcPath, mutant := m, adapter := plan.adapter,
                  implCmd := plan.implCmd, oracleArgs := plan.baseOracleArgs ++ tFiles }
              mIdx := mIdx + 1
      let jobResults ← runParallelQueue workers flatJobs fun jIdx job => do
        let jobTmp := tmpRoot / s!"j-{jIdx}"
        runOverlaySourceMutant policy root jobTmp job.mutantIdx job.mutant job.adapter job.implCmd job.oracleArgs
      let mut perPlanVerdicts : Array (Array (Nat × SourceMutantVerdict)) :=
        Array.replicate uncachedPlans.size #[]
      for jIdx in [0:flatJobs.size] do
        if h : jIdx < flatJobs.size then
          let job := flatJobs[jIdx]
          match jobResults[jIdx]? with
          | some (.ok (mv, rss, mLogs)) =>
              if rss > peakRssMb then peakRssMb := rss
              for ln in mLogs do IO.eprintln ln
              let cur := perPlanVerdicts.getD job.planIdx #[]
              perPlanVerdicts := perPlanVerdicts.set! job.planIdx (cur.push (job.mutantIdx, mv))
          | some (.error err) =>
              IO.eprintln s!"[SUITE-MUTATE-TASK-ERROR] target={job.targetName} src={job.srcPath} err={err}"
              let mv : SourceMutantVerdict :=
                { name := job.mutant.name, sourcePath := job.srcPath, uniqueAnchor := false, killed := false }
              let cur := perPlanVerdicts.getD job.planIdx #[]
              perPlanVerdicts := perPlanVerdicts.set! job.planIdx (cur.push (job.mutantIdx, mv))
          | none => pure ()
      -- Phase D: Deterministic per-source aggregation & blocking/exploratory triage.
      for pIdx in [0:uncachedPlans.size] do
        if h : pIdx < uncachedPlans.size then
          let plan := uncachedPlans[pIdx]
          let (ready, _) := traceMap.getD plan.targetIdx (false, #[])
          if !ready then
            failedSources := failedSources + 1
            continue
          let pairs := (perPlanVerdicts.getD pIdx #[]).toList
          let mut bKill : Nat := 0
          let mut bTot : Nat := 0
          let mut eKill : Nat := 0
          let mut eTot : Nat := 0
          let mut blockingFailed := false
          let mut hadExploratorySurvivor := false
          let mut blockingVerdicts : List SourceMutantVerdict := []
          for (mIdx, mv) in pairs do
            let tier := if mIdx < plan.blockingCount then VerificationTier.blocking else VerificationTier.exploratory
            let killed := mv.passed
            let triage : FindingTriage := { tier := tier, passed := killed }
            if tier == .blocking then
              bTot := bTot + 1
              if killed then bKill := bKill + 1
              blockingVerdicts := blockingVerdicts ++ [mv]
            else
              eTot := eTot + 1
              if killed then eKill := eKill + 1
            if triage.blocksGate plan.noisePolicy then
              blockingFailed := true
              if tier == .exploratory then
                blockingVerdicts := blockingVerdicts ++ [mv]
            else if !killed then
              hadExploratorySurvivor := true
              let probeId := s!"{plan.targetName}:{plan.srcPath}:{mv.name}"
              let detail := s!"tier=exploratory mutant={mv.name} source={plan.srcPath}"
              IO.eprintln s!"[EXPLORATORY-FINDING] target={plan.targetName} kind=source-mutant probe={probeId} {detail}"
              findings := findings ++
                [{ target := plan.targetName, kind := "source-mutant", probeId := probeId, detail := detail }]
          blockingKilled := blockingKilled + bKill
          blockingTotal := blockingTotal + bTot
          exploratoryKilled := exploratoryKilled + eKill
          exploratoryTotal := exploratoryTotal + eTot
          let srcPassed := !blockingFailed && sourceMutationCampaignPassed true blockingVerdicts
          verdicts := verdicts ++ [toSourceMutationVerdict s!"{plan.targetName}:{plan.srcPath}" true blockingVerdicts]
          let totKill := bKill + eKill
          let totAll := bTot + eTot
          if srcPassed && !hadExploratorySurvivor then
            if let some cd := cacheDir? then
              IO.FS.createDirAll cd
              let pid ← IO.Process.getPID
              let tmp := cd / System.FilePath.mk s!".tmp-{plan.cacheKey}-{pid}-{pIdx}"
              let dst := cd / System.FilePath.mk s!"{plan.cacheKey}.ok"
              IO.FS.writeFile tmp s!"target={plan.targetName}\nsource={plan.srcPath}\nkilled={totKill}/{totAll}\nidentity={plan.cid.canonicalString}\n"
              IO.FS.rename tmp dst
            IO.println s!"  [SUITE-MUTATE-KILLED] target={plan.targetName} src={plan.srcPath} mutants={totKill}/{totAll}"
          else if srcPassed then
            IO.println s!"  [SUITE-MUTATE-EXPLORATORY] target={plan.targetName} src={plan.srcPath} blocking={bKill}/{bTot} exploratory={eKill}/{eTot}"
          else
            failedSources := failedSources + 1
            IO.println s!"  [SUITE-MUTATE-SURVIVED] target={plan.targetName} src={plan.srcPath} blocking={bKill}/{bTot} exploratory={eKill}/{eTot}"
    finally
      try IO.FS.removeDirAll tmpRoot catch _ => pure ()
  let totalKilled := blockingKilled + exploratoryKilled
  let totalMutants := blockingTotal + exploratoryTotal
  let survivors := totalMutants - totalKilled
  let blockingSurvivors := blockingTotal - blockingKilled
  let elapsed := (← IO.monoMsNow) - t0
  let campaignOk := verificationCampaignPassed verdicts && failedSources == 0
  IO.println s!"LEANPOO_SUITE_SOURCE_MUTATIONS_SUMMARY profile={profile.name} targets={outcomes.length} sources={verdicts.length} cached={cachedSources} killed={totalKilled}/{totalMutants} blocking={blockingKilled}/{blockingTotal} exploratory={exploratoryKilled}/{exploratoryTotal} survived={survivors} blocking_survived={blockingSurvivors} campaign_ok={campaignOk} peak_rss_mb={peakRssMb} elapsed_ms={elapsed}"
  let rc : UInt32 := if !strict || campaignOk then 0 else 1
  pure { exitCode := rc, sourcesTotal := verdicts.length, cachedSources := cachedSources,
         blockingKilled := blockingKilled, blockingTotal := blockingTotal,
         exploratoryKilled := exploratoryKilled, exploratoryTotal := exploratoryTotal,
         exploratoryFindings := findings, peakRssMb := peakRssMb }

/-- Backwards-compatible wrapper over `runSuiteSourceMutationSweepWithProfile`. -/
def runSuiteSourceMutationSweep (policy : GuardPolicy) (root : System.FilePath)
    (outcomes : List RefuteSuiteOutcome) (mutantsPerFile : Nat)
    (cacheDir? : Option System.FilePath) (strict : Bool) (workers : Nat := 4) : IO UInt32 := do
  let stats ← runSuiteSourceMutationSweepWithProfile policy root outcomes mutantsPerFile cacheDir? strict workers
  pure stats.exitCode

end LeanPoo.Verification
