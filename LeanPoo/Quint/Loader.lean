import LeanPoo.Quint.Spec
import LeanPoo.Quint.Cache

/-!
  Direct path- and directory-based `.qnt` loader & static module analyzer for
  `LeanPoo.Quint`.

  Enables existing `.qnt` specifications on disk to be verified, cached, and
  composed directly through `LeanPoo.Quint.Runner` WITHOUT rewriting them into
  Lean `QntSpec` ASTs:
  1. Pure comment- and string-aware Quint module scanner (`scanQuintSource`)
     extracting top-level `module`, `const`, `import`, `var`, `action init/step`,
     `val`/`def` safety invariants, and `run ...Test` traces.
  2. Transitive intra-file `import <mod>.*` inheritance resolution so multi-module
     files (`*_base` + `*_positive` + `neg_*` mutants) automatically resolve
     inherited `init`, `step`, and master invariants.
  3. Direct job derivation (`QntFileAnalysis.toCheckJobs`) feeding existing `.qnt`
     files straight into `LeanPoo.Quint.Runner`'s parallel 0-JVM Rust evaluator,
     content-addressed receipt cache, and host-bounded Apalache server pool.
  4. Zero-rewrite POO extension bridge (`QntSpec.inheritFromFile`) so Lean POO
     prototypes can inherit existing `.qnt` modules by file path.
-/

namespace LeanPoo.Quint

/-! ## 1. Pure Zero-Allocation UTF-8 ByteArray Comment Stripper & Module Scanner -/

private def isIdentStartB (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95

private def isIdentCharB (b : UInt8) : Bool :=
  isIdentStartB b || (b >= 48 && b <= 57)

private def isWsB (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

/-- Strip `// ...` and `/* ... */` comments on UTF-8 bytes while preserving
string literals and newline positions (zero `List Char` allocation). -/
private def stripQuintCommentsBytes (bs : ByteArray) : ByteArray :=
  let n := bs.size
  Id.run do
    let mut out : ByteArray := ByteArray.emptyWithCapacity n
    let mut i : Nat := 0
    let mut inStr := false
    let mut escaped := false
    while i < n do
      let b := bs.get! i
      if inStr then
        out := out.push b
        if escaped then
          escaped := false
        else if b == 92 then -- '\\'
          escaped := true
        else if b == 34 then -- '"'
          inStr := false
        i := i + 1
      else if b == 34 then -- '"'
        inStr := true
        out := out.push b
        i := i + 1
      else if b == 47 && i + 1 < n && bs.get! (i + 1) == 47 then -- "//"
        i := i + 2
        while i < n && bs.get! i != 10 do
          i := i + 1
      else if b == 47 && i + 1 < n && bs.get! (i + 1) == 42 then -- "/*"
        i := i + 2
        let mut closed := false
        while i < n && !closed do
          if bs.get! i == 42 && i + 1 < n && bs.get! (i + 1) == 47 then
            i := i + 2
            closed := true
          else
            out := out.push (if bs.get! i == 10 then 10 else 32)
            i := i + 1
      else
        out := out.push b
        i := i + 1
    out

/-- Strip `// ...` and `/* ... */` comments while preserving string literals
and newline positions. -/
def stripQuintComments (src : String) : String :=
  String.fromUTF8! (stripQuintCommentsBytes src.toUTF8)

private def skipWsB (bs : ByteArray) (start : Nat) : Nat :=
  Id.run do
    let mut i := start
    while i < bs.size && isWsB (bs.get! i) do
      i := i + 1
    i

private def readIdentB (bs : ByteArray) (start : Nat) : String × Nat :=
  Id.run do
    if start >= bs.size || !isIdentStartB (bs.get! start) then
      return ("", start)
    let mut i := start
    while i < bs.size && isIdentCharB (bs.get! i) do
      i := i + 1
    (String.fromUTF8! (bs.extract start i), i)

private def skipStringLitB (bs : ByteArray) (start : Nat) : Nat :=
  Id.run do
    let mut i := start + 1
    let mut escaped := false
    while i < bs.size do
      let b := bs.get! i
      if escaped then
        escaped := false
      else if b == 92 then
        escaped := true
      else if b == 34 then
        return i + 1
      i := i + 1
    i

/-- Extract all top-level `module <name> { <body> }` byte ranges from
comment-stripped Quint bytes. -/
private def extractQuintModuleSlices (clean : ByteArray) : List (String × Nat × Nat) :=
  let n := clean.size
  Id.run do
    let mut mods : Array (String × Nat × Nat) := #[]
    let mut i : Nat := 0
    while i < n do
      let b := clean.get! i
      if b == 34 then
        i := skipStringLitB clean i
      else if isIdentStartB b then
        let (tok, nextI) := readIdentB clean i
        if tok == "module" then
          let j := skipWsB clean nextI
          let (modName, afterName) := readIdentB clean j
          let k := skipWsB clean afterName
          if !modName.isEmpty && k < n && clean.get! k == 123 then -- '{'
            let bodyStart := k + 1
            let mut depth : Nat := 1
            let mut p := bodyStart
            while p < n && depth > 0 do
              let ch := clean.get! p
              if ch == 34 then
                p := skipStringLitB clean p
              else if ch == 123 then -- '{'
                depth := depth + 1
                p := p + 1
              else if ch == 125 then -- '}'
                depth := depth - 1
                p := p + 1
              else
                p := p + 1
            let bodyEnd := if p > bodyStart then p - 1 else bodyStart
            mods := mods.push (modName, bodyStart, bodyEnd)
            i := p
          else
            i := nextI
        else
          i := nextI
      else
        i := i + 1
    mods.toList

/-- Extract all top-level `module <name> { <body> }` blocks from comment-stripped
Quint source with exact brace-depth and string-literal tracking. -/
def extractQuintModules (src : String) : List (String × String) :=
  let clean := stripQuintCommentsBytes src.toUTF8
  (extractQuintModuleSlices clean).map fun (nm, lo, hi) =>
    (nm, String.fromUTF8! (clean.extract lo hi))

/-! ## 2. Module Declaration Metadata & Invariant / Role Classification -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Static metadata extracted from one Quint `module` block. -/
structure QntModuleInfo where
  name : String
  hasConst : Bool := false
  hasInit : Bool := false
  hasStep : Bool := false
  positiveStepAction? : Option String := none
  inlineMutantSteps : List String := []
  localImports : List String := []
  externalImports : List (String × String) := []
  hasExternalImport : Bool := false
  vars : List String := []
  testRuns : List String := []
  allRuns : List String := []
  invariants : List String := []
  isNegativeMutant : Bool := false
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Complete static analysis of one `.qnt` file on disk. -/
structure QntFileAnalysis where
  relPath : String
  modules : List QntModuleInfo
  deriving BEq, Repr

/-- True iff `name` follows standard red-team negative-mutant module naming
(`neg_*`, `neg<digit>*_*`, `mutant_*`, `bad_*`, `bug_*`). -/
def isNegativeModuleName (name : String) : Bool :=
  name.startsWith "neg_" ||
  name.startsWith "mutant_" ||
  name.startsWith "bad_" ||
  name.startsWith "bug_" ||
  (name.startsWith "neg" &&
    match name.toList.drop 3 with
    | d :: rest => d.isDigit && rest.contains '_'
    | [] => false)

/-- True iff a module-level `val` or `def` identifier is a safety invariant
candidate (excluding `invalid` and ALL_CAPS configuration constants). -/
def isInvariantIdent (name : String) : Bool :=
  if name.isEmpty || name == "invalid" then false
  else if name == "inv" || name == "safety" || name == "Safety" || name == "allSafe" ||
          name == "allInvs" || name == "AllInvs" || name == "all_invs" || name == "inv_all" then true
  else if name.startsWith "inv" || name.startsWith "Inv" then true
  else if name.endsWith "Inv" || name.endsWith "Invs" || name.endsWith "Invariant" || name.endsWith "Invariants" then true
  else false

/-- True iff `name` is an accepted positive step-action alias when `action step`
is absent (`stepSafe` or `step_safe`). -/
def isPositiveStepAlias (name : String) : Bool :=
  name == "stepSafe" || name == "step_safe"

/-- True iff `name` is a zero-argument inline red-team mutant step action inside a
single-module spec (invoked via `quint run --step=<name>`). Explicitly excludes
internal delta-suite overrides suffixed with `__mut`. -/
def isInlineMutantStepName (name : String) : Bool :=
  if name.isEmpty || name.endsWith "__mut" then false
  else if name.startsWith "stepMut" || name.startsWith "stepNeg" ||
          name.startsWith "stepWithNeg" || name.startsWith "stepWithMutant" ||
          name.startsWith "step_mut" || name.startsWith "step_neg" then true
  else if name.endsWith "Step" && (name.startsWith "neg" || name.startsWith "mutant") then true
  else false

/-- Canonical master-invariant preference order when a module declares multiple
invariants. -/
private def masterInvariantPriority : List String :=
  [ "invAll", "InvAll", "invAllSafety", "invMaster", "inv_all", "invAllSafe", "invSafeAll",
    "allInvs", "AllInvs", "all_invs", "allSafetyInvariants", "allInvariants", "AllInvariants",
    "noDeadlockOrRaceInv", "InvSafe", "Safety", "safetyInv", "safetyInvariant", "allSafe", "inv" ]

/-- Select the canonical master invariant from a list of candidate names. -/
def pickMasterInvariant (invs : List String) : Option String :=
  match masterInvariantPriority.find? (fun p => invs.contains p) with
  | some m => some m
  | none => invs.reverse.head?

private def pushUnique (xs : Array String) (x : String) : Array String :=
  if x.isEmpty || xs.contains x then xs else xs.push x

/-- Scan the top-level declarations (brace depth 0) of one Quint module slice
directly on UTF-8 bytes (zero intermediate string or `List Char` allocation). -/
private def analyzeModuleBytes (modName : String) (bs : ByteArray) (lo hi : Nat) : QntModuleInfo :=
  let n := min hi bs.size
  Id.run do
    let mut hasConst := false
    let mut hasInit := false
    let mut hasStep := false
    let mut positiveStepAction? : Option String := none
    let mut inlineMutantSteps : Array String := #[]
    let mut localImports : Array String := #[]
    let mut externalImports : Array (String × String) := #[]
    let mut hasExternalImport := false
    let mut vars : Array String := #[]
    let mut testRuns : Array String := #[]
    let mut allRuns : Array String := #[]
    let mut invariants : Array String := #[]
    let mut depth : Nat := 0
    let mut parenDepth : Nat := 0
    let mut i : Nat := lo
    let mut prevTok : String := ""
    while i < n do
      let b := bs.get! i
      if b == 34 then -- '"'
        i := skipStringLitB bs i
        prevTok := ""
      else if b == 123 then -- '{'
        depth := depth + 1
        i := i + 1
        prevTok := ""
      else if b == 125 then -- '}'
        if depth > 0 then depth := depth - 1
        i := i + 1
        prevTok := ""
      else if b == 40 then -- '('
        parenDepth := parenDepth + 1
        i := i + 1
        prevTok := ""
      else if b == 41 then -- ')'
        if parenDepth > 0 then parenDepth := parenDepth - 1
        i := i + 1
        prevTok := ""
      else if depth == 0 && parenDepth == 0 && isIdentStartB b then
        let (tok, nextI) := readIdentB bs i
        if tok == "const" then
          let j := skipWsB bs nextI
          let (nm, _) := readIdentB bs j
          if !nm.isEmpty then hasConst := true
          prevTok := tok
          i := nextI
        else if tok == "var" then
          let j := skipWsB bs nextI
          let (nm, afterNm) := readIdentB bs j
          vars := pushUnique vars nm
          prevTok := tok
          i := afterNm
        else if tok == "action" then
          let j := skipWsB bs nextI
          let (nm, afterNm) := readIdentB bs j
          let k := skipWsB bs afterNm
          let isParameterized := k < n && bs.get! k == 40 -- '('
          if nm == "init" && !isParameterized then hasInit := true
          else if nm == "step" && !isParameterized then
            hasStep := true
            positiveStepAction? := some "step"
          else if !isParameterized && isPositiveStepAlias nm then
            if positiveStepAction?.isNone then
              positiveStepAction? := some nm
          else if !isParameterized && isInlineMutantStepName nm then
            inlineMutantSteps := pushUnique inlineMutantSteps nm
          prevTok := tok
          i := afterNm
        else if tok == "run" then
          let j := skipWsB bs nextI
          let (nm, afterNm) := readIdentB bs j
          if !nm.isEmpty then
            allRuns := pushUnique allRuns nm
            if nm.endsWith "Test" then
              testRuns := pushUnique testRuns nm
          prevTok := tok
          i := afterNm
        else if (tok == "val" || tok == "def") && prevTok != "pure" then
          let j := skipWsB bs nextI
          let (nm, afterNm) := readIdentB bs j
          -- Zero-arg `val`/`def` only: skip parameterized `def foo(x: ...)`
          let k := skipWsB bs afterNm
          let isParameterized := k < n && bs.get! k == 40 -- '('
          if !isParameterized && isInvariantIdent nm then
            invariants := pushUnique invariants nm
          prevTok := tok
          i := afterNm
        else if tok == "import" then
          let j := skipWsB bs nextI
          let (impMod, afterImp) := readIdentB bs j
          -- Scan to end of import line/statement to detect `from "..."`.
          let mut p := afterImp
          let mut pDepth : Nat := 0
          let mut sawFrom := false
          let mut fromPath : String := ""
          while p < n do
            let ch := bs.get! p
            if ch == 34 then
              let nextP := skipStringLitB bs p
              if sawFrom && fromPath.isEmpty && nextP >= p + 2 then
                fromPath := String.fromUTF8! (bs.extract (p + 1) (nextP - 1))
              p := nextP
            else if ch == 40 then
              pDepth := pDepth + 1
              p := p + 1
            else if ch == 41 then
              if pDepth > 0 then pDepth := pDepth - 1
              p := p + 1
            else if ch == 10 && pDepth == 0 then
              break
            else if pDepth == 0 && isIdentStartB ch then
              let (w, wp) := readIdentB bs p
              if w == "from" then
                sawFrom := true
              p := wp
            else
              p := p + 1
          if sawFrom then
            hasExternalImport := true
            if !impMod.isEmpty && !fromPath.isEmpty then
              let pair := (impMod, fromPath)
              if !externalImports.contains pair then
                externalImports := externalImports.push pair
          else if !impMod.isEmpty then
            localImports := pushUnique localImports impMod
          prevTok := ""
          i := p
        else
          prevTok := tok
          i := nextI
      else
        if !isWsB b then prevTok := ""
        i := i + 1
    { name := modName
      hasConst := hasConst
      hasInit := hasInit
      hasStep := hasStep
      positiveStepAction? := positiveStepAction?
      inlineMutantSteps := inlineMutantSteps.toList
      localImports := localImports.toList
      externalImports := externalImports.toList
      hasExternalImport := hasExternalImport
      vars := vars.toList
      testRuns := testRuns.toList
      allRuns := allRuns.toList
      invariants := invariants.toList
      isNegativeMutant := isNegativeModuleName modName }

/-- Scan the top-level declarations (brace depth 0) of one Quint module body. -/
def analyzeModuleBody (modName body : String) : QntModuleInfo :=
  let bs := body.toUTF8
  analyzeModuleBytes modName bs 0 bs.size

/-- Scan raw Quint source text into a structured `QntFileAnalysis` (zero IO,
single-pass UTF-8 `ByteArray` scan). -/
def scanQuintSource (relPath src : String) : QntFileAnalysis :=
  let clean := stripQuintCommentsBytes src.toUTF8
  let mods := (extractQuintModuleSlices clean).map fun (nm, lo, hi) =>
    analyzeModuleBytes nm clean lo hi
  { relPath := relPath, modules := mods }

/-! ## 3. Intra-File Inheritance Resolution & Atomic Job Derivation -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Verification profile for direct path-loaded `.qnt` files. -/
structure DiscoveryProfile where
  includeTest : Bool := true
  includeSim : Bool := true
  includeTlc : Bool := false
  includeApalache : Bool := false
  includeMutants : Bool := true
  maxSteps : Nat := 10
  simSteps : Nat := 25
  simSamples : Nat := 2000
  mutantSimSteps : Nat := 20
  mutantSimSamples : Nat := 500
  mutantBackend : QuintBackend := .sim 500
  invariantOverride? : Option String := none
  deriving Repr

private def resolveTransitiveClosure (mods : List QntModuleInfo) (start : QntModuleInfo) :
    List QntModuleInfo :=
  let rec go (fuel : Nat) (visited : List String) (queue : List QntModuleInfo)
      (acc : List QntModuleInfo) : List QntModuleInfo :=
    match fuel, queue with
    | 0, _ => acc
    | _, [] => acc
    | fuel' + 1, m :: rest =>
        if visited.contains m.name then
          go fuel' visited rest acc
        else
          let imported := m.localImports.filterMap (fun nm => mods.find? (fun x => x.name == nm))
          go fuel' (m.name :: visited) (rest ++ imported) (acc ++ [m])
  go (mods.length + 2) [] [start] []

/-- Derive atomic `QuintCheckJob`s directly from a `QntFileAnalysis` without
requiring a Lean `QntSpec` AST. Handles:
- multi-module positive + negative-mutant files (with intra-file inheritance),
- standalone `.extension` adversarial test suites (`run *Test`),
- pure library files (`[TYPECHECK]`),
- parameterized `const` template modules (skipped for sim/test unless standalone). -/
def QntFileAnalysis.toCheckJobs (a : QntFileAnalysis) (prof : DiscoveryProfile := {}) :
    List QuintCheckJob :=
  let allLocalTargets : List String := a.modules.foldl (fun acc m => acc ++ m.localImports) []
  let runnable := a.modules.filter (fun m => !m.hasConst)
  let jobs := runnable.foldl (fun acc m =>
    let closure := resolveTransitiveClosure a.modules m
    let effInit := closure.any QntModuleInfo.hasInit
    let effStep := closure.any QntModuleInfo.hasStep
    let effPosStep? : Option String :=
      if effStep then some "step"
      else closure.findSome? QntModuleInfo.positiveStepAction?
    let effInlineMutants : List String :=
      closure.foldl (fun ms c =>
        c.inlineMutantSteps.foldl (fun acc2 s => if acc2.contains s then acc2 else acc2 ++ [s]) ms) []
    let effInvs := closure.foldl (fun ivs c => ivs ++ c.invariants) []
    let effInv? := prof.invariantOverride?.orElse (fun _ => pickMasterInvariant effInvs)
    let isImportedHelper :=
      allLocalTargets.contains m.name && !m.hasStep && m.positiveStepAction?.isNone &&
      m.testRuns.isEmpty && m.inlineMutantSteps.isEmpty
    if isImportedHelper then
      acc
    else if m.isNegativeMutant then
      if prof.includeMutants && effInit && effStep then
        match effInv? with
        | some inv =>
            let mBackend :=
              match prof.mutantBackend with
              | .sim _ => .sim prof.mutantSimSamples
              | other => other
            let mSteps :=
              match mBackend with
              | .sim _ => some prof.mutantSimSteps
              | .apalache => some prof.maxSteps
              | _ => none
            let tag :=
              match mBackend with
              | .sim _ => "NEG-SIM"
              | .apalache => "NEG-BMC"
              | _ => "NEG-TLC"
            acc ++ [{
              label := s!"[{tag}] {a.relPath}::{m.name}"
              specPath := a.relPath
              backend := mBackend
              mainModule? := some m.name
              invariant := inv
              maxSteps? := mSteps
              expect := .fail
            }]
        | none => acc
      else acc
    else
      let posStepArg? : Option String :=
        match effPosStep? with
        | some s => if s == "step" then none else some s
        | none => none
      let hasPosStep := effPosStep?.isSome
      let testJobs :=
        if prof.includeTest && !m.testRuns.isEmpty then
          [{ label := s!"[POS-TEST] {m.name}"
             specPath := a.relPath
             backend := .test
             mainModule? := some m.name
             invariant := effInv?.getD ""
             maxSteps? := none
             expect := .pass }]
        else []
      let simJobs :=
        if prof.includeSim && effInit && hasPosStep then
          match effInv? with
          | some inv =>
              [{ label := s!"[POS-SIM] {m.name} ({prof.simSamples}x{prof.simSteps})"
                 specPath := a.relPath
                 backend := .sim prof.simSamples
                 mainModule? := some m.name
                 stepAction? := posStepArg?
                 invariant := inv
                 maxSteps? := some prof.simSteps
                 expect := .pass }]
          | none => []
        else []
      let tlcJobs :=
        if prof.includeTlc && effInit && hasPosStep then
          match effInv? with
          | some inv =>
              [{ label := s!"[POS-TLC] {m.name}"
                 specPath := a.relPath
                 backend := .tlc
                 mainModule? := some m.name
                 stepAction? := posStepArg?
                 invariant := inv
                 maxSteps? := none
                 expect := .pass }]
          | none => []
        else []
      let bmcJobs :=
        if prof.includeApalache && effInit && hasPosStep then
          match effInv? with
          | some inv =>
              [{ label := s!"[POS-BMC] {m.name} (max-steps={prof.maxSteps})"
                 specPath := a.relPath
                 backend := .apalache
                 mainModule? := some m.name
                 stepAction? := posStepArg?
                 invariant := inv
                 maxSteps? := some prof.maxSteps
                 expect := .pass }]
          | none => []
        else []
      let inlineMutantJobs :=
        if prof.includeMutants && effInit && !effInlineMutants.isEmpty then
          match effInv? with
          | some inv =>
              let mBackend :=
                match prof.mutantBackend with
                | .sim _ => .sim prof.mutantSimSamples
                | other => other
              let mSteps :=
                match mBackend with
                | .sim _ => some prof.mutantSimSteps
                | .apalache => some prof.maxSteps
                | _ => none
              let tag :=
                match mBackend with
                | .sim _ => "NEG-SIM"
                | .apalache => "NEG-BMC"
                | _ => "NEG-TLC"
              effInlineMutants.map fun mutStep =>
                { label := s!"[{tag}] {a.relPath}::{m.name}::{mutStep}"
                  specPath := a.relPath
                  backend := mBackend
                  mainModule? := some m.name
                  stepAction? := some mutStep
                  invariant := inv
                  maxSteps? := mSteps
                  expect := .fail }
          | none => []
        else []
      let modJobs := testJobs ++ simJobs ++ tlcJobs ++ bmcJobs ++ inlineMutantJobs
      if modJobs.isEmpty && !allLocalTargets.contains m.name then
        acc ++ [{
          label := s!"[TYPECHECK] {m.name}"
          specPath := a.relPath
          backend := .typecheck
          mainModule? := none
          invariant := ""
          maxSteps? := none
          expect := .pass
        }]
      else
        acc ++ modJobs
  ) []
  if jobs.isEmpty then
    [{ label := s!"[TYPECHECK] {a.relPath}"
       specPath := a.relPath
       backend := .typecheck
       mainModule? := none
       invariant := ""
       maxSteps? := none
       expect := .pass }]
  else
    jobs

/-! ## 4. Direct Disk Loader & Recursive Directory Discovery -/

private def normalizeRelPath (p : String) : String :=
  if p.startsWith "./" then (p.drop 2).toString else p

/-- Read and statically analyze a single `.qnt` file directly from disk. -/
def loadQuintFile (rootDir relPath : String) : IO QntFileAnalysis := do
  let norm := normalizeRelPath relPath
  let fullPath :=
    let p := System.FilePath.mk norm
    if p.isAbsolute || rootDir.isEmpty || rootDir == "." then p
    else System.FilePath.mk rootDir / p
  let src ← IO.FS.readFile fullPath
  pure (scanQuintSource norm src)

private def resolveRelativeQntPath (fromFileRel importSpec : String) : String :=
  let withExt := if importSpec.endsWith ".qnt" then importSpec else importSpec ++ ".qnt"
  let baseDir := (System.FilePath.mk fromFileRel).parent.getD (System.FilePath.mk ".")
  let cleaned := if withExt.startsWith "./" then (withExt.drop 2).toString else withExt
  let joined :=
    if baseDir.toString.isEmpty || baseDir.toString == "." then cleaned
    else s!"{baseDir}/{cleaned}"
  normalizeRelPath joined

/-- Read a `.qnt` file and resolve external `import <mod>.* from "<path>"` inheritance
for `.extension` modules with `stepNeg_*` inline mutants. -/
def loadQuintFileResolved (rootDir relPath : String) : IO QntFileAnalysis := do
  let analysis ← loadQuintFile rootDir relPath
  let mut resolvedMods : List QntModuleInfo := []
  for m in analysis.modules do
    if m.externalImports.isEmpty || m.inlineMutantSteps.isEmpty then
      resolvedMods := resolvedMods ++ [m]
    else
      let mut effInit := m.hasInit
      let mut effInvs := m.invariants
      for (impMod, fromPath) in m.externalImports do
        let targetRel := resolveRelativeQntPath analysis.relPath fromPath
        try
          let targetA ← loadQuintFile rootDir targetRel
          if let some bm := targetA.modules.find? (fun x => x.name == impMod) then
            let closure := resolveTransitiveClosure targetA.modules bm
            if closure.any QntModuleInfo.hasInit then effInit := true
            for c in closure do
              for iv in c.invariants do
                if !effInvs.contains iv then
                  effInvs := effInvs ++ [iv]
        catch _ => pure ()
      resolvedMods := resolvedMods ++ [{ m with hasInit := effInit, invariants := effInvs }]
  pure { analysis with modules := resolvedMods }

set_option genSizeOf false in
set_option genInjectivity false in
/-- Declarative descriptor for fail-closed disk-parity verification of an
`.extension` prototype against its on-disk base `.qnt` module. -/
structure ExtensionParitySpec where
  relPath        : String
  moduleName     : String
  baseRelPath    : String
  baseModuleName : String
  baseInvName    : String
  baseVars       : List String
  stepNegActions : List String := []
  deriving BEq, Repr

/-- Fail-closed disk parity verifier for `.extension` specs against their base `.qnt` files. -/
def checkExtensionDiskParityIO (rootDir : String) (specs : List ExtensionParitySpec) :
    IO (Except String (Nat × Nat)) := do
  let mut errors : List String := []
  let mut totalVars : Nat := 0
  let mut totalNegs : Nat := 0
  for ext in specs do
    let analysis ← loadQuintFile rootDir ext.baseRelPath
    match analysis.modules.find? (fun m => m.name == ext.baseModuleName) with
    | none =>
        errors := errors ++ [s!"{ext.relPath}: base module '{ext.baseModuleName}' not found in {ext.baseRelPath}"]
    | some bm =>
        let missingVars := bm.vars.filter (fun v => !ext.baseVars.contains v)
        if !missingVars.isEmpty then
          errors := errors ++ [s!"{ext.relPath}: unframed base vars in {ext.baseRelPath}::{ext.baseModuleName}: {missingVars}"]
        let extraVars := ext.baseVars.filter (fun v => !bm.vars.contains v)
        if !extraVars.isEmpty then
          errors := errors ++ [s!"{ext.relPath}: stale base vars no longer in {ext.baseRelPath}::{ext.baseModuleName}: {extraVars}"]
        if !bm.invariants.contains ext.baseInvName then
          errors := errors ++ [s!"{ext.relPath}: base invariant '{ext.baseInvName}' not found in {ext.baseRelPath}::{ext.baseModuleName} (found: {bm.invariants})"]
        totalVars := totalVars + bm.vars.length
        totalNegs := totalNegs + ext.stepNegActions.length
  if errors.isEmpty then
    pure (.ok (totalVars, totalNegs))
  else
    pure (.error (String.intercalate "\n" errors))

/-- Recursively discover all `.qnt` files under `dirRelPath` (sorted
deterministically, skipping hidden dot-directories). -/
partial def discoverQuintPaths (rootDir dirRelPath : String) : IO (List String) := do
  let normDir := normalizeRelPath dirRelPath
  let fullDir :=
    let p := System.FilePath.mk normDir
    if p.isAbsolute || rootDir.isEmpty || rootDir == "." then p
    else System.FilePath.mk rootDir / p
  if !(← fullDir.pathExists) then
    return []
  if !(← fullDir.isDir) then
    return if normDir.endsWith ".qnt" then [normDir] else []
  let entries ← fullDir.readDir
  let sorted := entries.toList.mergeSort (fun a b => a.fileName <= b.fileName)
  let mut out : Array String := #[]
  for e in sorted do
    let name := e.fileName
    if name.startsWith "." then
      continue
    let childRel :=
      if normDir.isEmpty || normDir == "." then name
      else s!"{normDir}/{name}"
    if ← e.path.isDir then
      let sub ← discoverQuintPaths rootDir childRel
      for s in sub do
        out := out.push s
    else if name.endsWith ".qnt" then
      out := out.push childRel
  pure out.toList

/-- Discover and analyze all `.qnt` files under `dirRelPath` (optionally skipping
files already managed by projected Lean POO artifacts). -/
def discoverQuintFiles (rootDir dirRelPath : String)
    (excludeRelPaths : List String := []) : IO (List QntFileAnalysis) := do
  let paths ← discoverQuintPaths rootDir dirRelPath
  let excluded := excludeRelPaths.map normalizeRelPath
  let mut out : Array QntFileAnalysis := #[]
  for p in paths do
    if !excluded.contains p then
      let a ← loadQuintFile rootDir p
      out := out.push a
  pure out.toList

/-! ## 5. Zero-Rewrite POO Extension Bridge Over Existing `.qnt` Files -/

/-- Create an `.extension` `QntSpec` prototype that directly inherits an
existing `.qnt` file on disk via `import <baseModule>.* from "<importPath>"`,
auto-framing `baseVars` in any added actions without duplicating the base `.qnt`
file in Lean. -/
def QntSpec.inheritFromFile (moduleName importPath baseModule : String)
    (baseVars : List String := []) : QntSpec :=
  QntSpec.stack
    [ QntSpec.setModuleKind (.extension baseVars),
      QntSpec.addImports [{ spec := s!"import {baseModule}.* from \"{importPath}\"" }] ]
    (QntSpec.empty moduleName)

/-- Load an existing `.qnt` file from disk and construct a `QntSpec` extension
prototype pre-populated with that base module's declared `var` names for
automatic framing. -/
def loadExtensionBase (rootDir relPath importPath moduleName : String)
    (baseModule? : Option String := none) : IO QntSpec := do
  let analysis ← loadQuintFile rootDir relPath
  let chosen? :=
    match baseModule? with
    | some bm => analysis.modules.find? (fun (m : QntModuleInfo) => m.name == bm)
    | none => analysis.modules.head?
  match chosen? with
  | some m => pure (QntSpec.inheritFromFile moduleName importPath m.name m.vars)
  | none =>
      throw (IO.userError s!"No Quint module found in {relPath}")

/-! ## 6. Soundness Theorems on Pure Scanner & Classification -/

theorem isNegativeModuleName_negPrefix (rest : String) :
    isNegativeModuleName ("neg_" ++ rest) = true := by
  simp [isNegativeModuleName, String.toList_append]

theorem pickMasterInvariant_prefers_invAll (invs : List String)
    (hMem : "invAll" ∈ invs) :
    pickMasterInvariant invs = some "invAll" := by
  unfold pickMasterInvariant masterInvariantPriority
  simp [hMem]

theorem inheritFromFile_moduleKind (moduleName importPath baseModule : String)
    (baseVars : List String) :
    (QntSpec.inheritFromFile moduleName importPath baseModule baseVars).moduleKind =
      .extension baseVars := rfl

theorem isPositiveStepAlias_stepSafe :
    isPositiveStepAlias "stepSafe" = true := rfl

theorem isInlineMutantStepName_excludes_internal_mut (name : String)
    (hEnd : name.endsWith "__mut" = true) :
    isInlineMutantStepName name = false := by
  simp [isInlineMutantStepName, hEnd]

end LeanPoo.Quint
