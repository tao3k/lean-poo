import LeanPoo.Verification.RefinementPremisesModel
import LeanPoo.Verification.JsonProto
import LeanPoo.Verification.JsonProtoIO
import LeanPoo.Verification.ManifestProto

/-!
  Whole-Codebase Refinement Premise Verification Engine & Unified Suite Gate
  (`LeanPoo.Verification.RefinementPremises`).

  Evaluates declarative POO prototype-composed premise manifests (`extends`,
  `includes`, `ruleTemplates`, `ruleOverrides`, `$variants`, `$each`, `$ref`,
  C4 `$sealed`/`$appendOnly`/`$min`/`$required`, `select`, `strictAdvisory`,
  `reportPath`) BOTH:
  1. Automatically inside every unified `--refute-suite` campaign
     (`runUnifiedSuitePremisesIO`), enforcing `requirePremises` fail-closed.
  2. Standalone via the minimal POO-overlay CLI:
     `leanpoo-verify --check-premises <manifest-or-overlay.json> [--root <dir>]`.
-/

namespace LeanPoo.Verification

/-! ## 1. Standalone Premise Manifest Materialization -/

private def getOptBoolE (obj : Lean.Json) (key : String) (default : Bool) (ctx : String) :
    Except String Bool :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON boolean"

private def getOptStrArrE (obj : Lean.Json) (key ctx : String) : Except String (List String) :=
  match obj.getObjVal? key with
  | .error _ => .ok []
  | .ok (.arr xs) => do
      let mut out : List String := []
      for x in xs do
        match x with
        | .str s => out := out ++ [s]
        | _ => throw s!"{ctx}: array '{key}' must contain JSON strings"
      pure out
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON array of strings"

private def parsePremiseSelectE (root : Lean.Json) : Except String PremiseSelectSpec :=
  match root.getObjVal? "select" with
  | .error _ => .ok {}
  | .ok (.obj m) => do
      let obj := Lean.Json.obj m
      let rules ← getOptStrArrE obj "rules" "premise-manifest.select"
      let domains ← getOptStrArrE obj "domains" "premise-manifest.select"
      pure { rules := rules, domains := domains }
  | .ok _ => .error "premise-manifest: 'select' must be a JSON object"

private def expandPremiseManifestRulesE (root : Lean.Json) (stripMeta : Bool) :
    Except String (List Lean.Json) := do
  let rawTemplates ←
    match root.getObjVal? "ruleTemplates" with
    | .error _ => pure []
    | .ok (.obj m) => pure m.toList
    | .ok _ => throw "premise-manifest: 'ruleTemplates' must be a JSON object"
  let templates ← resolveLinearizedProtoMapE [] rawTemplates "ruleTemplates"
  let rawRules ←
    match root.getObjVal? "premiseRules" with
    | .ok (.arr arr) => pure arr.toList
    | .ok _ => throw "premise-manifest: 'premiseRules' must be a JSON array"
    | .error _ => throw "premise-manifest: missing required 'premiseRules' array"
  if rawRules.isEmpty then
    throw "premise-manifest: 'premiseRules' must contain at least one rule"
  let mut expanded : List Lean.Json := []
  let mut idx : Nat := 0
  for raw in rawRules do
    let exs ← expandProtoWithVariantsE templates raw s!"premiseRules[{idx}]" (stripMeta := false)
    expanded := expanded ++ exs
    idx := idx + 1
  let overrides ←
    match root.getObjVal? "ruleOverrides" with
    | .error _ => pure []
    | .ok (.obj m) => pure m.toList
    | .ok _ => throw "premise-manifest: 'ruleOverrides' must be a JSON object"
  applyCheckedOverridesE overrides expanded "premise-manifest.ruleOverrides" stripMeta

private def decodePremiseManifestFromRulesE (root : Lean.Json) (rulesJson : List Lean.Json) :
    Except String PremiseManifest := do
  let parsed ← parsePremiseRuleListJsonE rulesJson
  let sel ← parsePremiseSelectE root
  let strictAdv ← getOptBoolE root "strictAdvisory" false "premise-manifest"
  let reportPath? ←
    match root.getObjVal? "reportPath" with
    | .error _ => pure none
    | .ok (.str s) =>
        let t := s.trimAscii.toString
        if t.isEmpty then throw "premise-manifest: 'reportPath' must be non-empty" else pure (some t)
    | .ok _ => throw "premise-manifest: 'reportPath' must be a JSON string"
  pure { rules := parsed
         select := sel
         strictAdvisory := strictAdv
         reportPath? := reportPath? }

/-- Materialize a POO prototype premise manifest JSON object:
resolves `ruleTemplates` with diamond-deduplicated C3 linearization + C4
`$sealed`/`$appendOnly`/`$min`/`$required` + `${super.<path>}`, expands each
rule's `extends` + `$variants` + `$each` + `$ref` + nested `${self.<path>}`,
applies declarative `ruleOverrides`, and parses `select`/`strictAdvisory`/`reportPath`. -/
def materializePremiseManifestJsonE (root : Lean.Json) : Except String PremiseManifest := do
  let patched ← expandPremiseManifestRulesE root true
  decodePremiseManifestFromRulesE root patched

/-- Pure string entrypoint parsing a POO prototype premise manifest. -/
def parsePremiseManifestProtoE (content : String) : Except String PremiseManifest := do
  let root ← (Lean.Json.parse content).mapError fun e => s!"premise-manifest JSON parse error: {e}"
  materializePremiseManifestJsonE root

/-! ## 2. Modular Disk Loader (`includes` + file-level `extends` + `$import`) -/

private def mergePremiseSharedSlotsE (base frag : Lean.Json) (ctx : String) :
    Except String Lean.Json :=
  let sharedKeys :=
    [ "ruleTemplates", "ruleOverrides", "select", "strictAdvisory", "reportPath",
      "$sealed", "$appendOnly", "$required", "$min" ]
  let entries :=
    match frag with
    | .obj m => m.toList.filter fun kv => sharedKeys.contains kv.1
    | _ => []
  jsonCheckedMergeE base (Lean.Json.mkObj entries) ctx

private partial def loadPremiseManifestRec (root filePath : System.FilePath)
    (visiting : List String) : IO (Except String (Lean.Json × List Lean.Json)) := do
  let key := filePath.toString
  if visiting.contains key then
    return .error s!"premise-manifest: circular include/extends involving '{key}'"
  if !(← filePath.pathExists) then
    return .error s!"premise-manifest: file not found: '{key}'"
  let content ← IO.FS.readFile filePath
  let raw ←
    match Lean.Json.parse content with
    | .ok j => pure j
    | .error err => return .error s!"premise-manifest JSON parse error in '{key}': {err}"
  let curDir := filePath.parent.getD root
  let nextVisiting := key :: visiting
  let extPaths ←
    match parseExtendsListE raw key with
    | .ok xs => pure xs
    | .error err => return .error err
  let mut composedShared := Lean.Json.mkObj []
  let mut rulesJson : List Lean.Json := []
  for ep in extPaths do
    let parentFp := resolveProtoFilePath root curDir ep
    match ← loadPremiseManifestRec root parentFp nextVisiting with
    | .error err => return .error err
    | .ok (pShared, pRules) =>
        match mergePremiseSharedSlotsE composedShared pShared key with
        | .error err => return .error err
        | .ok m => composedShared := m
        rulesJson := rulesJson ++ pRules
  match mergePremiseSharedSlotsE composedShared raw key with
  | .error err => return .error err
  | .ok m => composedShared := m
  match raw.getObjVal? "premiseRules" with
  | .ok (.arr arr) => rulesJson := rulesJson ++ arr.toList
  | .ok _ => return .error s!"{key}: 'premiseRules' must be a JSON array"
  | .error _ => pure ()
  let incPaths ←
    match extractProtoIncludesE raw key with
    | .ok xs => pure xs
    | .error err => return .error err
  for ip in incPaths do
    let incFp := resolveProtoFilePath root curDir ip
    if !(← incFp.pathExists) then
      return .error s!"{key}: included path not found: '{ip}' ({incFp})"
    let files ←
      if ← incFp.isDir then collectProtoJsonFilesSorted incFp key else pure [incFp]
    for f in files do
      match ← loadPremiseManifestRec root f nextVisiting with
      | .error err => return .error err
      | .ok (fShared, fRules) =>
          match mergePremiseSharedSlotsE composedShared fShared f.toString with
          | .error err => return .error err
          | .ok m => composedShared := m
          rulesJson := rulesJson ++ fRules
  pure (.ok (composedShared, rulesJson))

/-- Load and materialize a modular POO premise manifest or AI-agent overlay
from disk (`extends`, `includes`, `ruleTemplates`, `ruleOverrides`, `$variants`,
`$each`, `$ref`, cross-file `$import`, `$sealed`/`$appendOnly`/`$min`/`$required`,
`select`). -/
def loadPremiseManifestProtoIO (root : System.FilePath) (manifestPath : String) :
    IO (Except String PremiseManifest) := do
  let fp :=
    let p := System.FilePath.mk manifestPath
    if p.isAbsolute then p else root / p
  let curDir := fp.parent.getD root
  match ← loadPremiseManifestRec root fp [] with
  | .error err => pure (.error err)
  | .ok (sharedObj, rulesArr) =>
      let merged := jsonDeepMerge sharedObj
        (Lean.Json.mkObj [("premiseRules", Lean.Json.arr rulesArr.toArray)])
      match expandPremiseManifestRulesE merged false with
      | .error err => pure (.error err)
      | .ok preRules =>
          match ← resolveJsonImportsIO root curDir [] (.arr preRules.toArray) "premise-manifest" with
          | .error err => pure (.error err)
          | .ok (.arr resolvedArr) =>
              let finalized : Except String (List Lean.Json) := do
                let mut out : List Lean.Json := []
                let mut idx : Nat := 0
                for r in resolvedArr.toList do
                  let fr ← finalizeProtoInstanceE r s!"premiseRules[{idx}]" true
                  out := out ++ [fr]
                  idx := idx + 1
                pure out
              match finalized with
              | .error err => pure (.error err)
              | .ok finRules => pure (decodePremiseManifestFromRulesE merged finRules)
          | .ok _ => pure (.error "premise-manifest: internal invalid resolved rules array")

/-! ## 3. Deterministic Whole-Codebase File Scanner & Suite Evaluator -/

private def joinRel (prefixRel name : String) : String :=
  if prefixRel.isEmpty || prefixRel == "." then name
  else if prefixRel.endsWith "/" then prefixRel ++ name
  else prefixRel ++ "/" ++ name

private partial def collectFilesUnder (absPath : System.FilePath) (relPath : String) :
    IO (List (String × System.FilePath)) := do
  if ← absPath.isDir then
    let entries ← absPath.readDir
    let sorted := entries.toList.mergeSort fun a b => a.fileName <= b.fileName
    let mut out : List (String × System.FilePath) := []
    for entry in sorted do
      if entry.fileName.startsWith "." then
        continue
      let childRel := joinRel relPath entry.fileName
      let childAbs := entry.path
      if ← childAbs.isDir then
        out := out ++ (← collectFilesUnder childAbs childRel)
      else
        out := out ++ [(childRel, childAbs)]
    pure out
  else
    pure [(relPath, absPath)]

private def readFileTextSafe (fp : System.FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile fp
  match String.fromUTF8? bytes with
  | some s => pure s
  | none =>
      let cs := bytes.foldl (init := #[]) fun acc b =>
        acc.push (if b.toNat < 128 then Char.ofNat b.toNat else '?')
      pure (String.ofList cs.toList)

private def readMatchedFilesForRule (repoRoot : System.FilePath) (rule : PremiseRuleSpec) :
    IO (Except String (List (String × String))) := do
  let mut candidates : List (String × System.FilePath) := []
  let mut seen : List String := []
  for r in rule.roots do
    let cleanRel := if r.startsWith "./" then (r.drop 2).toString else r
    let abs := if cleanRel == "." then repoRoot else repoRoot / System.FilePath.mk cleanRel
    if !(← abs.pathExists) then
      return .error s!"premise rule '{rule.name}': root path not found: '{r}' ({abs})"
    let found ← collectFilesUnder abs (if cleanRel == "." then "" else cleanRel)
    for (rel, fp) in found do
      if !seen.contains rel && pathMatchesRuleFilter rule rel then
        seen := rel :: seen
        candidates := candidates ++ [(rel, fp)]
  let sorted := candidates.mergeSort fun a b => a.1 <= b.1
  let mut snapshots : List (String × String) := []
  for (rel, fp) in sorted do
    let content ← readFileTextSafe fp
    snapshots := snapshots ++ [(rel, content)]
  pure (.ok snapshots)

/-- Evaluate a list of `PremiseRuleSpec`s against real files on disk under
`repoRoot`. Evaluates regular source/protocol premise rules first, then
evaluates `assumeGuaranteeClosure` rules using the exact set of PASSING
blocking premise rule IDs from this run alongside their matched spec files.
Fails closed on any missing root path. -/
def runPremiseSuiteIO (repoRoot : System.FilePath) (rules : List PremiseRuleSpec) :
    IO (Except String PremiseSuiteReport) := do
  let isClosure := fun (r : PremiseRuleSpec) =>
    match r.kind with | .assumeGuaranteeClosure _ => true | _ => false
  let regularRules := rules.filter (fun r => !isClosure r)
  let closureRules := rules.filter isClosure
  let mut results : List PremiseRuleResult := []
  for rule in regularRules do
    match ← readMatchedFilesForRule repoRoot rule with
    | .error err => return .error err
    | .ok snapshots =>
        results := results ++ [evalPremiseRuleOnFiles rule snapshots]
  let dischargedPremises : List String :=
    (results.filter fun rr => rr.rule.tier == .blocking && rr.passed).map fun rr => rr.rule.name
  for rule in closureRules do
    match ← readMatchedFilesForRule repoRoot rule with
    | .error err => return .error err
    | .ok snapshots =>
        let proseRes := evalPremiseRuleOnFiles rule snapshots
        let agViolations : List PremiseViolation :=
          match rule.kind with
          | .assumeGuaranteeClosure graph =>
              (checkAssumeGuaranteeNodes graph.nodes dischargedPremises).map fun (nodeId, detail) =>
                { ruleName := rule.name, filePath := nodeId, lineNumber := 0, detail := detail }
          | _ => []
        results := results ++ [{ proseRes with violations := agViolations ++ proseRes.violations }]
  pure (.ok { results := results })

/-- Print signal-only diagnostics for a `PremiseSuiteReport`: one compact
rollup line on pass, plus exact per-rule / `file:line` details ONLY for failing
rules (zero passing-rule log spam). -/
def printPremiseReportIO (report : PremiseSuiteReport) : IO Unit := do
  let totalRules := report.results.length
  let passedRules := (report.results.filter PremiseRuleResult.passed).length
  let totalFiles : Nat := report.results.foldl (fun acc rr => acc + rr.filesScanned) 0
  let totalViolations : Nat := report.results.foldl (fun acc rr => acc + rr.violations.length) 0
  for rr in report.results do
    if !rr.passed then
      IO.eprintln s!"[PREMISE FAIL] {rr.rule.name} ({rr.rule.domain}, {rr.rule.kind.tag}, {rr.rule.tier.tag}): files={rr.filesScanned} violations={rr.violations.length}"
      if rr.filesScanned == 0 then
        IO.eprintln s!"  VACUOUS: {rr.rule.name}: matched 0 files (fail-closed)"
      for v in rr.violations do
        IO.eprintln s!"  {v.filePath}:{v.lineNumber}: [{v.ruleName}] {v.detail}"
  IO.println s!"[PREMISE-SUMMARY] ok={report.blockingPassed} rules={passedRules}/{totalRules} files={totalFiles} violations={totalViolations}"

/-- Unified suite hook invoked directly by `--refute-suite` (and custom drivers)
so whole-codebase refinement premises are enforced inside ONE single contract
alongside dynamic refutation targets. Returns `true` iff passed (or no premises
configured and `requirePremises = false`). -/
def runUnifiedSuitePremisesIO (repoRoot : System.FilePath) (manifest : RefuteSuiteManifest)
    (overrides : SourceBindingOverrides := {}) :
    IO Bool := do
  if manifest.premiseRules.isEmpty then
    if manifest.requirePremises then
      IO.eprintln "[PREMISE-CONTRACT-ERROR] requirePremises=true but 0 premiseRules loaded"
      return false
    return true
  let scanRoot ←
    match manifest.premiseTarget? with
    | some targetName =>
        match ← resolveNamedSourceTargetIO repoRoot manifest.sourceTargets targetName overrides with
        | .ok resolved => pure resolved.rootPath
        | .error err =>
            IO.eprintln s!"[SOURCE-TARGET-ERROR] {err}"
            return false
    | none =>
        match manifest.premiseRoot? with
        | none => pure repoRoot
        | some p =>
            let fp := System.FilePath.mk p
            pure (if fp.isAbsolute then fp else repoRoot / fp)
  let canonicalScan ← try IO.FS.realPath scanRoot catch _ => pure scanRoot
  match ← runPremiseSuiteIO canonicalScan manifest.premiseRules with
  | .error err =>
      IO.eprintln s!"[PREMISE-SCAN-ERROR] {err}"
      return false
  | .ok report =>
      printPremiseReportIO report
      let ok := if manifest.strictAdvisoryPremises then report.allPassed else report.blockingPassed
      return ok

/-! ## 4. Structured JSON Serialization (`lean-poo.premises.v1`) & Minimal CLI -/

private def violationToJson (v : PremiseViolation) : Lean.Json :=
  Lean.Json.mkObj
    [ ("rule", Lean.Json.str v.ruleName)
    , ("file", Lean.Json.str v.filePath)
    , ("line", Lean.Json.num v.lineNumber)
    , ("detail", Lean.Json.str v.detail)
    ]

private def ruleResultToJson (rr : PremiseRuleResult) : Lean.Json :=
  Lean.Json.mkObj
    [ ("name", Lean.Json.str rr.rule.name)
    , ("domain", Lean.Json.str rr.rule.domain)
    , ("kind", Lean.Json.str rr.rule.kind.tag)
    , ("tier", Lean.Json.str rr.rule.tier.tag)
    , ("filesScanned", Lean.Json.num rr.filesScanned)
    , ("passed", Lean.Json.bool rr.passed)
    , ("violationCount", Lean.Json.num rr.violations.length)
    , ("violations", Lean.Json.arr (rr.violations.map violationToJson).toArray)
    ]

/-- Serialize a `PremiseSuiteReport` into canonical `lean-poo.premises.v1` JSON. -/
def premiseSuiteReportToJson (report : PremiseSuiteReport) : Lean.Json :=
  let verdict := report.toVerdict
  let totalFiles : Nat := report.results.foldl (fun acc rr => acc + rr.filesScanned) 0
  let totalViolations : Nat := report.results.foldl (fun acc rr => acc + rr.violations.length) 0
  Lean.Json.mkObj
    [ ("schema", Lean.Json.str "lean-poo.premises.v1")
    , ("blockingPassed", Lean.Json.bool report.blockingPassed)
    , ("allPassed", Lean.Json.bool report.allPassed)
    , ("verdictSoundPassed", Lean.Json.bool verdict.soundPassed)
    , ("rulesRun", Lean.Json.num report.results.length)
    , ("blockingRulesRun", Lean.Json.num verdict.targetsRun)
    , ("blockingRulesPassed", Lean.Json.num verdict.targetsPassed)
    , ("blockingRulesFailed", Lean.Json.num verdict.targetsFailed)
    , ("totalFilesScanned", Lean.Json.num totalFiles)
    , ("totalViolations", Lean.Json.num totalViolations)
    , ("results", Lean.Json.arr (report.results.map ruleResultToJson).toArray)
    ]

/-- Minimal CLI entrypoint for `--check-premises`:
`leanpoo-verify --check-premises <manifest-or-overlay.json> [--root <dir>]`.
All adaptive selection, overrides, strictness, and report output paths are
controlled declaratively inside the POO JSON manifest/overlay. -/
def runCheckPremisesCli (args : List String) : IO UInt32 := do
  let rec parse (manifestPath : String) (rootDir : System.FilePath) :
      List String → IO (String × System.FilePath)
    | [] => pure (manifestPath, rootDir)
    | "--check-premises" :: v :: rest => parse v rootDir rest
    | "--root" :: v :: rest => parse manifestPath (System.FilePath.mk v) rest
    | other :: _ => throw (IO.userError s!"Unknown --check-premises CLI flag: {other}")
  let (manifestPath, rootDir) ← parse "" (System.FilePath.mk ".") args
  if manifestPath.isEmpty then
    IO.eprintln "Usage: leanpoo-verify --check-premises <manifest-or-overlay.json> [--root <dir>]"
    return 2
  let canonicalRoot ← try IO.FS.realPath rootDir catch _ => pure rootDir
  let manifest ←
    match ← loadPremiseManifestProtoIO canonicalRoot manifestPath with
    | .ok m => pure m
    | .error err =>
        IO.eprintln s!"[PREMISE-MANIFEST-ERROR] {err}"
        return 2
  let selected ←
    match selectPremiseRulesE manifest.select.rules manifest.select.domains manifest.rules with
    | .ok rs => pure rs
    | .error err =>
        IO.eprintln s!"[PREMISE-SELECT-ERROR] {err}"
        return 2
  let report ←
    match ← runPremiseSuiteIO canonicalRoot selected with
    | .ok rep => pure rep
    | .error err =>
        IO.eprintln s!"[PREMISE-SCAN-ERROR] {err}"
        return 2
  let jsonStr := (premiseSuiteReportToJson report).pretty 2
  if let some outPath := manifest.reportPath? then
    let fp :=
      let p := System.FilePath.mk outPath
      if p.isAbsolute then p else canonicalRoot / p
    if let some parent := fp.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile fp (jsonStr ++ "\n")
  printPremiseReportIO report
  let ok := if manifest.strictAdvisory then report.allPassed else report.blockingPassed
  return if ok then 0 else 1

/-- Standalone CLI entrypoint (`leanpoo-verify --resolve-source <manifest.json> ...`)
that resolves a declared `sourceTargets` entry using the portable 4-tier chain
(CLI > Env > user temporary/ignored binding file > auto-discovery) and prints
canonical JSON for downstream tools (CBMC, C replay, CI scripts). -/
def runResolveSourceCli (args : List String) : IO UInt32 := do
  let rec parse (manifestPath targetName rootDir : String) (ov : SourceBindingOverrides) :
      List String → IO (String × String × String × SourceBindingOverrides)
    | [] => pure (manifestPath, targetName, rootDir, ov)
    | "--resolve-source" :: v :: rest => parse v targetName rootDir ov rest
    | "--target" :: v :: rest => parse manifestPath v rootDir ov rest
    | "--root" :: v :: rest => parse manifestPath targetName v ov rest
    | "--source-root" :: v :: rest => parse manifestPath targetName rootDir (applySourceRootArg ov v) rest
    | "--source-binding-file" :: v :: rest => parse manifestPath targetName rootDir { ov with bindingFile? := some v } rest
    | "--allow-branch-mismatch" :: rest => parse manifestPath targetName rootDir { ov with allowBranchMismatch := true } rest
    | other :: _ => throw (IO.userError s!"Unknown --resolve-source CLI flag: {other}")
  let (manifestPath, targetName, rootDir, ov) ← parse "" "" "." {} args
  if manifestPath.isEmpty then
    IO.eprintln "Usage: leanpoo-verify --resolve-source <manifest.json> [--target <name>] [--root <dir>] [--source-root [name=]<dir>] [--source-binding-file <tmp.json>] [--allow-branch-mismatch]"
    return 2
  let canonicalRoot ← try IO.FS.realPath (System.FilePath.mk rootDir) catch _ => pure (System.FilePath.mk rootDir)
  let manifest ←
    match ← loadRefuteSuiteManifestProtoIO canonicalRoot manifestPath ov with
    | .ok m => pure m
    | .error err =>
        IO.eprintln s!"[SOURCE-TARGET-MANIFEST-ERROR] {err}"
        return 2
  let chosenTarget :=
    if !targetName.isEmpty then targetName
    else manifest.premiseTarget?.getD ((manifest.sourceTargets.head?.map SourceTargetSpec.name).getD "")
  if chosenTarget.isEmpty then
    IO.eprintln "[SOURCE-TARGET-ERROR] manifest declares no 'sourceTargets' and no --target was provided"
    return 2
  match ← resolveNamedSourceTargetIO canonicalRoot manifest.sourceTargets chosenTarget ov with
  | .error err =>
      IO.eprintln s!"[SOURCE-TARGET-ERROR] {err}"
      return 1
  | .ok resolved =>
      IO.println ((resolvedSourceTargetToJson resolved).pretty 2)
      return 0

end LeanPoo.Verification
