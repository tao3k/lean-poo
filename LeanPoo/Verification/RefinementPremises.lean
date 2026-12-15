import LeanPoo.Verification.RefinementPremisesModel
import LeanPoo.Verification.JsonProto
import LeanPoo.Verification.ManifestProto

/-!
  Whole-Codebase Refinement Premise Verification Engine & Minimal POO CLI
  (`LeanPoo.Verification.RefinementPremises`).

  Evaluates declarative POO prototype-composed premise manifests and ephemeral
  AI-agent overlays (`extends`, `includes`, `ruleTemplates`, `ruleOverrides`,
  `select`, `strictAdvisory`, `reportPath`, `<field>+` additive arrays, and
  `${self.<slot>}` interpolation) across 100% of a real repository root.

  Minimal CLI (all adaptive tuning lives in the POO JSON manifest/overlay):
  ```
  leanpoo-verify --check-premises <manifest-or-overlay.json> [--root <dir>]
  ```
  - Exit `0`: all selected blocking (or all when `"strictAdvisory": true`) rules
    scanned >= 1 file and recorded 0 violations.
  - Exit `1`: at least one violation or vacuous (0-file) blocking rule.
  - Exit `2`: manifest parse error, missing root, or unknown override/select key.
-/

namespace LeanPoo.Verification

/-! ## 1. JSON Parsing Helpers (Fail-Closed) -/

private def getReqStringE (obj : Lean.Json) (key ctx : String) : Except String String :=
  match obj.getObjVal? key with
  | .ok (.str s) =>
      if s.isEmpty then .error s!"{ctx}: field '{key}' must be non-empty" else .ok s
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON string"
  | .error _ => .error s!"{ctx}: missing required string field '{key}'"

private def getOptStringE (obj : Lean.Json) (key default ctx : String) : Except String String :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON string"

private def getOptBoolE (obj : Lean.Json) (key : String) (default : Bool) (ctx : String) :
    Except String Bool :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON boolean"

private def getStringArrayE (obj : Lean.Json) (key ctx : String) (required : Bool)
    (allowEmpty : Bool := true) : Except String (List String) :=
  match obj.getObjVal? key with
  | .error _ =>
      if required then .error s!"{ctx}: missing required string array '{key}'" else .ok []
  | .ok (.arr xs) => do
      let mut out : List String := []
      for x in xs do
        match x with
        | .str s => out := out ++ [s]
        | _ => throw s!"{ctx}: array '{key}' must contain JSON strings"
      if !allowEmpty && out.isEmpty then
        throw s!"{ctx}: array '{key}' must be non-empty"
      pure out
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON array of strings"

private def getRegistryMapE (obj : Lean.Json) (key ctx : String) :
    Except String (List (String × String)) :=
  match obj.getObjVal? key with
  | .error _ => .error s!"{ctx}: missing required object/array '{key}'"
  | .ok (.obj m) => do
      let mut out : List (String × String) := []
      for (k, v) in m.toList do
        match v with
        | .str cls =>
            if k.isEmpty || cls.trimAscii.toString.isEmpty then
              throw s!"{ctx}: registry entry '{k}' must have non-empty symbol and classification"
            out := out ++ [(k, cls)]
        | _ => throw s!"{ctx}: registry classification for '{k}' must be a JSON string"
      pure out
  | .ok (.arr xs) => do
      let mut out : List (String × String) := []
      for x in xs do
        match x with
        | .str sym =>
            if sym.isEmpty then throw s!"{ctx}: registry symbol must be non-empty"
            out := out ++ [(sym, "registered")]
        | .obj _ =>
            let sym ← getReqStringE x "symbol" s!"{ctx}.{key}"
            let cls ← getReqStringE x "class" s!"{ctx}.{key}"
            out := out ++ [(sym, cls)]
        | _ => throw s!"{ctx}: '{key}' entries must be strings or symbol/class objects"
      pure out
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON object or array"

private def parseTierE (obj : Lean.Json) (ctx : String) : Except String PremiseTier :=
  match obj.getObjVal? "tier" with
  | .error _ => .ok .blocking
  | .ok (.str "blocking") => .ok .blocking
  | .ok (.str "advisory") => .ok .advisory
  | .ok other => .error s!"{ctx}: invalid tier '{other.compress}' (expected 'blocking' or 'advisory')"

private def parseRuleKindE (obj : Lean.Json) (ctx : String) : Except String PremiseRuleKind := do
  let kind ← getReqStringE obj "kind" ctx
  match kind with
  | "forbidPattern" =>
      let pat ← getReqStringE obj "pattern" ctx
      let allow ← getStringArrayE obj "allowlist" ctx false
      let cmts ← getStringArrayE obj "commentPrefixes" ctx false
      pure (.forbidPattern pat allow cmts)
  | "closedRegistry" =>
      let pref ← getReqStringE obj "extractPrefix" ctx
      let stops ← getOptStringE obj "stopChars" "()[]{};,\"'" ctx
      let reg ← getRegistryMapE obj "registry" ctx
      let cmts ← getStringArrayE obj "commentPrefixes" ctx false
      pure (.closedRegistry pref stops reg cmts)
  | "requireAllTokens" =>
      let startM ← getOptStringE obj "startMarker" "" ctx
      let endM ← getOptStringE obj "endMarker" "" ctx
      let req ← getStringArrayE obj "requiredTokens" ctx true false
      pure (.requireAllTokens startM endM req)
  | "forbidSequenceAfter" =>
      let trig ← getReqStringE obj "trigger" ctx
      let rst ← getOptStringE obj "resetTrigger" "" ctx
      let forb ← getStringArrayE obj "forbiddenTokens" ctx true false
      let win ←
        match obj.getObjValAs? Nat "windowLines" with
        | .ok n =>
            if n == 0 then throw s!"{ctx}: 'windowLines' must be > 0" else pure n
        | .error _ => throw s!"{ctx}: missing or invalid positive integer 'windowLines'"
      let cmts ← getStringArrayE obj "commentPrefixes" ctx false
      pure (.forbidSequenceAfter trig rst forb win cmts)
  | other =>
      throw s!"{ctx}: unknown premise rule kind '{other}'"

private def parsePremiseRuleE (obj : Lean.Json) (idx : Nat) : Except String PremiseRuleSpec := do
  let ctx := s!"premiseRules[{idx}]"
  let name ← getReqStringE obj "name" ctx
  let rctx := s!"premiseRule '{name}'"
  let domain ← getOptStringE obj "domain" "default" rctx
  let roots ← getStringArrayE obj "roots" rctx true false
  let suffixes ← getStringArrayE obj "suffixes" rctx false
  let excludes ← getStringArrayE obj "excludeSubstrings" rctx false
  let tier ← parseTierE obj rctx
  let kind ← parseRuleKindE obj rctx
  pure { name := name
         domain := domain
         roots := roots
         suffixes := suffixes
         excludeSubstrings := excludes
         tier := tier
         kind := kind }

private def parsePremiseSelectE (root : Lean.Json) : Except String PremiseSelectSpec :=
  match root.getObjVal? "select" with
  | .error _ => .ok {}
  | .ok (.obj m) => do
      let obj := Lean.Json.obj m
      let rules ← getStringArrayE obj "rules" "premise-manifest.select" false
      let domains ← getStringArrayE obj "domains" "premise-manifest.select" false
      pure { rules := rules, domains := domains }
  | .ok _ => .error "premise-manifest: 'select' must be a JSON object"

/-! ## 2. POO Prototype Materialization (`ruleTemplates`, `ruleOverrides`, `select`) -/

/-- Materialize a POO prototype premise manifest JSON object:
resolves `ruleTemplates` with diamond-deduplicated C3 linearization + C4
`$sealed`/`$appendOnly` + `${super.<path>}`, expands each rule's `extends` +
`$variants` matrix + nested `${self.<path>}`, applies declarative `ruleOverrides`
(enforcing unknown-name and `$sealed`/`$appendOnly` fail-closed), parses `select`
/ `strictAdvisory` / `reportPath`, and rejects empty or duplicate rules. -/
def materializePremiseManifestJsonE (root : Lean.Json) : Except String PremiseManifest := do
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
  let patched ← applyCheckedOverridesE overrides expanded "premise-manifest.ruleOverrides"
  let mut parsed : List PremiseRuleSpec := []
  let mut seen : List String := []
  let mut pIdx : Nat := 0
  for rJson in patched do
    let rule ← parsePremiseRuleE rJson pIdx
    if seen.contains rule.name then
      throw s!"premise-manifest: duplicate premise rule name '{rule.name}'"
    seen := rule.name :: seen
    parsed := parsed ++ [rule]
    pIdx := pIdx + 1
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

/-- Pure string entrypoint parsing a POO prototype premise manifest. -/
def parsePremiseManifestProtoE (content : String) : Except String PremiseManifest := do
  let root ← (Lean.Json.parse content).mapError fun e => s!"premise-manifest JSON parse error: {e}"
  materializePremiseManifestJsonE root

/-! ## 3. Modular Disk Loader (`includes` + file-level `extends` Overlays) -/

private def resolvePremisePath (root currentDir : System.FilePath) (spec : String) :
    System.FilePath :=
  if spec.startsWith "/" then
    System.FilePath.mk spec
  else if spec.startsWith "./" || spec.startsWith "../" then
    currentDir / System.FilePath.mk spec
  else
    root / System.FilePath.mk spec

private partial def collectPremiseJsonSorted (dir : System.FilePath) (skipPath : String) :
    IO (List System.FilePath) := do
  let entries ← dir.readDir
  let sorted := entries.toList.mergeSort fun a b => a.fileName <= b.fileName
  let mut out : List System.FilePath := []
  for entry in sorted do
    if entry.fileName.startsWith "." then
      continue
    let p := entry.path
    if ← p.isDir then
      out := out ++ (← collectPremiseJsonSorted p skipPath)
    else if entry.fileName.endsWith ".json" && p.toString != skipPath then
      out := out ++ [p]
  pure out

private def extractPremiseIncludesE (j : Lean.Json) (ctx : String) : Except String (List String) :=
  match j.getObjVal? "includes" with
  | .error _ => .ok []
  | .ok (.arr xs) => do
      let mut out : List String := []
      for x in xs do
        match x with
        | .str s =>
            let t := s.trimAscii.toString
            if t.isEmpty then throw s!"{ctx}: 'includes' entries must be non-empty"
            out := out ++ [t]
        | _ => throw s!"{ctx}: 'includes' must be an array of strings"
      pure out
  | .ok _ => .error s!"{ctx}: 'includes' must be a JSON array"

private def mergePremiseSharedSlots (base frag : Lean.Json) : Lean.Json :=
  let sharedKeys :=
    [ "ruleTemplates", "ruleOverrides", "select", "strictAdvisory", "reportPath" ]
  let entries :=
    match frag with
    | .obj m => m.toList.filter fun kv => sharedKeys.contains kv.1
    | _ => []
  jsonDeepMerge base (Lean.Json.mkObj entries)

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
    let parentFp := resolvePremisePath root curDir ep
    match ← loadPremiseManifestRec root parentFp nextVisiting with
    | .error err => return .error err
    | .ok (pShared, pRules) =>
        composedShared := mergePremiseSharedSlots composedShared pShared
        rulesJson := rulesJson ++ pRules
  composedShared := mergePremiseSharedSlots composedShared raw
  match raw.getObjVal? "premiseRules" with
  | .ok (.arr arr) => rulesJson := rulesJson ++ arr.toList
  | .ok _ => return .error s!"{key}: 'premiseRules' must be a JSON array"
  | .error _ => pure ()
  let incPaths ←
    match extractPremiseIncludesE raw key with
    | .ok xs => pure xs
    | .error err => return .error err
  for ip in incPaths do
    let incFp := resolvePremisePath root curDir ip
    if !(← incFp.pathExists) then
      return .error s!"{key}: included path not found: '{ip}' ({incFp})"
    let files ←
      if ← incFp.isDir then collectPremiseJsonSorted incFp key else pure [incFp]
    for f in files do
      match ← loadPremiseManifestRec root f nextVisiting with
      | .error err => return .error err
      | .ok (fShared, fRules) =>
          composedShared := mergePremiseSharedSlots composedShared fShared
          rulesJson := rulesJson ++ fRules
  pure (.ok (composedShared, rulesJson))

/-- Load and materialize a modular POO premise manifest or AI-agent overlay
from disk (`extends`, `includes`, `ruleTemplates`, `ruleOverrides`, `select`,
`strictAdvisory`, `reportPath`). -/
def loadPremiseManifestProtoIO (root : System.FilePath) (manifestPath : String) :
    IO (Except String PremiseManifest) := do
  let fp :=
    let p := System.FilePath.mk manifestPath
    if p.isAbsolute then p else root / p
  match ← loadPremiseManifestRec root fp [] with
  | .error err => pure (.error err)
  | .ok (sharedObj, rulesArr) =>
      let merged := jsonDeepMerge sharedObj
        (Lean.Json.mkObj [("premiseRules", Lean.Json.arr rulesArr.toArray)])
      pure (materializePremiseManifestJsonE merged)

/-! ## 4. Deterministic Whole-Codebase File Scanner & Suite Evaluator -/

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

/-- Read a source file as UTF-8, falling back to lossless ASCII + `?` projection
for non-UTF-8 byte sequences (e.g. Latin-1 comments or binary test fixtures) so
whole-codebase scans never crash on real repositories. -/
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
`repoRoot`. Fails closed on any missing root path. -/
def runPremiseSuiteIO (repoRoot : System.FilePath) (rules : List PremiseRuleSpec) :
    IO (Except String PremiseSuiteReport) := do
  let mut results : List PremiseRuleResult := []
  for rule in rules do
    match ← readMatchedFilesForRule repoRoot rule with
    | .error err => return .error err
    | .ok snapshots =>
        results := results ++ [evalPremiseRuleOnFiles rule snapshots]
  pure (.ok { results := results })

/-! ## 5. Structured JSON Serialization (`lean-poo.premises.v1`) & Minimal CLI -/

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
  let canonicalRoot ←
    try
      IO.FS.realPath rootDir
    catch _ =>
      pure rootDir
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
  for rr in report.results do
    let status := if rr.passed then "PASS" else "FAIL"
    IO.println s!"[PREMISE {status}] {rr.rule.name} ({rr.rule.domain}, {rr.rule.kind.tag}, {rr.rule.tier.tag}): files={rr.filesScanned} violations={rr.violations.length}"
    if rr.filesScanned == 0 then
      IO.eprintln s!"  VACUOUS: {rr.rule.name}: matched 0 files (fail-closed)"
    for v in rr.violations do
      IO.eprintln s!"  {v.filePath}:{v.lineNumber}: [{v.ruleName}] {v.detail}"
  let ok := if manifest.strictAdvisory then report.allPassed else report.blockingPassed
  return if ok then 0 else 1

end LeanPoo.Verification
