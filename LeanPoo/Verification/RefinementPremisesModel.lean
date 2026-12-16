import LeanPoo.Verification.Feature
import LeanPoo.Verification.AdaptiveProfile
import LeanPoo.Verification.LockOrderModel
import LeanPoo.Verification.ContractClosureModel
import Lean.Data.Json

/-!
  Whole-Codebase Refinement Premise Verification Model
  (`LeanPoo.Verification.RefinementPremisesModel`).
  Pure, zero-IO, kernel-proved (`0 sorryAx`, `0 native_decide`) premise engine:
  1. `forbidPattern`: forbid a token/call outside an audited allowlist.
  2. `closedRegistry`: require 100% membership in a closed classified registry.
  3. `requireAllTokens`: verify required safety tokens per-file or `acrossFiles`.
  4. `forbidSequenceAfter`: forbid tokens within `windowLines` after a trigger.
-/

namespace LeanPoo.Verification

open LeanPoo.Functional.EmpiricalRefutation

/-! ## 1. Core Data Model -/

/-- Enforcement tier for a whole-codebase refinement premise rule. -/
inductive PremiseTier where
  | blocking
  | advisory
  deriving DecidableEq, Repr

/-- Canonical JSON tag for `PremiseTier`. -/
def PremiseTier.tag : PremiseTier → String
  | .blocking => "blocking"
  | .advisory => "advisory"

/-- Language-agnostic whole-codebase premise rule kinds. -/
inductive PremiseRuleKind where
  | forbidPattern (pattern : String) (allowlist : List String) (commentPrefixes : List String)
  | closedRegistry (extractPrefix : String) (stopChars : String) (registry : List (String × String)) (commentPrefixes : List String)
  | requireAllTokens (startMarker : String) (endMarker : String) (requiredTokens : List String) (acrossFiles : Bool := false)
  | forbidSequenceAfter (trigger : String) (resetTrigger : String) (forbiddenTokens : List String) (windowLines : Nat) (commentPrefixes : List String)
  | lockOrderDag (hierarchy : LockHierarchySpec)
  | callsiteMustGuard (spec : CallsiteGuardSpec)
  | assumeGuaranteeClosure (graph : AssumeGuaranteeGraphSpec)
  deriving DecidableEq, Repr

/-- Canonical tag for `PremiseRuleKind`. -/
def PremiseRuleKind.tag : PremiseRuleKind → String
  | .forbidPattern .. => "forbidPattern"
  | .closedRegistry .. => "closedRegistry"
  | .requireAllTokens .. => "requireAllTokens"
  | .forbidSequenceAfter .. => "forbidSequenceAfter"
  | .lockOrderDag .. => "lockOrderDag"
  | .callsiteMustGuard .. => "callsiteMustGuard"
  | .assumeGuaranteeClosure .. => "assumeGuaranteeClosure"

/-- Declarative specification of one whole-codebase refinement premise rule. -/
structure PremiseRuleSpec where
  name : String
  domain : String := "default"
  roots : List String
  suffixes : List String := []
  excludeSubstrings : List String := []
  tier : PremiseTier := .blocking
  kind : PremiseRuleKind
  deriving DecidableEq, Repr

/-- One concrete refinement-premise violation located at `filePath:lineNumber`. -/
structure PremiseViolation where
  ruleName : String
  filePath : String
  lineNumber : Nat
  detail : String
  deriving DecidableEq, Repr

/-- Evaluation outcome of one `PremiseRuleSpec` over matched files. -/
structure PremiseRuleResult where
  rule : PremiseRuleSpec
  filesScanned : Nat
  violations : List PremiseViolation
  deriving DecidableEq, Repr

/-- A premise rule passes iff it scanned at least one file (anti-vacuity:
misconfigured roots/suffixes cannot pass vacuously) AND recorded zero violations. -/
def PremiseRuleResult.passed (rr : PremiseRuleResult) : Bool :=
  decide (0 < rr.filesScanned) && rr.violations.isEmpty

/-- Full evaluation report across a suite of refinement premise rules. -/
structure PremiseSuiteReport where
  results : List PremiseRuleResult
  deriving DecidableEq, Repr

/-- Blocking-tier pass condition: at least one rule ran and EVERY blocking rule
passed soundly (non-zero files scanned, zero violations). -/
def PremiseSuiteReport.blockingPassed (r : PremiseSuiteReport) : Bool :=
  !r.results.isEmpty &&
  r.results.all fun rr =>
    match rr.rule.tier with
    | .blocking => rr.passed
    | .advisory => true

/-- Strict pass condition: at least one rule ran and EVERY rule (including
advisory rules) passed soundly. -/
def PremiseSuiteReport.allPassed (r : PremiseSuiteReport) : Bool :=
  !r.results.isEmpty && r.results.all PremiseRuleResult.passed

/-! ## 2. Pure String & Line Scanning Primitives -/

/-- Total, decidable substring containment check (`needle` must be non-empty). -/
def premiseHasSubstr (haystack needle : String) : Bool :=
  !needle.isEmpty && (haystack.splitOn needle).length > 1

/-- Check whether a line is a comment line under any configured prefix after
trimming leading ASCII whitespace. -/
def isCommentLine (commentPrefixes : List String) (line : String) : Bool :=
  let trimmed := line.trimAsciiStart.toString
  commentPrefixes.any fun p => !p.isEmpty && trimmed.startsWith p

/-- Split source text into 1-indexed `(lineNumber, lineText)` pairs. -/
def numberedLines (content : String) : List (Nat × String) :=
  let rec go (idx : Nat) : List String → List (Nat × String)
    | [] => []
    | l :: ls => (idx, l) :: go (idx + 1) ls
  go 1 (content.splitOn "\n")

/-- True iff relative file path matches a rule's `suffixes` and does not match
any `excludeSubstrings`. -/
def pathMatchesRuleFilter (rule : PremiseRuleSpec) (relPath : String) : Bool :=
  let suffixOk :=
    rule.suffixes.isEmpty || rule.suffixes.any (fun s => relPath.endsWith s)
  let excluded :=
    rule.excludeSubstrings.any (fun ex => premiseHasSubstr relPath ex)
  suffixOk && !excluded

/-- Take the leading prefix of `cs` before any character in `stopChars` or ASCII
whitespace. -/
def takeUntilStop (stopChars : List Char) : List Char → String
  | [] => ""
  | c :: cs =>
      if c == ' ' || c == '\t' || c == '\r' || c == '\n' || stopChars.contains c then
        ""
      else
        String.singleton c ++ takeUntilStop stopChars cs

/-- Extract every non-empty symbol immediately following `extractPrefix` in `line`
up to the first stop character or whitespace. -/
def extractSymbolsFromLine (extractPrefix stopChars line : String) : List String :=
  if extractPrefix.isEmpty then
    []
  else
    let stops := stopChars.toList
    match line.splitOn extractPrefix with
    | [] => []
    | _ :: tails =>
        tails.filterMap fun tail =>
          let sym := takeUntilStop stops tail.toList
          if sym.isEmpty then none else some sym

/-- Lookup a symbol in a closed `(symbol, classification)` registry. -/
def registryContains (registry : List (String × String)) (sym : String) : Bool :=
  registry.any fun kv => kv.1 == sym

/-! ## 3. Pure Evaluators for the 4 Universal Premise Rule Kinds -/

/-- Evaluate `forbidPattern` over numbered lines of one non-allowlisted file. -/
def forbidPatternLines (ruleName filePath pattern : String)
    (commentPrefixes : List String) : List (Nat × String) → List PremiseViolation
  | [] => []
  | (lineNo, line) :: rest =>
      let tail := forbidPatternLines ruleName filePath pattern commentPrefixes rest
      if !isCommentLine commentPrefixes line && premiseHasSubstr line pattern then
        { ruleName := ruleName
          filePath := filePath
          lineNumber := lineNo
          detail := s!"forbidden pattern '{pattern}' matched" } :: tail
      else
        tail

/-- Extract unregistered-symbol violations on one non-comment line. -/
def closedRegistryLineViolations (ruleName filePath extractPrefix stopChars : String)
    (registry : List (String × String)) (lineNo : Nat) (line : String) :
    List PremiseViolation :=
  (extractSymbolsFromLine extractPrefix stopChars line).filterMap fun sym =>
    if registryContains registry sym then none
    else some { ruleName := ruleName
                filePath := filePath
                lineNumber := lineNo
                detail := s!"unclassified symbol '{sym}' not in closed registry" }

/-- Evaluate `closedRegistry` over numbered lines of one file. -/
def closedRegistryLines (ruleName filePath extractPrefix stopChars : String)
    (registry : List (String × String)) (commentPrefixes : List String) :
    List (Nat × String) → List PremiseViolation
  | [] => []
  | (lineNo, line) :: rest =>
      let tail := closedRegistryLines ruleName filePath extractPrefix stopChars registry commentPrefixes rest
      if isCommentLine commentPrefixes line then
        tail
      else
        closedRegistryLineViolations ruleName filePath extractPrefix stopChars registry lineNo line ++ tail

/-- Extract the delimited text region of `content` bounded by `startMarker` and
optional `endMarker`. Returns `none` iff `startMarker` is non-empty and absent. -/
def extractDelimitedRegion (startMarker endMarker content : String) : Option String :=
  if startMarker.isEmpty then
    some content
  else
    match content.splitOn startMarker with
    | [] => none
    | [_] => none
    | _ :: afterStart :: rest =>
        let body := String.intercalate startMarker (afterStart :: rest)
        if endMarker.isEmpty then
          some body
        else
          match body.splitOn endMarker with
          | [] => some body
          | beforeEnd :: _ => some beforeEnd

/-- Check that every token in `requiredTokens` occurs inside `region`. -/
def checkRequiredTokens (ruleName filePath region : String) :
    List String → List PremiseViolation
  | [] => []
  | tok :: rest =>
      let tail := checkRequiredTokens ruleName filePath region rest
      if premiseHasSubstr region tok then
        tail
      else
        { ruleName := ruleName
          filePath := filePath
          lineNumber := 0
          detail := s!"missing required token '{tok}'" } :: tail

/-- Evaluate `requireAllTokens` over one file's content. -/
def evalRequireAllTokens (ruleName filePath startMarker endMarker : String)
    (requiredTokens : List String) (content : String) : List PremiseViolation :=
  match extractDelimitedRegion startMarker endMarker content with
  | none =>
      [{ ruleName := ruleName
         filePath := filePath
         lineNumber := 0
         detail := s!"start marker '{startMarker}' not found" }]
  | some region =>
      checkRequiredTokens ruleName filePath region requiredTokens

/-- Extract forbidden-token violations on one active line inside a trigger window. -/
def forbidSequenceLineHits (ruleName filePath trigger : String)
    (forbiddenTokens : List String) (windowLines lineNo : Nat) (line : String) :
    List PremiseViolation :=
  forbiddenTokens.filterMap fun tok =>
    if premiseHasSubstr line tok then
      some { ruleName := ruleName
             filePath := filePath
             lineNumber := lineNo
             detail := s!"forbidden token '{tok}' within {windowLines} lines after '{trigger}'" }
    else
      none

/-- Stateful line-window evaluator for `forbidSequenceAfter`:
while `rem > 0`, any non-comment line without `resetTrigger` is checked against
every `tok ∈ forbiddenTokens`; a line matching `trigger` (re)arms `rem := windowLines`. -/
def forbidSequenceAfterGo (ruleName filePath trigger resetTrigger : String)
    (forbiddenTokens : List String) (windowLines : Nat)
    (commentPrefixes : List String) (rem : Nat) :
    List (Nat × String) → List PremiseViolation
  | [] => []
  | (lineNo, line) :: rest =>
      if isCommentLine commentPrefixes line then
        forbidSequenceAfterGo ruleName filePath trigger resetTrigger
          forbiddenTokens windowLines commentPrefixes rem rest
      else
        let isReset := !resetTrigger.isEmpty && premiseHasSubstr line resetTrigger
        let active := decide (0 < rem) && !isReset
        let hits :=
          if active then
            forbidSequenceLineHits ruleName filePath trigger forbiddenTokens windowLines lineNo line
          else
            []
        let nextRem :=
          if premiseHasSubstr line trigger then windowLines
          else if active then rem - 1
          else 0
        hits ++ forbidSequenceAfterGo ruleName filePath trigger resetTrigger
          forbiddenTokens windowLines commentPrefixes nextRem rest

/-- Evaluate one `PremiseRuleSpec` against one `(relPath, content)` snapshot. -/
def evalPremiseRuleOnFile (rule : PremiseRuleSpec) (relPath content : String) :
    List PremiseViolation :=
  match rule.kind with
  | .forbidPattern pattern allowlist commentPrefixes =>
      if allowlist.contains relPath then
        []
      else
        forbidPatternLines rule.name relPath pattern commentPrefixes (numberedLines content)
  | .closedRegistry extractPrefix stopChars registry commentPrefixes =>
      closedRegistryLines rule.name relPath extractPrefix stopChars registry commentPrefixes
        (numberedLines content)
  | .requireAllTokens startMarker endMarker requiredTokens _ =>
      evalRequireAllTokens rule.name relPath startMarker endMarker requiredTokens content
  | .forbidSequenceAfter trigger resetTrigger forbiddenTokens windowLines commentPrefixes =>
      forbidSequenceAfterGo rule.name relPath trigger resetTrigger forbiddenTokens
        windowLines commentPrefixes 0 (numberedLines content)
  | .lockOrderDag spec =>
      (evalLockOrderOnFile spec relPath content).map fun f =>
        { ruleName := rule.name, filePath := f.filePath, lineNumber := f.lineNumber, detail := f.detail }
  | .callsiteMustGuard spec =>
      (evalCallsiteGuardOnText spec content).map fun (ln, detail) =>
        { ruleName := rule.name, filePath := relPath, lineNumber := ln, detail := detail }
  | .assumeGuaranteeClosure graph =>
      (scanProsePatternsOnText graph.prosePatterns content).map fun (ln, detail) =>
        { ruleName := rule.name, filePath := relPath, lineNumber := ln, detail := detail }

/-- Check that every token in `requiredTokens` occurs in AT LEAST ONE region
extracted across `files` (used by `requireAllTokens` with `"scope": "acrossFiles"`
to enforce domain code-binding `symbol_patterns` over multi-file `scan_files`). -/
def checkRequiredTokensAcrossRegions (ruleName : String) (fileCount : Nat)
    (regions : List String) : List String → List PremiseViolation
  | [] => []
  | tok :: rest =>
      let tail := checkRequiredTokensAcrossRegions ruleName fileCount regions rest
      if regions.any (fun r => premiseHasSubstr r tok) then
        tail
      else
        { ruleName := ruleName
          filePath := ruleName
          lineNumber := 0
          detail := s!"missing required token '{tok}' across {fileCount} scanned file(s)" } :: tail

/-- Evaluate one `PremiseRuleSpec` across a list of `(relPath, content)` snapshots
(filtering by `suffixes` and `excludeSubstrings`). -/
def evalPremiseRuleOnFiles (rule : PremiseRuleSpec) (files : List (String × String)) :
    PremiseRuleResult :=
  let matched := files.filter fun (p, _) => pathMatchesRuleFilter rule p
  let violations :=
    match rule.kind with
    | .requireAllTokens startMarker endMarker requiredTokens true =>
        let regions := matched.filterMap fun (_, c) =>
          extractDelimitedRegion startMarker endMarker c
        checkRequiredTokensAcrossRegions rule.name matched.length regions requiredTokens
    | _ =>
        matched.flatMap fun (p, content) => evalPremiseRuleOnFile rule p content
  { rule := rule
    filesScanned := matched.length
    violations := violations }

/-! ## 4. Bridge to `VerificationFeature` & `EmpiricalRefutation` -/

private def ruleResultToFindings (rr : PremiseRuleResult) : List VerificationFinding :=
  let vacuousFinding :=
    if rr.filesScanned == 0 then
      [{ featureName := "refinement-premises"
         severity := match rr.rule.tier with | .blocking => .critical | .advisory => .medium
         sourcePath := rr.rule.name
         summary := s!"premise rule '{rr.rule.name}' matched 0 files (vacuous check rejected)" }]
    else
      []
  let violFindings := rr.violations.map fun v =>
    { featureName := "refinement-premises"
      severity := match rr.rule.tier with | .blocking => .critical | .advisory => .medium
      sourcePath := s!"{v.filePath}:{v.lineNumber}"
      summary := s!"[{v.ruleName}] {v.detail}" }
  vacuousFinding ++ violFindings

/-- Convert a `PremiseSuiteReport` into a uniform `VerificationVerdict`
for the top-level `LeanPoo.Verification` campaign (blocking rules govern
`targetsFailed` and `findings`). -/
def PremiseSuiteReport.toVerdict (r : PremiseSuiteReport) : VerificationVerdict :=
  let blocking := r.results.filter fun rr => rr.rule.tier == .blocking
  let passedCnt := (blocking.filter PremiseRuleResult.passed).length
  let failedCnt := blocking.length - passedCnt
  let findings := blocking.flatMap ruleResultToFindings
  let probes := blocking.map fun rr =>
    { probeId := s!"premise:{rr.rule.name}"
      kind := .optimizationRefinement
      expectedRejection := false }
  { featureName := "refinement-premises"
    kind := .contractAudit
    targetsRun := blocking.length
    targetsPassed := passedCnt
    targetsFailed := failedCnt
    findings := findings
    attestedProbes := probes
    mutantsKilled := 0
    mutantsTotal := 0 }

/-- Project every blocking rule result into a `ProbeObservation` bound to
`targetDigest` for integration into `RefutationReceipt`. -/
def PremiseSuiteReport.toProbeObservations (targetDigest : String)
    (r : PremiseSuiteReport) : List ProbeObservation :=
  let blocking := r.results.filter fun rr => rr.rule.tier == .blocking
  blocking.map fun rr =>
    { probe :=
        { probeId := s!"premise:{rr.rule.name}"
          kind := .optimizationRefinement
          expectedRejection := false }
      executed := decide (0 < rr.filesScanned)
      targetDigestObserved := targetDigest
      observedRejected := !rr.passed }

instance : VerificationFeature PremiseSuiteReport where
  featureName := fun _ => "refinement-premises"
  featureKind := fun _ => .contractAudit
  toVerdict := PremiseSuiteReport.toVerdict

/-! ## 5. Fail-Closed Rule Selection Filters -/

/-- Declarative selection & execution policy inside a POO premise manifest or
AI agent overlay (zero CLI flag proliferation). -/
structure PremiseSelectSpec where
  rules : List String := []
  domains : List String := []
  deriving DecidableEq, Repr

/-- Materialized whole-codebase refinement premise manifest, fully configurable
via POO prototype composition (`extends`, `includes`, `ruleTemplates`,
`ruleOverrides`, `select`, `strictAdvisory`, `reportPath`). -/
structure PremiseManifest where
  rules : List PremiseRuleSpec
  select : PremiseSelectSpec := {}
  strictAdvisory : Bool := false
  reportPath? : Option String := none
  deriving DecidableEq, Repr

/-- Filter premise rules by optional declarative `select.rules` and
`select.domains` lists, failing closed on any unknown rule or domain name. -/
def selectPremiseRulesE (ruleFilters domainFilters : List String)
    (rules : List PremiseRuleSpec) : Except String (List PremiseRuleSpec) := do
  let byName ← selectTargetsByNames PremiseRuleSpec.name ruleFilters rules
  selectTargetsByDomains (fun r => [r.domain]) domainFilters byName

/-! ## 5b. Pure Fail-Closed JSON Decoders for `PremiseRuleSpec` -/

private def pReqStrE (obj : Lean.Json) (key ctx : String) : Except String String :=
  match obj.getObjVal? key with
  | .ok (.str s) =>
      if s.isEmpty then .error s!"{ctx}: field '{key}' must be non-empty" else .ok s
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON string"
  | .error _ => .error s!"{ctx}: missing required string field '{key}'"

private def pOptStrE (obj : Lean.Json) (key default ctx : String) : Except String String :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON string"

private def pStrArrE (obj : Lean.Json) (key ctx : String) (required : Bool)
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

private def pRegMapE (obj : Lean.Json) (key ctx : String) :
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
            let sym ← pReqStrE x "symbol" s!"{ctx}.{key}"
            let cls ← pReqStrE x "class" s!"{ctx}.{key}"
            out := out ++ [(sym, cls)]
        | _ => throw s!"{ctx}: '{key}' entries must be strings or symbol/class objects"
      pure out
  | .ok _ => .error s!"{ctx}: field '{key}' must be a JSON object or array"

/-- Decode one already-expanded `PremiseRuleSpec` JSON object fail-closed. -/
def parsePremiseRuleJsonE (obj : Lean.Json) (idx : Nat) : Except String PremiseRuleSpec := do
  let ctx := s!"premiseRules[{idx}]"
  let name ← pReqStrE obj "name" ctx
  let rctx := s!"premiseRule '{name}'"
  let domain ← pOptStrE obj "domain" "default" rctx
  let roots ← pStrArrE obj "roots" rctx true false
  let suffixes ← pStrArrE obj "suffixes" rctx false
  let excludes ← pStrArrE obj "excludeSubstrings" rctx false
  let tier ←
    match obj.getObjVal? "tier" with
    | .error _ => pure .blocking
    | .ok (.str "blocking") => pure .blocking
    | .ok (.str "advisory") => pure .advisory
    | .ok other => throw s!"{rctx}: invalid tier '{other.compress}' (expected 'blocking' or 'advisory')"
  let kindTag ← pReqStrE obj "kind" rctx
  let kind ←
    match kindTag with
    | "forbidPattern" =>
        let pat ← pReqStrE obj "pattern" rctx
        let allow ← pStrArrE obj "allowlist" rctx false
        let cmts ← pStrArrE obj "commentPrefixes" rctx false
        pure (.forbidPattern pat allow cmts)
    | "closedRegistry" =>
        let pref ← pReqStrE obj "extractPrefix" rctx
        let stops ← pOptStrE obj "stopChars" "()[]{};,\"'" rctx
        let reg ← pRegMapE obj "registry" rctx
        let cmts ← pStrArrE obj "commentPrefixes" rctx false
        pure (.closedRegistry pref stops reg cmts)
    | "requireAllTokens" =>
        let startM ← pOptStrE obj "startMarker" "" rctx
        let endM ← pOptStrE obj "endMarker" "" rctx
        let req ← pStrArrE obj "requiredTokens" rctx true false
        let scopeStr ← pOptStrE obj "scope" "perFile" rctx
        let across ←
          match scopeStr with
          | "perFile" => pure false
          | "acrossFiles" => pure true
          | other => throw s!"{rctx}: invalid 'scope' '{other}' (expected 'perFile' or 'acrossFiles')"
        pure (.requireAllTokens startM endM req across)
    | "forbidSequenceAfter" =>
        let trig ← pReqStrE obj "trigger" rctx
        let rst ← pOptStrE obj "resetTrigger" "" rctx
        let forb ← pStrArrE obj "forbiddenTokens" rctx true false
        let win ←
          match obj.getObjValAs? Nat "windowLines" with
          | .ok n =>
              if n == 0 then throw s!"{rctx}: 'windowLines' must be > 0" else pure n
          | .error _ => throw s!"{rctx}: missing or invalid positive integer 'windowLines'"
        let cmts ← pStrArrE obj "commentPrefixes" rctx false
        pure (.forbidSequenceAfter trig rst forb win cmts)
    | "lockOrderDag" => do
        let h ← parseLockHierarchySpecE obj rctx
        pure (.lockOrderDag h)
    | "callsiteMustGuard" => do
        let cs ← parseCallsiteGuardSpecE obj rctx
        pure (.callsiteMustGuard cs)
    | "assumeGuaranteeClosure" => do
        let ag ← parseAssumeGuaranteeGraphSpecE obj rctx
        pure (.assumeGuaranteeClosure ag)
    | other => throw s!"{rctx}: unknown premise rule kind '{other}'"
  pure { name := name, domain := domain, roots := roots, suffixes := suffixes,
         excludeSubstrings := excludes, tier := tier, kind := kind }

/-- Decode a list of expanded `PremiseRuleSpec` JSON objects, rejecting duplicate
rule names fail-closed. -/
def parsePremiseRuleListJsonE (items : List Lean.Json) : Except String (List PremiseRuleSpec) := do
  let mut parsed : List PremiseRuleSpec := []
  let mut seen : List String := []
  let mut idx : Nat := 0
  for obj in items do
    let rule ← parsePremiseRuleJsonE obj idx
    if seen.contains rule.name then
      throw s!"premise-manifest: duplicate premise rule name '{rule.name}'"
    seen := rule.name :: seen
    parsed := parsed ++ [rule]
    idx := idx + 1
  pure parsed

/-! ## 6. Kernel-Proved Soundness & Anti-Vacuity Theorems (`0 sorryAx`, `0 native_decide`) -/

/-- Anti-vacuity theorem: a rule that scans 0 files cannot pass. -/
theorem premiseRuleResult_rejects_zero_files (rr : PremiseRuleResult)
    (hZero : rr.filesScanned = 0) :
    rr.passed = false := by
  simp [PremiseRuleResult.passed, hZero]

/-- Soundness theorem: any recorded violation forces `PremiseRuleResult.passed = false`. -/
theorem premiseRuleResult_rejects_violation (rr : PremiseRuleResult)
    (v : PremiseViolation) (hMem : v ∈ rr.violations) :
    rr.passed = false := by
  have hNe : rr.violations.isEmpty = false := by
    cases h : rr.violations with
    | nil => simp [h] at hMem
    | cons _ _ => rfl
  simp [PremiseRuleResult.passed, hNe]

/-- `forbidPatternLines` soundness: any non-comment line matching `pattern`
produces a non-empty violation list. -/
theorem forbidPatternLines_rejects_hit (ruleName filePath pattern : String)
    (commentPrefixes : List String) (lines : List (Nat × String))
    (lineNo : Nat) (line : String)
    (hMem : (lineNo, line) ∈ lines)
    (hNotComment : isCommentLine commentPrefixes line = false)
    (hMatch : premiseHasSubstr line pattern = true) :
    (forbidPatternLines ruleName filePath pattern commentPrefixes lines).isEmpty = false := by
  induction lines with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hd with ⟨n, l⟩
      unfold forbidPatternLines
      simp only [List.mem_cons] at hMem
      rcases hMem with hEq | hTail
      · cases hEq
        simp [hNotComment, hMatch]
      · have hIh := ih hTail
        by_cases hCond : !isCommentLine commentPrefixes l && premiseHasSubstr l pattern
        · simp [hCond]
        · simp [hCond, hIh]

private theorem append_isEmpty_false_of_left {α : Type} (xs ys : List α)
    (h : xs.isEmpty = false) : (xs ++ ys).isEmpty = false := by
  cases xs with
  | nil => cases h
  | cons _ _ => rfl

private theorem append_isEmpty_false_of_right {α : Type} (xs ys : List α)
    (h : ys.isEmpty = false) : (xs ++ ys).isEmpty = false := by
  cases xs with
  | nil => simpa using h
  | cons _ _ => rfl

/-- `closedRegistryLines` soundness: any symbol extracted from a non-comment line
that is absent from `registry` produces a non-empty violation list. -/
theorem closedRegistryLines_rejects_unclassified (ruleName filePath extractPrefix stopChars : String)
    (registry : List (String × String)) (commentPrefixes : List String)
    (lines : List (Nat × String)) (lineNo : Nat) (line sym : String)
    (hMem : (lineNo, line) ∈ lines)
    (hNotComment : isCommentLine commentPrefixes line = false)
    (hSym : sym ∈ extractSymbolsFromLine extractPrefix stopChars line)
    (hUnreg : registryContains registry sym = false) :
    (closedRegistryLines ruleName filePath extractPrefix stopChars registry commentPrefixes lines).isEmpty = false := by
  induction lines with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hd with ⟨n, l⟩
      unfold closedRegistryLines
      simp only [List.mem_cons] at hMem
      rcases hMem with hEq | hTail
      · cases hEq
        simp only [hNotComment, Bool.false_eq_true, ↓reduceIte]
        have hBadMem :
            ({ ruleName := ruleName
               filePath := filePath
               lineNumber := lineNo
               detail := s!"unclassified symbol '{sym}' not in closed registry" } : PremiseViolation) ∈
              closedRegistryLineViolations ruleName filePath extractPrefix stopChars registry lineNo line := by
          unfold closedRegistryLineViolations
          rw [List.mem_filterMap]
          exact ⟨sym, hSym, by simp [hUnreg]⟩
        have hLeft : (closedRegistryLineViolations ruleName filePath extractPrefix stopChars registry lineNo line).isEmpty = false := by
          cases hB : closedRegistryLineViolations ruleName filePath extractPrefix stopChars registry lineNo line with
          | nil => rw [hB] at hBadMem; cases hBadMem
          | cons _ _ => rfl
        exact append_isEmpty_false_of_left _ _ hLeft
      · have hIh := ih hTail
        by_cases hC : isCommentLine commentPrefixes l
        · simp [hC, hIh]
        · simp only [hC, Bool.false_eq_true, ↓reduceIte]
          exact append_isEmpty_false_of_right _ _ hIh

/-- `checkRequiredTokens` soundness: any required token missing from `region`
produces a non-empty violation list. -/
theorem requireAllTokens_rejects_missing (ruleName filePath region : String)
    (requiredTokens : List String) (tok : String)
    (hMem : tok ∈ requiredTokens)
    (hMiss : premiseHasSubstr region tok = false) :
    (checkRequiredTokens ruleName filePath region requiredTokens).isEmpty = false := by
  induction requiredTokens with
  | nil => cases hMem
  | cons hd tl ih =>
      unfold checkRequiredTokens
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTail
      · simp [hMiss]
      · have hIh := ih hTail
        by_cases hHas : premiseHasSubstr region hd
        · simp [hHas, hIh]
        · simp [hHas]

/-- `forbidSequenceAfterGo` soundness: when the window is armed (`0 < rem`) and
the next non-comment line is not a reset and contains a forbidden token, a
violation is emitted immediately. -/
theorem forbidSequenceAfter_rejects_window_hit (ruleName filePath trigger resetTrigger : String)
    (forbiddenTokens : List String) (windowLines : Nat)
    (commentPrefixes : List String) (rem lineNo : Nat) (line tok : String)
    (rest : List (Nat × String))
    (hArmed : 0 < rem)
    (hNotComment : isCommentLine commentPrefixes line = false)
    (hNoReset : (!resetTrigger.isEmpty && premiseHasSubstr line resetTrigger) = false)
    (hTok : tok ∈ forbiddenTokens)
    (hHit : premiseHasSubstr line tok = true) :
    (forbidSequenceAfterGo ruleName filePath trigger resetTrigger forbiddenTokens
      windowLines commentPrefixes rem ((lineNo, line) :: rest)).isEmpty = false := by
  unfold forbidSequenceAfterGo
  simp only [hNotComment, Bool.false_eq_true, ↓reduceIte, hNoReset, Bool.not_false,
    decide_eq_true hArmed, Bool.and_true]
  have hHitMem :
      ({ ruleName := ruleName
         filePath := filePath
         lineNumber := lineNo
         detail := s!"forbidden token '{tok}' within {windowLines} lines after '{trigger}'" } : PremiseViolation) ∈
        forbidSequenceLineHits ruleName filePath trigger forbiddenTokens windowLines lineNo line := by
    unfold forbidSequenceLineHits
    rw [List.mem_filterMap]
    exact ⟨tok, hTok, by simp [hHit]⟩
  have hLeft : (forbidSequenceLineHits ruleName filePath trigger forbiddenTokens windowLines lineNo line).isEmpty = false := by
    cases hH : forbidSequenceLineHits ruleName filePath trigger forbiddenTokens windowLines lineNo line with
    | nil => rw [hH] at hHitMem; cases hHitMem
    | cons _ _ => rfl
  exact append_isEmpty_false_of_left _ _ hLeft

/-- Compositional suite soundness: any blocking rule with a violation (or zero
files scanned) forces `PremiseSuiteReport.blockingPassed = false`. -/
theorem premiseSuite_blocking_rejects_any_violation (r : PremiseSuiteReport)
    (rr : PremiseRuleResult) (hMem : rr ∈ r.results)
    (hBlocking : rr.rule.tier = .blocking)
    (hFail : rr.passed = false) :
    r.blockingPassed = false := by
  unfold PremiseSuiteReport.blockingPassed
  have hAllFalse :
      (r.results.all fun x =>
        match x.rule.tier with | .blocking => x.passed | .advisory => true) = false := by
    rw [List.all_eq_false]
    exact ⟨rr, hMem, by simp [hBlocking, hFail]⟩
  simp [hAllFalse]

/-- Bridge soundness: any blocking rule failure (violation or 0 files scanned)
forces `(VerificationFeature.toVerdict r).soundPassed = false`. -/
theorem premiseSuite_verdict_rejects_blocking_failure (r : PremiseSuiteReport)
    (rr : PremiseRuleResult) (hMem : rr ∈ r.results)
    (hBlocking : rr.rule.tier = .blocking)
    (hFail : rr.passed = false) :
    (VerificationFeature.toVerdict r).soundPassed = false := by
  have hInBlock : rr ∈ r.results.filter (fun x => x.rule.tier == .blocking) := by
    rw [List.mem_filter]
    exact ⟨hMem, by simp [hBlocking]⟩
  have hFindingNonEmpty : (ruleResultToFindings rr).isEmpty = false := by
    unfold PremiseRuleResult.passed at hFail
    unfold ruleResultToFindings
    cases hZero : rr.filesScanned == 0 with
    | true => simp
    | false =>
        have hPos : 0 < rr.filesScanned := by
          have hNe : rr.filesScanned ≠ 0 := by
            intro hZ; rw [hZ] at hZero; cases hZero
          exact Nat.pos_of_ne_zero hNe
        simp [hPos] at hFail
        cases hV : rr.violations with
        | nil => rw [hV] at hFail; exact absurd rfl hFail
        | cons _ _ => simp
  cases hF : ruleResultToFindings rr with
  | nil => rw [hF] at hFindingNonEmpty; cases hFindingNonEmpty
  | cons f fs =>
      have hFMem : f ∈ (VerificationFeature.toVerdict r).findings := by
        change f ∈ (r.results.filter (fun x => x.rule.tier == .blocking)).flatMap ruleResultToFindings
        rw [List.mem_flatMap]
        exact ⟨rr, hInBlock, by rw [hF]; simp⟩
      exact verificationVerdict_rejects_finding (VerificationFeature.toVerdict r) f hFMem

/-- Fail-closed rule filtering: requesting an unknown `--rule` name always fails. -/
theorem selectPremiseRulesE_rejects_unknown_name (ruleFilters domainFilters : List String)
    (rules : List PremiseRuleSpec) (f : String)
    (hF : f ∈ ruleFilters)
    (hNotKnown : (rules.map PremiseRuleSpec.name).contains f = false) :
    (selectPremiseRulesE ruleFilters domainFilters rules).isOk = false := by
  unfold selectPremiseRulesE
  have hSel := selectTargetsByNames_rejects_unknown PremiseRuleSpec.name ruleFilters rules f hF hNotKnown
  cases h : selectTargetsByNames PremiseRuleSpec.name ruleFilters rules with
  | ok _ => rw [h] at hSel; cases hSel
  | error _ => rfl

/-- Across-files symbol-binding soundness: any required token absent from all
extracted regions produces a non-empty violation list. -/
theorem checkRequiredTokensAcrossRegions_rejects_missing (ruleName : String)
    (fileCount : Nat) (regions requiredTokens : List String) (tok : String)
    (hMem : tok ∈ requiredTokens)
    (hAbsent : regions.any (fun r => premiseHasSubstr r tok) = false) :
    (checkRequiredTokensAcrossRegions ruleName fileCount regions requiredTokens).isEmpty = false := by
  induction requiredTokens with
  | nil => cases hMem
  | cons hd tl ih =>
      unfold checkRequiredTokensAcrossRegions
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTail
      · simp [hAbsent]
      · cases regions.any (fun r => premiseHasSubstr r hd) with
        | true => exact ih hTail
        | false => rfl

end LeanPoo.Verification
