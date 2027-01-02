import Lean.Data.Json
import LeanPoo.Quint.Spec

/-!
  Official Quint Typed & Effect-Checked JSON IR Parser, Static Business-Logic
  Effect Auditor, and Complexity Profiler (`LeanPoo.Quint.Ir`).

  Consumes the canonical JSON IR emitted directly by Quint's own compiler
  (`quint parse --out=<ir.json>` and `quint typecheck --out=<ir.json>`),
  eliminating brittle lexical/regex heuristics:
  1. **Structured AST (`QntIrExpr`, `QntIrDecl`, `QntIrModule`, `QntIrDocument`)**:
     Faithfully decodes Quint IR `name`, `int`, `bool`, `str`, `app`, `lambda`,
     and `let` nodes together with declaration qualifiers (`action`, `val`,
     `pureval`, `def`, `puredef`, `temporal`, `run`) and official `effects`
     (`read`, `update`, `temporal`).
  2. **Frame-Aware True Mutation & Guard-Read Analysis**:
     Quint's effect system marks frame conditions (`auth' = auth`) as both a
     read and an update. By inspecting `app "assign" [.name lhs, rhs]` in the
     parsed `QntIrExpr`, `trueMutatedVars` filters out trivial identity frames
     (`v' = v`) and `guardReadVars` isolates genuine guard/RHS reads—unlocking
     high-precision static business-logic vulnerability detection BEFORE running
     any solver.
  3. **Static Business-Logic Effect Auditor (`auditIrModule`)**:
     - `uncheckedSensitiveMutation`: action mutates a sensitive state variable
       without reading any required guard variable (e.g. missing `auth`/`cap`).
     - `crossBoundaryMutation`: action belonging to one tenant/namespace mutates
       variables belonging to another boundary.
     - `uncoveredMutation`: mutated state variable is read by zero invariants.
  4. **IR Complexity Feature Extraction (`extractIrFeatures`)**:
     Surfaces nonlinear arithmetic (`imul`/`idiv`/`imod`), nondeterminism
     (`oneOf`), quantifiers (`forall`/`exists`), and state-variable counts so
     AI agents and `LeanPoo.Business.Strategy` can dynamically choose optimal
     JSON-POO verification backends (`sim`, `tlc`, `apalache`).

  Every core soundness theorem is kernel-checked (`0 sorryAx`, `0 native_decide`).
-/

namespace LeanPoo.Quint.Ir

/-! ## 1. Official Quint IR AST & Effect Data Structures -/

/-- Structured Quint IR expression node matching `quint typecheck --out`. -/
inductive QntIrExpr where
  | name (id : Nat) (ident : String)
  | intLit (id : Nat) (val : Int)
  | boolLit (id : Nat) (val : Bool)
  | strLit (id : Nat) (val : String)
  | app (id : Nat) (opcode : String) (args : List QntIrExpr)
  | lambda (id : Nat) (params : List String) (qualifier : String) (body : QntIrExpr)
  | letIn (id : Nat) (defName : String) (rhs : QntIrExpr) (body : QntIrExpr)
  | unknown (id : Nat) (kind : String)
  deriving BEq, Repr, Inhabited

/-- Concrete state-variable effect summary decoded from Quint's `effects` table. -/
structure QntIrEffectSummary where
  reads : List String := []
  updates : List String := []
  temporals : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- Top-level declaration inside a Quint IR module. -/
inductive QntIrDecl where
  | varDecl (id : Nat) (name : String) (typeKind : String)
  | constDecl (id : Nat) (name : String) (typeKind : String)
  | typedefDecl (id : Nat) (name : String)
  | defDecl (id : Nat) (name : String) (qualifier : String)
      (expr : QntIrExpr) (effect : QntIrEffectSummary)
  | importDecl (id : Nat) (protoName : String) (fromSource : String)
  | otherDecl (id : Nat) (kind : String) (name : String)
  deriving BEq, Repr

/-- One parsed module from a Quint JSON IR document. -/
structure QntIrModule where
  id : Nat
  name : String
  declarations : List QntIrDecl
  deriving BEq, Repr

/-- Complete parsed Quint JSON IR document (`parse` or `typechecking` stage). -/
structure QntIrDocument where
  stage : String
  modules : List QntIrModule
  errorCount : Nat := 0
  warningCount : Nat := 0
  deriving BEq, Repr

/-! ## 2. Pure JSON Decoders for Quint 0.33+ IR -/

private def dedupStrings (xs : List String) : List String :=
  xs.foldl (fun acc x => if x.isEmpty || acc.contains x then acc else acc ++ [x]) []

private def jsonNatD (j : Lean.Json) (field : String) (fallback : Nat := 0) : Nat :=
  match j.getObjVal? field with
  | .ok (.num n) =>
      if n.exponent == 0 && n.mantissa >= 0 then n.mantissa.toNat else fallback
  | _ => fallback

private def jsonIntD (j : Lean.Json) (field : String) (fallback : Int := 0) : Int :=
  match j.getObjVal? field with
  | .ok (.num n) =>
      if n.exponent == 0 then n.mantissa else fallback
  | .ok (.str s) => s.toInt?.getD fallback
  | _ => fallback

private def jsonStrD (j : Lean.Json) (field : String) (fallback : String := "") : String :=
  match j.getObjVal? field with
  | .ok (.str s) => s
  | _ => fallback

private def jsonBoolD (j : Lean.Json) (field : String) (fallback : Bool := false) : Bool :=
  match j.getObjVal? field with
  | .ok (.bool b) => b
  | _ => fallback

private def jsonArrD (j : Lean.Json) (field : String) : List Lean.Json :=
  match j.getObjVal? field with
  | .ok (.arr xs) => xs.toList
  | _ => []

/-- Collect all concrete state variable names inside a Quint IR `entity` object
(handling both `kind = "concrete"` and `kind = "union"`). -/
partial def extractEntityVars (entity : Lean.Json) : List String :=
  match jsonStrD entity "kind" with
  | "concrete" =>
      (jsonArrD entity "stateVariables").filterMap fun sv =>
        let nm := jsonStrD sv "name"
        if nm.isEmpty then none else some nm
  | "union" =>
      dedupStrings ((jsonArrD entity "entities").foldl
        (fun acc sub => acc ++ extractEntityVars sub) [])
  | _ => []

/-- Recursively decode a Quint IR `effect` object (handling `concrete` and `arrow`). -/
partial def parseEffectNode (eff : Lean.Json) : QntIrEffectSummary :=
  match jsonStrD eff "kind" with
  | "concrete" =>
      (jsonArrD eff "components").foldl (fun acc comp =>
        let kind := jsonStrD comp "kind"
        let vars :=
          match comp.getObjVal? "entity" with
          | .ok ent => extractEntityVars ent
          | .error _ => []
        if kind == "read" then
          { acc with reads := dedupStrings (acc.reads ++ vars) }
        else if kind == "update" then
          { acc with updates := dedupStrings (acc.updates ++ vars) }
        else if kind == "temporal" then
          { acc with temporals := dedupStrings (acc.temporals ++ vars) }
        else acc) {}
  | "arrow" =>
      let paramsSum := (jsonArrD eff "params").foldl (fun acc p =>
        let sub := parseEffectNode p
        { reads := dedupStrings (acc.reads ++ sub.reads)
          updates := dedupStrings (acc.updates ++ sub.updates)
          temporals := dedupStrings (acc.temporals ++ sub.temporals) }) ({} : QntIrEffectSummary)
      let resSum :=
        match eff.getObjVal? "result" with
        | .ok r => parseEffectNode r
        | .error _ => {}
      { reads := dedupStrings (paramsSum.reads ++ resSum.reads)
        updates := dedupStrings (paramsSum.updates ++ resSum.updates)
        temporals := dedupStrings (paramsSum.temporals ++ resSum.temporals) }
  | _ => {}

/-- Look up the decoded `QntIrEffectSummary` for AST node `id` inside top-level `effects`. -/
def lookupEffectById (effectsObj : Lean.Json) (id : Nat) : QntIrEffectSummary :=
  match effectsObj.getObjVal? (toString id) with
  | .ok entry =>
      match entry.getObjVal? "effect" with
      | .ok eff => parseEffectNode eff
      | .error _ => {}
  | .error _ => {}

/-- Decode a Quint IR expression JSON node into `QntIrExpr`. -/
partial def parseIrExpr (j : Lean.Json) : QntIrExpr :=
  let id := jsonNatD j "id"
  match jsonStrD j "kind" with
  | "name" => .name id (jsonStrD j "name")
  | "int" => .intLit id (jsonIntD j "value")
  | "bool" => .boolLit id (jsonBoolD j "value")
  | "str" => .strLit id (jsonStrD j "value")
  | "app" =>
      let op := jsonStrD j "opcode"
      let args := (jsonArrD j "args").map parseIrExpr
      .app id op args
  | "lambda" =>
      let params := (jsonArrD j "params").map (fun p => jsonStrD p "name")
      let qual := jsonStrD j "qualifier"
      let body :=
        match j.getObjVal? "expr" with
        | .ok e => parseIrExpr e
        | .error _ => .unknown 0 "missing-lambda-body"
      .lambda id params qual body
  | "let" =>
      let (dName, dRhs) :=
        match j.getObjVal? "opdef" with
        | .ok od =>
            let nm := jsonStrD od "name"
            let rhs :=
              match od.getObjVal? "expr" with
              | .ok e => parseIrExpr e
              | .error _ => .unknown 0 "missing-let-rhs"
            (nm, rhs)
        | .error _ => ("", .unknown 0 "missing-opdef")
      let body :=
        match j.getObjVal? "expr" with
        | .ok e => parseIrExpr e
        | .error _ => .unknown 0 "missing-let-body"
      .letIn id dName dRhs body
  | other => .unknown id other

private def parseIrDecl (effectsObj : Lean.Json) (j : Lean.Json) : QntIrDecl :=
  let id := jsonNatD j "id"
  let kind := jsonStrD j "kind"
  let name := jsonStrD j "name"
  match kind with
  | "var" =>
      let tyKind :=
        match j.getObjVal? "typeAnnotation" with
        | .ok t => jsonStrD t "kind" "unknown"
        | .error _ => "unknown"
      .varDecl id name tyKind
  | "const" =>
      let tyKind :=
        match j.getObjVal? "typeAnnotation" with
        | .ok t => jsonStrD t "kind" "unknown"
        | .error _ => "unknown"
      .constDecl id name tyKind
  | "typedef" => .typedefDecl id name
  | "def" =>
      let qual := jsonStrD j "qualifier"
      let expr :=
        match j.getObjVal? "expr" with
        | .ok e => parseIrExpr e
        | .error _ => .unknown 0 "missing-def-expr"
      let eff := lookupEffectById effectsObj id
      .defDecl id name qual expr eff
  | "import" =>
      .importDecl id (jsonStrD j "protoName") (jsonStrD j "fromSource")
  | _ => .otherDecl id kind name

private def parseIrModule (effectsObj : Lean.Json) (j : Lean.Json) : Except String QntIrModule := do
  let name := jsonStrD j "name"
  if name.isEmpty then
    throw "quint-ir: module missing 'name'"
  let id := jsonNatD j "id"
  let decls := (jsonArrD j "declarations").map (parseIrDecl effectsObj)
  pure { id := id, name := name, declarations := decls }

/-- Parse a `Lean.Json` payload produced by `quint parse --out` or
`quint typecheck --out` into a strongly typed `QntIrDocument`. -/
def parseQuintIrJsonE (j : Lean.Json) : Except String QntIrDocument := do
  let stage := jsonStrD j "stage"
  if stage.isEmpty then
    throw "quint-ir: missing top-level 'stage' field"
  let effectsObj :=
    match j.getObjVal? "effects" with
    | .ok obj => obj
    | .error _ => Lean.Json.mkObj []
  let rawMods := jsonArrD j "modules"
  if rawMods.isEmpty then
    throw "quint-ir: document contains no 'modules'"
  let mods ← rawMods.mapM (parseIrModule effectsObj)
  let errs := (jsonArrD j "errors").length
  let warns := (jsonArrD j "warnings").length
  pure { stage := stage, modules := mods, errorCount := errs, warningCount := warns }

/-- Parse a raw JSON string produced by `quint typecheck --out` into `QntIrDocument`. -/
def parseQuintIrE (rawJson : String) : Except String QntIrDocument := do
  let j ← Lean.Json.parse rawJson
  parseQuintIrJsonE j

instance : Lean.FromJson QntIrDocument where
  fromJson? := parseQuintIrJsonE

/-! ## 3. Frame-Aware AST Mutation, Guard-Read & Opcode Analysis -/

/-- True iff `e` is a trivial identity frame assignment `v' = v`. -/
def QntIrExpr.isIdentityFrame : QntIrExpr → Bool
  | .app _ "assign" [.name _ lhs, .name _ rhs] => lhs == rhs
  | _ => false

private def assignMutatedVars? (op : String) (args : List QntIrExpr) : Option (List String) :=
  if op == "assign" then
    match args with
    | [.name _ lhs, .name _ r] => some (if lhs == r then [] else [lhs])
    | [.name _ lhs, _] => some [lhs]
    | _ => none
  else none

/-- Extract all genuinely mutated state variables (`lhs' = rhs` where `rhs ≠ lhs`),
ignoring trivial Quint frame conditions `v' = v`. -/
def QntIrExpr.trueMutatedVars : QntIrExpr → List String
  | .app _ op args =>
      match assignMutatedVars? op args with
      | some xs => xs
      | none => dedupStrings (args.foldl (fun acc a => acc ++ a.trueMutatedVars) [])
  | .lambda _ _ _ body => body.trueMutatedVars
  | .letIn _ _ rhs body => dedupStrings (rhs.trueMutatedVars ++ body.trueMutatedVars)
  | _ => []

/-- Collect all identifier references in an expression excluding `bound` locals. -/
def QntIrExpr.freeNames (bound : List String := []) : QntIrExpr → List String
  | .name _ ident => if bound.contains ident then [] else [ident]
  | .app _ _ args => dedupStrings (args.foldl (fun acc a => acc ++ a.freeNames bound) [])
  | .lambda _ params _ body => body.freeNames (bound ++ params)
  | .letIn _ dName rhs body =>
      dedupStrings (rhs.freeNames bound ++ body.freeNames (dName :: bound))
  | _ => []

private def assignGuardReadVars? (bound : List String) (op : String)
    (args : List QntIrExpr) : Option (List String) :=
  if op == "assign" then
    match args with
    | [.name _ lhs, .name _ r] =>
        some (if lhs == r then [] else if bound.contains r then [] else [r])
    | [.name _ _, rhs] => some (rhs.freeNames bound)
    | _ => none
  else none

/-- Collect all variables read inside genuine guards and non-frame expressions,
strictly ignoring trivial identity frames `v' = v` (which Quint's effect checker
otherwise conflates with real reads). -/
def QntIrExpr.guardReadVars (bound : List String := []) : QntIrExpr → List String
  | .app _ op args =>
      match assignGuardReadVars? bound op args with
      | some xs => xs
      | none => dedupStrings (args.foldl (fun acc a => acc ++ a.guardReadVars bound) [])
  | .lambda _ params _ body => body.guardReadVars (bound ++ params)
  | .letIn _ dName rhs body =>
      dedupStrings (rhs.guardReadVars bound ++ body.guardReadVars (dName :: bound))
  | .name _ ident => if bound.contains ident then [] else [ident]
  | _ => []

/-- Collect all Quint IR opcodes appearing in an expression tree. -/
def QntIrExpr.opcodes : QntIrExpr → List String
  | .app _ op args =>
      dedupStrings (op :: args.foldl (fun acc a => acc ++ a.opcodes) [])
  | .lambda _ _ _ body => body.opcodes
  | .letIn _ _ rhs body => dedupStrings (rhs.opcodes ++ body.opcodes)
  | _ => []

/-! ## 4. Static Business-Logic Effect Auditor & Complexity Profiler -/

/-- State variable names declared in a `QntIrModule`. -/
def QntIrModule.stateVarNames (m : QntIrModule) : List String :=
  m.declarations.filterMap fun
    | .varDecl _ nm _ => some nm
    | _ => none

/-- Action declarations (`qualifier == "action"`) in a `QntIrModule`. -/
def QntIrModule.actions (m : QntIrModule) : List (String × QntIrExpr × QntIrEffectSummary) :=
  m.declarations.filterMap fun
    | .defDecl _ nm qual expr eff =>
        if qual == "action" then some (nm, expr, eff) else none
    | _ => none

/-- State-reading `val` declarations (safety invariant candidates) in a `QntIrModule`. -/
def QntIrModule.vals (m : QntIrModule) : List (String × QntIrExpr × QntIrEffectSummary) :=
  m.declarations.filterMap fun
    | .defDecl _ nm qual expr eff =>
        if qual == "val" then some (nm, expr, eff) else none
    | _ => none

set_option genSizeOf false in
set_option genInjectivity false in
/-- Per-action frame-aware read/write summary extracted from official Quint IR. -/
structure ActionEffectProfile where
  actionName : String
  trueMutatedVars : List String
  guardReadVars : List String
  effectReads : List String
  effectUpdates : List String
  opcodes : List String
  deriving BEq, Repr

/-- Build frame-aware `ActionEffectProfile`s for every action in `m`. -/
def QntIrModule.actionEffectProfiles (m : QntIrModule) : List ActionEffectProfile :=
  let stateVars := m.stateVarNames
  m.actions.map fun (nm, expr, eff) =>
    let rawMut := expr.trueMutatedVars
    let rawGuard := expr.guardReadVars []
    { actionName := nm
      trueMutatedVars := rawMut.filter stateVars.contains
      guardReadVars := rawGuard.filter stateVars.contains
      effectReads := eff.reads
      effectUpdates := eff.updates
      opcodes := expr.opcodes }

set_option genSizeOf false in
set_option genInjectivity false in
/-- Declarative business-logic static IR audit rules checked BEFORE any solver runs. -/
structure IrAuditPolicy where
  /-- Pairs `(sensitiveVar, requiredAnyOfGuardVars)`: every non-`init`/`step`
  action that truly mutates `sensitiveVar` MUST read at least one variable from
  `requiredAnyOfGuardVars` in its guard/RHS expressions. -/
  sensitiveGuards : List (String × List String) := []
  /-- Pairs `(actionPrefix, forbiddenTargetVars)`: any action whose name starts
  with `actionPrefix` MUST NEVER truly mutate any variable in `forbiddenTargetVars`
  (cross-tenant / cross-namespace non-interference check). -/
  boundaryRules : List (String × List String) := []
  /-- Require every truly mutated state variable to be read by at least one `val`
  invariant declaration. -/
  requireInvariantCoverage : Bool := true
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Structured static finding emitted by `auditIrModule`. -/
inductive IrAuditFinding where
  | uncheckedSensitiveMutation (actionName targetVar : String) (requiredGuards : List String)
  | crossBoundaryMutation (actionName forbiddenVar : String)
  | uncoveredMutation (varName : String)
  deriving BEq, Repr

instance : Lean.ToJson IrAuditFinding where
  toJson
    | .uncheckedSensitiveMutation act target req =>
        Lean.Json.mkObj
          [ ("kind", .str "unchecked-sensitive-mutation"),
            ("action", .str act),
            ("targetVar", .str target),
            ("requiredGuards", Lean.toJson req) ]
    | .crossBoundaryMutation act fv =>
        Lean.Json.mkObj
          [ ("kind", .str "cross-boundary-mutation"),
            ("action", .str act),
            ("forbiddenVar", .str fv) ]
    | .uncoveredMutation v =>
        Lean.Json.mkObj
          [ ("kind", .str "uncovered-mutation"),
            ("varName", .str v) ]

private def parseStrListMapJsonE (j : Lean.Json) (field : String) :
    Except String (List (String × List String)) := do
  match j.getObjVal? field with
  | .error _ => pure []
  | .ok (.obj m) =>
      m.toList.mapM fun (k, v) => do
        let strs : List String ← Lean.fromJson? v
        pure (k, strs)
  | .ok _ => .error s!"audit-policy.{field}: expected JSON object mapping name -> string[]"

instance : Lean.FromJson IrAuditPolicy where
  fromJson? j := do
    match j with
    | .null => pure {}
    | _ =>
        let sens ← parseStrListMapJsonE j "sensitiveGuards"
        let bnd ← parseStrListMapJsonE j "boundaryRules"
        let reqCov :=
          match j.getObjVal? "requireInvariantCoverage" with
          | .ok (.bool b) => b
          | _ => true
        pure { sensitiveGuards := sens, boundaryRules := bnd, requireInvariantCoverage := reqCov }

private def selectDomainActions (profiles : List ActionEffectProfile) : List ActionEffectProfile :=
  let nonDriver := profiles.filter fun p => p.actionName != "init" && p.actionName != "step"
  if nonDriver.isEmpty then profiles.filter fun p => p.actionName != "init"
  else nonDriver

/-- Execute static business-logic effect auditing on a parsed Quint IR module. -/
def auditIrModule (policy : IrAuditPolicy) (m : QntIrModule) : List IrAuditFinding :=
  let profiles := m.actionEffectProfiles
  let domainActions := selectDomainActions profiles
  let unchecked : List IrAuditFinding :=
    domainActions.foldl (fun acc p =>
      policy.sensitiveGuards.foldl (fun acc2 (targetVar, reqGuards) =>
        if p.trueMutatedVars.contains targetVar &&
           !(reqGuards.any fun g => p.guardReadVars.contains g) then
          acc2 ++ [.uncheckedSensitiveMutation p.actionName targetVar reqGuards]
        else acc2) acc) []
  let boundary : List IrAuditFinding :=
    domainActions.foldl (fun acc p =>
      policy.boundaryRules.foldl (fun acc2 (pfx, forbiddenVars) =>
        if p.actionName.startsWith pfx then
          forbiddenVars.foldl (fun acc3 fv =>
            if p.trueMutatedVars.contains fv then
              acc3 ++ [.crossBoundaryMutation p.actionName fv]
            else acc3) acc2
        else acc2) acc) []
  let uncovered : List IrAuditFinding :=
    if !policy.requireInvariantCoverage then []
    else
      let invReadVars := dedupStrings (m.vals.foldl (fun acc (_, expr, eff) =>
        acc ++ eff.reads ++ expr.freeNames []) [])
      let mutatedAll := dedupStrings (domainActions.foldl (fun acc p => acc ++ p.trueMutatedVars) [])
      mutatedAll.filterMap fun v =>
        if invReadVars.contains v then none else some (.uncoveredMutation v)
  unchecked ++ boundary ++ uncovered

set_option genSizeOf false in
set_option genInjectivity false in
/-- Quantitative structural features extracted from a Quint IR module to drive
Agent / JSON-POO dynamic verification backend selection (`sim` vs `tlc` vs `apalache`). -/
structure QntIrFeatures where
  moduleName : String
  varCount : Nat
  actionCount : Nat
  invariantCount : Nat
  hasNonlinearArith : Bool
  hasNondet : Bool
  hasQuantifiers : Bool
  hasMapOrSetVars : Bool
  maxActionMutations : Nat
  deriving BEq, Repr

instance : Lean.ToJson QntIrFeatures where
  toJson feat :=
    Lean.Json.mkObj
      [ ("moduleName", .str feat.moduleName),
        ("varCount", Lean.toJson feat.varCount),
        ("actionCount", Lean.toJson feat.actionCount),
        ("invariantCount", Lean.toJson feat.invariantCount),
        ("hasNonlinearArith", .bool feat.hasNonlinearArith),
        ("hasNondet", .bool feat.hasNondet),
        ("hasQuantifiers", .bool feat.hasQuantifiers),
        ("hasMapOrSetVars", .bool feat.hasMapOrSetVars),
        ("maxActionMutations", Lean.toJson feat.maxActionMutations) ]

/-- Extract solver-routing features directly from a typed `QntIrModule`. -/
def extractIrFeatures (m : QntIrModule) : QntIrFeatures :=
  let allOps := dedupStrings (m.declarations.foldl (fun acc d =>
    match d with
    | .defDecl _ _ _ expr _ => acc ++ expr.opcodes
    | _ => acc) [])
  let hasNonlin := allOps.contains "imul" || allOps.contains "idiv" || allOps.contains "imod"
  let hasNondet := allOps.contains "oneOf" || allOps.contains "actionAny"
  let hasQuant := allOps.contains "forall" || allOps.contains "exists"
  let hasMapOrSet := m.declarations.any fun
    | .varDecl _ _ tyKind => tyKind == "fun" || tyKind == "set" || tyKind == "list"
    | _ => false
  let profiles := selectDomainActions m.actionEffectProfiles
  let maxMut := profiles.foldl (fun mx p => max mx p.trueMutatedVars.length) 0
  { moduleName := m.name
    varCount := m.stateVarNames.length
    actionCount := profiles.length
    invariantCount := m.vals.length
    hasNonlinearArith := hasNonlin
    hasNondet := hasNondet
    hasQuantifiers := hasQuant
    hasMapOrSetVars := hasMapOrSet
    maxActionMutations := maxMut }

/-! ## 5. IO Bridge to Official `quint typecheck --out` -/

/-- Run `quint typecheck --out=<tmp>` on `qntFile` and decode the official
typed & effect-checked JSON IR directly into `QntIrDocument`. Cleans up its
temporary file unconditionally. -/
def loadQuintIrIO (qntFile : System.FilePath) (quintBin : String := "quint") :
    IO (Except String QntIrDocument) := do
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let stamp ← IO.monoNanosNow
  let outFile := System.FilePath.mk tmpBase / s!"leanpoo-quint-ir-{stamp}.json"
  try
    let proc ← IO.Process.output
      { cmd := quintBin
        args := #["typecheck", s!"--out={outFile}", qntFile.toString] }
    if proc.exitCode != 0 then
      return .error s!"quint typecheck failed (exit {proc.exitCode}): {proc.stderr.trimAscii.toString}"
    let raw ← IO.FS.readFile outFile
    pure (parseQuintIrE raw)
  catch err =>
    pure (.error s!"loadQuintIrIO error: {err}")
  finally
    try IO.FS.removeFile outFile catch _ => pure ()

/-! ## 6. Kernel-Proved AST & Effect-Audit Soundness Theorems (`0 sorryAx`) -/

/-- **Identity Frame Immunity**: a Quint frame condition `v' = v` NEVER registers
as a genuine state mutation in `trueMutatedVars`. -/
theorem trueMutatedVars_ignores_identity_frame (id1 id2 id3 : Nat) (v : String) :
    (QntIrExpr.app id1 "assign" [.name id2 v, .name id3 v]).trueMutatedVars = [] := by
  simp [QntIrExpr.trueMutatedVars, assignMutatedVars?]

/-- **Frame Read Immunity**: a Quint frame condition `v' = v` NEVER creates a
false guard-read hit in `guardReadVars`. -/
theorem guardReadVars_ignores_identity_frame (id1 id2 id3 : Nat) (v : String)
    (bound : List String) :
    (QntIrExpr.app id1 "assign" [.name id2 v, .name id3 v]).guardReadVars bound = [] := by
  simp [QntIrExpr.guardReadVars, assignGuardReadVars?]

/-- **Non-Trivial Assignment Completeness**: any assignment `v' = rhs` where
`rhs` is a compound expression (`app`) ALWAYS registers `v` in `trueMutatedVars`. -/
theorem trueMutatedVars_detects_app_assign (id1 id2 id3 : Nat) (v op : String)
    (args : List QntIrExpr) :
    (QntIrExpr.app id1 "assign" [.name id2 v, .app id3 op args]).trueMutatedVars = [v] := by
  simp [QntIrExpr.trueMutatedVars, assignMutatedVars?]

end LeanPoo.Quint.Ir
