import LeanPoo.Quint.Spec
import LeanPoo.Object.Instantiation
import LeanPoo.Proof.Protocol

/-!
Pure Quint (`.qnt`) emitter, C4-MOP spec composition bridge, dual-projection
bundle (`BoundedQuintProjection`), and drift-zero batch artifact CLI
(`QntArtifact` / `runCli`) linking unbounded `LeanPoo.Proof.Protocol` proofs to
their bounded `QntSpec` positive prototypes and derived red-team mutants.

Emitted `.qnt` files are clean, standalone, human-readable Quint modules with
automatically synthesized frame conditions (`v' = v`), valid block-scoped
`nondet` arms in `action step`, typed `pure def` / `type` / `run` declarations,
and zero `QNT101` redeclaration conflicts, so downstream `quint typecheck` /
`quint test` / `quint run` / TLC / Apalache checks run with zero runtime
dependency on Lean.
-/

namespace LeanPoo.Quint

open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation

/-! ## 1. Pure Deterministic Quint Pretty-Printer -/

private def joinWith (sep : String) (xs : List String) : String :=
  String.intercalate sep xs

partial def QntType.emit : QntType → String
  | .int => "int"
  | .bool => "bool"
  | .str => "str"
  | .named id => id
  | .list elem => s!"List[{elem.emit}]"
  | .set elem => s!"Set[{elem.emit}]"
  | .map key val =>
      let ks := match key with
        | .map _ _ => s!"({key.emit})"
        | _ => key.emit
      s!"{ks} -> {val.emit}"
  | .tuple elems => "(" ++ joinWith ", " (elems.map QntType.emit) ++ ")"
  | .record fields =>
      "{ " ++ joinWith ", " (fields.map (fun (k, t) => s!"{k}: {t.emit}")) ++ " }"
  | .sum variants =>
      joinWith " | " (variants.map (fun (tag, payload) =>
        match payload with
        | none => tag
        | some t => s!"{tag}({t.emit})"))

def QntBinOp.emit : QntBinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .mod => "%"
  | .eq => "=="
  | .ne => "!="
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .and => "and"
  | .or => "or"
  | .implies => "implies"

def QntUnOp.emit : QntUnOp → String
  | .not => "not"
  | .neg => "-"

partial def QntExpr.emit : QntExpr → String
  | .var name => name
  | .litInt v => toString v
  | .litBool true => "true"
  | .litBool false => "false"
  | .litStr s => s!"\"{s}\""
  | .emptyList => "[]"
  | .emptySet => "Set()"
  | .emptyMap => "Map()"
  | .listLit elems => "[" ++ joinWith ", " (elems.map QntExpr.emit) ++ "]"
  | .setLit elems => "Set(" ++ joinWith ", " (elems.map QntExpr.emit) ++ ")"
  | .mapLit entries =>
      "Map(" ++ joinWith ", " (entries.map (fun (k, v) => s!"{k.emit} -> {v.emit}")) ++ ")"
  | .record fields =>
      "{ " ++ joinWith ", " (fields.map (fun (k, v) => s!"{k}: {v.emit}")) ++ " }"
  | .recordWith base fields =>
      "{ ..." ++ base.emit ++ ", " ++
        joinWith ", " (fields.map (fun (k, v) => s!"{k}: {v.emit}")) ++ " }"
  | .field recv name => s!"{recv.emit}.{name}"
  | .tuple elems => "(" ++ joinWith ", " (elems.map QntExpr.emit) ++ ")"
  | .index recv idx => s!"{recv.emit}[{idx.emit}]"
  | .bin op l r => s!"({l.emit} {op.emit} {r.emit})"
  | .un .not a => s!"not({a.emit})"
  | .un .neg a => s!"(-({a.emit}))"
  | .ite c t e => s!"(if ({c.emit}) {t.emit} else {e.emit})"
  | .call fn args => s!"{fn}({joinWith ", " (args.map QntExpr.emit)})"
  | .method recv m args => s!"{recv.emit}.{m}({joinWith ", " (args.map QntExpr.emit)})"
  | .lambda params body =>
      let lhs := match params with
        | [p] => p
        | ps => "(" ++ joinWith ", " ps ++ ")"
      s!"{lhs} => {body.emit}"
  | .conj elems =>
      if elems.isEmpty then "true"
      else "and {\n" ++ joinWith ",\n" (elems.map (fun e => s!"    {e.emit}")) ++ "\n  }"
  | .disj elems =>
      if elems.isEmpty then "false"
      else "or {\n" ++ joinWith ",\n" (elems.map (fun e => s!"    {e.emit}")) ++ "\n  }"
  | .letIn name rhs body => s!"\{ val {name} = {rhs.emit}; {body.emit} }"

private def emitParamSig (params : List QntParam) : String :=
  if params.isEmpty then ""
  else "(" ++ joinWith ", " (params.map (fun p => s!"{p.name}: {p.ty.emit}")) ++ ")"

private def emitTypedParams (params : List (String × QntType)) : String :=
  if params.isEmpty then ""
  else "(" ++ joinWith ", " (params.map (fun (nm, ty) => s!"{nm}: {ty.emit}")) ++ ")"

/-- Emit one typed `pure def` declaration. -/
def QntPureDef.emit (d : QntPureDef) : String :=
  s!"  pure def {d.name}{emitTypedParams d.params}: {d.retTy.emit} =\n    {d.body.emit}"

private def chunkList {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  if n == 0 then [xs]
  else
    let rec go : Nat → List α → List (List α)
      | 0, _ => []
      | _ + 1, [] => []
      | fuel + 1, ys =>
          let hd := ys.take n
          let tl := ys.drop n
          hd :: go fuel tl
    go (xs.length + 1) xs

private def emitFrameLines (indent : String) (vars : List String) : List String :=
  (chunkList 6 vars).map fun grp =>
    let pairs := joinWith ", " (grp.map fun v => s!"{v}' = {v}")
    s!"{indent}{pairs},"

/-- Emit one action declaration with optional pre-guard `val` bindings (`lets`),
all guards, optional post-guard `val` bindings (`postGuardLets`), explicit
updates, and automatically synthesized `v' = v` frame conditions for untouched
slots (packed 4 per line to keep large state-space specs compact). -/
def QntAction.emit (spec : QntSpec) (act : QntAction) : String :=
  let hasPreBlock := !act.nondets.isEmpty || !act.lets.isEmpty
  let outerIndent := if !hasPreBlock then "    " else "      "
  let guardLines := act.guards.map (fun g => s!"{outerIndent}{g.emit},")
  let innerIndent := if act.postGuardLets.isEmpty then outerIndent else outerIndent ++ "  "
  let updateLines := act.updates.map (fun (k, rhs) => s!"{innerIndent}{k}' = {rhs.emit},")
  let frameLines := emitFrameLines innerIndent (spec.emittedFrameVars act)
  let assignLines := updateLines ++ frameLines
  let allBody :=
    if act.postGuardLets.isEmpty then
      let bodyLines := guardLines ++ assignLines
      if bodyLines.isEmpty then s!"{outerIndent}true"
      else joinWith "\n" bodyLines
    else
      let postLetLines := act.postGuardLets.map (fun (nm, rhs) => s!"{outerIndent}val {nm} = {rhs.emit}")
      let innerBlock :=
        if assignLines.isEmpty then s!"{outerIndent}all \{\n{innerIndent}true\n{outerIndent}},"
        else s!"{outerIndent}all \{\n{joinWith "\n" assignLines}\n{outerIndent}},"
      joinWith "\n" (guardLines ++ postLetLines ++ [innerBlock])
  if !hasPreBlock then
    s!"  action {act.name}{emitParamSig act.params}: bool = all \{\n{allBody}\n  }"
  else
    let nondetLines := act.nondets.map (fun (nm, dom) => s!"    nondet {nm} = oneOf({dom.emit})")
    let letLines := act.lets.map (fun (nm, rhs) => s!"    val {nm} = {rhs.emit}")
    let preBlock := joinWith "\n" (nondetLines ++ letLines)
    s!"  action {act.name}{emitParamSig act.params}: bool = \{\n{preBlock}\n    all \{\n{allBody}\n    }\n  }"

private def emitStepArm (act : QntAction) : String :=
  if act.params.isEmpty then
    s!"    {act.name},"
  else
    let nondets := act.params.filter (fun p => p.fixedArg.isNone)
    let argList := joinWith ", " (act.params.map (fun p =>
      match p.fixedArg with
      | some e => e.emit
      | none => p.name))
    if nondets.isEmpty then
      s!"    {act.name}({argList}),"
    else
      let binds := nondets.map (fun p => s!"      nondet {p.name} = oneOf({p.domain.emit})")
      let inner := joinWith "\n" (binds ++ [s!"      {act.name}({argList})"])
      s!"    \{\n{inner}\n    },"

partial def QntRunStep.emit : QntRunStep → String
  | .call nm args =>
      if args.isEmpty then s!".then({nm})"
      else s!".then({nm}({joinWith ", " (args.map QntExpr.emit)}))"
  | .step => ".then(step)"
  | .expect cond => s!".expect({cond.emit})"
  | .reps n body =>
      let inner := match body with
        | .call nm args =>
            if args.isEmpty then nm
            else s!"{nm}({joinWith ", " (args.map QntExpr.emit)})"
        | .step => "step"
        | .expect cond => cond.emit
        | .reps _ _ => body.emit
      s!".then({n}.reps(_ => {inner}))"

/-- Emit one typed deterministic `run` trace / refutation test. -/
def QntRun.emit (r : QntRun) : String :=
  if r.steps.isEmpty then
    s!"  run {r.name} = {r.initAction}"
  else
    let stepLines := r.steps.map (fun st => s!"      {st.emit}")
    s!"  run {r.name} =\n    {r.initAction}\n{joinWith "\n" stepLines}"

/-- Emit one complete, standalone Quint `module` from a `QntSpec` prototype. -/
def QntSpec.emitModule (spec : QntSpec) : String :=
  let importBlock := spec.imports.map (fun i => s!"  {i.spec}")
  let typeBlock := spec.typeAliases.map (fun t => s!"  type {t.name} = {t.target.emit}")
  let constBlock := spec.consts.map (fun c => s!"  pure val {c.name} = {c.value.emit}")
  let varBlock := spec.vars.map (fun v => s!"  var {v.name}: {v.ty.emit}")
  let pureDefBlock := spec.pureDefs.map QntPureDef.emit
  let initLines := spec.vars.map (fun v => s!"    {v.name}' = {v.init.emit},")
  let initBlock :=
    if initLines.isEmpty then "  action init = true"
    else s!"  action init = all \{\n{joinWith "\n" initLines}\n  }"
  let helperBlock := spec.helpers.map (fun h => s!"  {h}")
  let actionBlocks := spec.actions.map (QntAction.emit spec)
  let activeStepActions := spec.stepActions
  let stepCallArms := spec.stepCalls.map (fun e => s!"    {e.emit},")
  let allStepArms := activeStepActions.map emitStepArm ++ stepCallArms
  let stepBlock :=
    if allStepArms.isEmpty then "  action step = false"
    else
      let arms := joinWith "\n" allStepArms
      s!"  action step = any \{\n{arms}\n  }"
  let invBlocks := spec.invariants.map (fun i => s!"  val {i.name} = {i.expr.emit}")
  let invAllBlock :=
    if spec.invariants.isEmpty then "  val invAll = true"
    else
      let names := joinWith "\n" (spec.invariants.map (fun i => s!"    {i.name},"))
      s!"  val invAll = all \{\n{names}\n  }"
  let typedRunBlocks := spec.runs.map QntRun.emit
  let rawRunBlocks := spec.smokeRuns.map (fun (nm, body) => s!"  run {nm} = \{\n{body}\n  }")
  let sections : List String :=
    match spec.moduleKind with
    | .library =>
        (if importBlock.isEmpty then [] else [joinWith "\n" importBlock]) ++
        (if typeBlock.isEmpty then [] else [joinWith "\n" typeBlock]) ++
        (if constBlock.isEmpty then [] else [joinWith "\n" constBlock]) ++
        pureDefBlock ++
        (if helperBlock.isEmpty then [] else [joinWith "\n" helperBlock])
    | .extension _ =>
        (if importBlock.isEmpty then [] else [joinWith "\n" importBlock]) ++
        (if typeBlock.isEmpty then [] else [joinWith "\n" typeBlock]) ++
        (if constBlock.isEmpty then [] else [joinWith "\n" constBlock]) ++
        (if varBlock.isEmpty then [] else [joinWith "\n" varBlock]) ++
        pureDefBlock ++
        (if helperBlock.isEmpty then [] else [joinWith "\n" helperBlock]) ++
        actionBlocks ++
        (if invBlocks.isEmpty then [] else [joinWith "\n" invBlocks]) ++
        typedRunBlocks ++
        rawRunBlocks
    | .stateMachine =>
        (if importBlock.isEmpty then [] else [joinWith "\n" importBlock]) ++
        (if typeBlock.isEmpty then [] else [joinWith "\n" typeBlock]) ++
        (if constBlock.isEmpty then [] else [joinWith "\n" constBlock]) ++
        (if varBlock.isEmpty then [] else [joinWith "\n" varBlock]) ++
        pureDefBlock ++
        [initBlock] ++
        (if helperBlock.isEmpty then [] else [joinWith "\n" helperBlock]) ++
        actionBlocks ++
        [stepBlock] ++
        (if invBlocks.isEmpty then [] else [joinWith "\n" invBlocks]) ++
        [invAllBlock] ++
        typedRunBlocks ++
        rawRunBlocks
  s!"module {spec.moduleName} \{\n{joinWith "\n\n" sections}\n}"

/-- Emit a complete Quint file containing the positive module and all derived
red-team negative mutant modules as standalone modules. -/
def emitSuite (headerComment : String) (positive : QntSpec) (mutants : List QntSpec) : String :=
  let modules := (positive :: mutants).map QntSpec.emitModule
  if headerComment.isEmpty then
    joinWith "\n\n" modules ++ "\n"
  else
    headerComment ++ "\n\n" ++ joinWith "\n\n" modules ++ "\n"

/-- Emit the shared base module for `emitDeltaSuite` (declares all types,
constants, state variables, `pure def`s, `init`, positive actions, `baseStep`,
invariants, and `invAll`, leaving `step` to child modules to avoid `QNT101`). -/
def QntSpec.emitSharedBaseModule (baseName : String) (spec : QntSpec) : String :=
  let importBlock := spec.imports.map (fun i => s!"  {i.spec}")
  let typeBlock := spec.typeAliases.map (fun t => s!"  type {t.name} = {t.target.emit}")
  let constBlock := spec.consts.map (fun c => s!"  pure val {c.name} = {c.value.emit}")
  let varBlock := spec.vars.map (fun v => s!"  var {v.name}: {v.ty.emit}")
  let pureDefBlock := spec.pureDefs.map QntPureDef.emit
  let initLines := spec.vars.map (fun v => s!"    {v.name}' = {v.init.emit},")
  let initBlock :=
    if initLines.isEmpty then "  action init = true"
    else s!"  action init = all \{\n{joinWith "\n" initLines}\n  }"
  let helperBlock := spec.helpers.map (fun h => s!"  {h}")
  let actionBlocks := spec.actions.map (QntAction.emit spec)
  let activeStepActions := spec.stepActions
  let stepCallArms := spec.stepCalls.map (fun e => s!"    {e.emit},")
  let allBaseStepArms := activeStepActions.map emitStepArm ++ stepCallArms
  let baseStepBlock :=
    if allBaseStepArms.isEmpty then "  action baseStep = false"
    else
      let arms := joinWith "\n" allBaseStepArms
      s!"  action baseStep = any \{\n{arms}\n  }"
  let invBlocks := spec.invariants.map (fun i => s!"  val {i.name} = {i.expr.emit}")
  let invAllBlock :=
    if spec.invariants.isEmpty then "  val invAll = true"
    else
      let names := joinWith "\n" (spec.invariants.map (fun i => s!"    {i.name},"))
      s!"  val invAll = all \{\n{names}\n  }"
  let sections : List String :=
    (if importBlock.isEmpty then [] else [joinWith "\n" importBlock]) ++
    (if typeBlock.isEmpty then [] else [joinWith "\n" typeBlock]) ++
    (if constBlock.isEmpty then [] else [joinWith "\n" constBlock]) ++
    (if varBlock.isEmpty then [] else [joinWith "\n" varBlock]) ++
    pureDefBlock ++
    [initBlock] ++
    (if helperBlock.isEmpty then [] else [joinWith "\n" helperBlock]) ++
    actionBlocks ++
    [baseStepBlock] ++
    (if invBlocks.isEmpty then [] else [joinWith "\n" invBlocks]) ++
    [invAllBlock]
  s!"module {baseName} \{\n{joinWith "\n\n" sections}\n}"

private def emitDeltaPositiveChild (baseName : String) (positive : QntSpec) : String :=
  let typedRunBlocks := positive.runs.map QntRun.emit
  let rawRunBlocks := positive.smokeRuns.map (fun (nm, body) => s!"  run {nm} = \{\n{body}\n  }")
  let sections : List String :=
    [s!"  import {baseName}.*\n  export {baseName}.*", "  action step = baseStep"] ++
    typedRunBlocks ++ rawRunBlocks
  s!"module {positive.moduleName} \{\n{joinWith "\n\n" sections}\n}"

private def emitDeltaMutantChild (baseName : String) (positive mutant : QntSpec) : String :=
  let posNames := positive.actions.map QntAction.name
  let changedOrAdded := mutant.actions.filter (fun a =>
    match positive.actions.find? (fun p => p.name == a.name) with
    | none => true
    | some p => QntAction.emit mutant a != QntAction.emit positive p)
  let overriddenNames := changedOrAdded.filterMap (fun a =>
    if posNames.contains a.name then some a.name else none)
  let renamedDeltas := changedOrAdded.map (fun a =>
    if overriddenNames.contains a.name then { a with name := a.name ++ "__mut" } else a)
  let deltaActionBlocks := renamedDeltas.map (QntAction.emit mutant)
  let allPosInStep := positive.stepActions.all (fun p =>
    !overriddenNames.contains p.name &&
      mutant.stepActions.any (fun a => a.name == p.name && emitStepArm a == emitStepArm p))
  let allPosStepCalls := positive.stepCalls.all (fun c =>
    mutant.stepCalls.any (fun mc => mc.emit == c.emit))
  let stepBlock :=
    if overriddenNames.isEmpty && allPosInStep && allPosStepCalls then
      let promotedStep := mutant.stepActions.filter (fun a =>
        !overriddenNames.contains a.name &&
          !(positive.stepActions.any (fun p => p.name == a.name)))
      let posCallTexts := positive.stepCalls.map QntExpr.emit
      let extraCalls := mutant.stepCalls.filter (fun e => !posCallTexts.contains e.emit)
      let addedArms := promotedStep.map emitStepArm ++ extraCalls.map (fun e => s!"    {e.emit},")
      if addedArms.isEmpty then "  action step = baseStep"
      else
        let arms := "    baseStep," :: addedArms
        s!"  action step = any \{\n{joinWith "\n" arms}\n  }"
    else
      let resolvedStepActs := mutant.stepActions.map (fun a =>
        if overriddenNames.contains a.name then { a with name := a.name ++ "__mut" } else a)
      let resolveStepCall : QntExpr → QntExpr
        | .call fn args =>
            if overriddenNames.contains fn then .call (fn ++ "__mut") args
            else .call fn args
        | .var nm =>
            if overriddenNames.contains nm then .var (nm ++ "__mut")
            else .var nm
        | other => other
      let callArms := mutant.stepCalls.map (fun e => s!"    {(resolveStepCall e).emit},")
      let allArms := resolvedStepActs.map emitStepArm ++ callArms
      if allArms.isEmpty then "  action step = false"
      else
        s!"  action step = any \{\n{joinWith "\n" allArms}\n  }"
  let typedRunBlocks := mutant.runs.map QntRun.emit
  let rawRunBlocks := mutant.smokeRuns.map (fun (nm, body) => s!"  run {nm} = \{\n{body}\n  }")
  let importLines := mutant.imports.map (fun i => s!"  {i.spec}") ++ [s!"  import {baseName}.*"]
  let sections : List String :=
    [joinWith "\n" importLines] ++ deltaActionBlocks ++ [stepBlock] ++ typedRunBlocks ++ rawRunBlocks
  s!"module {mutant.moduleName} \{\n{joinWith "\n\n" sections}\n}"

/-- Emit a compact, zero-duplication Quint file using native `import <baseName>.*`
inheritance: emits the base state machine ONCE, then a thin positive module and
delta-only red-team mutant modules (zero `QNT101` collisions, keeping large
multi-mutant specs well below 800 LOC). -/
def emitDeltaSuite (headerComment baseName : String) (positive : QntSpec)
    (mutants : List QntSpec) : String :=
  let baseMod := QntSpec.emitSharedBaseModule baseName positive
  let posMod := emitDeltaPositiveChild baseName positive
  let mutMods := mutants.map (emitDeltaMutantChild baseName positive)
  let body := joinWith "\n\n" (baseMod :: posMod :: mutMods) ++ "\n"
  if headerComment.isEmpty then body else headerComment ++ "\n\n" ++ body

/-! ## 2. C4-MOP Spec Composer Bridge (`C4Dispatch`) -/

/-- Compose a `QntSpec` by walking the verified C4 precedence list of any
`[C4Dispatch α]` receiver and stacking each matching mixin from a prototype
layer registry (most-specific first). -/
def composeSpecByC4 {α : Type} [C4Dispatch α]
    (layers : List (String × QntSpec.Mixin))
    (receiver : α)
    (base : QntSpec) : QntSpec :=
  let prec := C4Dispatch.precedence receiver
  let selected := prec.filterMap (fun name => (layers.find? (fun p => p.1 == name)).map Prod.snd)
  QntSpec.stack selected base

/-- Every oracle-preserving layer registered in a C4 spec composer preserves the
base specification's state schema and invariant suite. -/
theorem composeSpecByC4_preserves_oracle {α : Type} [C4Dispatch α]
    (layers : List (String × QntSpec.Mixin))
    (receiver : α) (base : QntSpec)
    (hLayers : ∀ p ∈ layers, QntSpec.OraclePreserving p.2) :
    (composeSpecByC4 layers receiver base).vars = base.vars ∧
    (composeSpecByC4 layers receiver base).invariants = base.invariants := by
  unfold composeSpecByC4
  apply QntSpec.stack_oraclePreserving
  intro m hm
  rw [List.mem_filterMap] at hm
  rcases hm with ⟨name, _, hFind⟩
  cases hEq : layers.find? (fun p => p.1 == name) with
  | none =>
      rw [hEq] at hFind
      cases hFind
  | some pair =>
      rw [hEq] at hFind
      cases hFind
      exact hLayers pair (List.mem_of_find?_eq_some hEq)

/-! ## 3. Homomorphic Dual-Projection Bundle (`Protocol` ↔ `QntSpec`) -/

/-- Bundles one unbounded `LeanPoo.Proof.Protocol State Effect` (carrying its
kernel-checked `step_sound` / `trace_sound` proofs) together with its bounded
`QntSpec` positive prototype and derived red-team negative mutant suite. -/
structure BoundedQuintProjection (State Effect : Type) where
  protocol : Protocol State Effect
  positiveSpec : QntSpec
  mutants : List QntSpec := []
  header : String := ""

namespace BoundedQuintProjection

/-- Unbounded trace soundness inherited directly from `P.protocol`. -/
theorem trace_sound {State Effect : Type}
    (B : BoundedQuintProjection State Effect)
    {s0 s1 : State} {tr : List Effect}
    (hInit : B.protocol.inv s0)
    (hTr : AuthorizedTrace B.protocol.toEffectSystem s0 tr s1) :
    B.protocol.inv s1 :=
  B.protocol.trace_sound hInit hTr

/-- Emit the complete bounded Quint positive + red-team mutant suite. -/
def emitQuintFile {State Effect : Type} (B : BoundedQuintProjection State Effect) : String :=
  emitSuite B.header B.positiveSpec B.mutants

end BoundedQuintProjection

/-! ## 4. Drift-Zero Batch Artifact Emitter & Verifier (`QntArtifact` / `runCli`) -/

/-- One repository-relative Quint file generated deterministically from a
`LeanPoo.Quint` POO single-source-of-truth specification. When `deltaBase` is
`some baseName`, renders via `emitDeltaSuite` using native `import <baseName>.*`
to avoid duplicating unchanged actions across derived mutant modules.
Optional `companionModules` hold additional positive modules emitted into the
same `.qnt` file (e.g. sibling `.extension` overlays for a multi-module base). -/
structure QntArtifact where
  relPath : String
  header : String := ""
  positive : QntSpec
  companionModules : List QntSpec := []
  mutants : List QntSpec := []
  deltaBase : Option String := none
  deriving Repr

/-- Render the exact byte-deterministic `.qnt` source for `a`. -/
def QntArtifact.render (a : QntArtifact) : String :=
  match a.deltaBase with
  | some baseName =>
      let base := emitDeltaSuite a.header baseName a.positive a.mutants
      if a.companionModules.isEmpty then base
      else base ++ "\n" ++ joinWith "\n\n" (a.companionModules.map QntSpec.emitModule) ++ "\n"
  | none => emitSuite a.header a.positive (a.companionModules ++ a.mutants)

/-- Construct a `QntArtifact` directly from any `BoundedQuintProjection`. -/
def BoundedQuintProjection.toArtifact {State Effect : Type}
    (B : BoundedQuintProjection State Effect) (relPath : String)
    (deltaBase : Option String := none) : QntArtifact where
  relPath := relPath
  header := B.header
  positive := B.positiveSpec
  mutants := B.mutants
  deltaBase := deltaBase

private def joinPath (root rel : String) : System.FilePath :=
  if root.isEmpty || root == "." then System.FilePath.mk rel
  else System.FilePath.mk root / System.FilePath.mk rel

private def emitArtifacts (artifacts : List QntArtifact) (rootDir : String) : IO UInt32 := do
  for a in artifacts do
    let p := joinPath rootDir a.relPath
    if let some dir := p.parent then
      IO.FS.createDirAll dir
    let rendered := a.render
    let unchanged ←
      if ← p.pathExists then
        let existing ← IO.FS.readFile p
        pure (existing == rendered)
      else
        pure false
    if unchanged then
      IO.println s!"UNCHANGED {p} (module={a.positive.moduleName}, mutants={a.mutants.length})"
    else
      IO.FS.writeFile p rendered
      IO.println s!"EMITTED {p} (module={a.positive.moduleName}, mutants={a.mutants.length})"
  pure 0

private def checkArtifacts (artifacts : List QntArtifact) (rootDir : String) : IO UInt32 := do
  let mut drifted : Nat := 0
  for a in artifacts do
    let p := joinPath rootDir a.relPath
    let expected := a.render
    let existsFlag ← p.pathExists
    if !existsFlag then
      IO.eprintln s!"DRIFT_MISSING {p}"
      drifted := drifted + 1
    else
      let actual ← IO.FS.readFile p
      if actual != expected then
        IO.eprintln s!"DRIFT_MISMATCH {p}"
        drifted := drifted + 1
  if drifted == 0 then
    IO.println s!"LEANPOO_QUINT_DRIFT_CHECK_OK (artifacts={artifacts.length})"
    pure 0
  else
    IO.eprintln s!"LEANPOO_QUINT_DRIFT_CHECK_FAILED (drifted={drifted}/{artifacts.length})"
    pure 1

/-- Lazy emit target backed by a `Thunk QntArtifact` so unfiltered specifications
are never forced during atomic single-spec emission or drift checks. -/
structure LazyQntArtifact where
  relPath : String
  moduleName : String
  artifact : Thunk QntArtifact

private def lazyMatches (filter? : Option String) (t : LazyQntArtifact) : Bool :=
  match filter? with
  | none => true
  | some needle =>
      (t.relPath.splitOn needle).length > 1 || (t.moduleName.splitOn needle).length > 1

/-- Reusable CLI driver for downstream Lean+Quint repositories:
- `--list`: list registered artifacts, module names, and mutant counts.
- `--emit [rootDir]`: render and write changed `.qnt` files deterministically (preserving
  mtime on byte-identical files).
- `--check [rootDir]`: assert every checked-in `.qnt` file is byte-identical
  to its Lean POO prototype (exits `1` on any missing or drifted file).
- `--print <relPath>`: print one rendered artifact to stdout. -/
def runCli (artifacts : List QntArtifact) (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] =>
      for a in artifacts do
        IO.println s!"{a.relPath}\tmodule={a.positive.moduleName}\tmutants={a.mutants.length}"
      pure 0
  | ["--emit"] => emitArtifacts artifacts "."
  | ["--emit", rootDir] => emitArtifacts artifacts rootDir
  | ["--check"] => checkArtifacts artifacts "."
  | ["--check", rootDir] => checkArtifacts artifacts rootDir
  | ["--print", target] =>
      match artifacts.find? (fun a => a.relPath == target) with
      | some a =>
          IO.print a.render
          pure 0
      | none =>
          IO.eprintln s!"UNKNOWN_ARTIFACT {target}"
          pure 1
  | _ =>
      IO.eprintln "Usage: [--list | --emit [rootDir] | --check [rootDir] | --print <relPath>]"
      pure 2

/-- Lazy atomic CLI driver backed by `Thunk QntArtifact` (only forces matching targets).
Supports `--list`, `--emit [rootDir] [--only <substr>]`, `--write [rootDir] [--only <substr>]`,
`--check [rootDir] [--only <substr>]`, and `--print <relPath>`. -/
def runLazyCli (targets : List LazyQntArtifact) (args : List String) : IO UInt32 := do
  let rec splitOnly : List String → Option String × List String
    | [] => (none, [])
    | "--only" :: needle :: rest =>
        let (_, pos) := splitOnly rest
        (some needle, pos)
    | x :: rest =>
        let (f, pos) := splitOnly rest
        (f, x :: pos)
  let (filter?, positional) := splitOnly args
  let selected := targets.filter (lazyMatches filter?)
  match positional with
  | ["--list"] =>
      for t in selected do
        IO.println s!"{t.relPath}\tmodule={t.moduleName}"
      pure 0
  | ["--emit"] | ["--write"] =>
      emitArtifacts (selected.map (fun t => t.artifact.get)) "."
  | ["--emit", rootDir] | ["--write", rootDir] =>
      emitArtifacts (selected.map (fun t => t.artifact.get)) rootDir
  | ["--check"] =>
      checkArtifacts (selected.map (fun t => t.artifact.get)) "."
  | ["--check", rootDir] =>
      checkArtifacts (selected.map (fun t => t.artifact.get)) rootDir
  | ["--print", target] =>
      match targets.find? (fun t => t.relPath == target || t.moduleName == target) with
      | some t =>
          IO.print t.artifact.get.render
          pure 0
      | none =>
          IO.eprintln s!"UNKNOWN_ARTIFACT {target}"
          pure 1
  | _ =>
      IO.eprintln "Usage: [--list | --emit [rootDir] | --write [rootDir] | --check [rootDir] | --print <relPath>] [--only <substr>]"
      pure 2

end LeanPoo.Quint
