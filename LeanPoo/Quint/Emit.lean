import LeanPoo.Quint.Spec

/-!
Pure Quint (`.qnt`) emitter, C4-MOP spec composition bridge, and dual-projection
bundle (`BoundedQuintProjection`) linking an unbounded `LeanPoo.Proof.Protocol`
to its bounded `QntSpec` positive prototype and derived red-team mutants.

Emitted `.qnt` files are clean, standalone, human-readable Quint modules with
automatically synthesized frame conditions (`v' = v`) and zero `QNT101`
redeclaration conflicts, so downstream `quint typecheck` / `quint run` / TLC /
Apalache checks run with zero runtime dependency on Lean.
-/

namespace LeanPoo.Quint

open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation

/-! ## 1. Pure Deterministic Quint Pretty-Printer -/

def QntType.emit : QntType → String
  | .int => "int"
  | .bool => "bool"
  | .str => "str"
  | .list elem => s!"List[{elem.emit}]"
  | .set elem => s!"Set[{elem.emit}]"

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

private def joinWith (sep : String) (xs : List String) : String :=
  String.intercalate sep xs

partial def QntExpr.emit : QntExpr → String
  | .var name => name
  | .litInt v => toString v
  | .litBool true => "true"
  | .litBool false => "false"
  | .litStr s => s!"\"{s}\""
  | .emptyList => "[]"
  | .emptySet => "Set()"
  | .bin op l r => s!"({l.emit} {op.emit} {r.emit})"
  | .un .not a => s!"not({a.emit})"
  | .un .neg a => s!"(-({a.emit}))"
  | .ite c t e => s!"(if ({c.emit}) {t.emit} else {e.emit})"
  | .call fn args => s!"{fn}({joinWith ", " (args.map QntExpr.emit)})"
  | .method recv m args => s!"{recv.emit}.{m}({joinWith ", " (args.map QntExpr.emit)})"

private def emitParamSig (params : List QntParam) : String :=
  if params.isEmpty then ""
  else "(" ++ joinWith ", " (params.map (fun p => s!"{p.name}: {p.ty.emit}")) ++ ")"

/-- Emit one action declaration with all guards, explicit updates, and
automatically synthesized `v' = v` frame conditions for untouched slots. -/
def QntAction.emit (spec : QntSpec) (act : QntAction) : String :=
  let guardLines := act.guards.map (fun g => s!"    {g.emit},")
  let updateLines := act.updates.map (fun (k, rhs) => s!"    {k}' = {rhs.emit},")
  let frameLines := (spec.frameVars act).map (fun v => s!"    {v}' = {v},")
  let bodyLines := guardLines ++ updateLines ++ frameLines
  let body :=
    if bodyLines.isEmpty then "    true"
    else joinWith "\n" bodyLines
  s!"  action {act.name}{emitParamSig act.params}: bool = all \{\n{body}\n  }"

private def emitStepArm (act : QntAction) : String :=
  if act.params.isEmpty then
    s!"    {act.name},"
  else
    let binds := act.params.map (fun p => s!"    nondet {p.name} = oneOf({p.domain.emit})")
    let argList := joinWith ", " (act.params.map QntParam.name)
    joinWith "\n" (binds ++ [s!"    {act.name}({argList}),"])

/-- Emit one complete, standalone Quint `module` from a `QntSpec` prototype. -/
def QntSpec.emitModule (spec : QntSpec) : String :=
  let constBlock := spec.consts.map (fun c => s!"  pure val {c.name} = {c.value.emit}")
  let varBlock := spec.vars.map (fun v => s!"  var {v.name}: {v.ty.emit}")
  let initLines := spec.vars.map (fun v => s!"    {v.name}' = {v.init.emit},")
  let initBlock :=
    if initLines.isEmpty then "  action init = true"
    else s!"  action init = all \{\n{joinWith "\n" initLines}\n  }"
  let helperBlock := spec.helpers.map (fun h => s!"  {h}")
  let actionBlocks := spec.actions.map (QntAction.emit spec)
  let stepBlock :=
    if spec.actions.isEmpty then "  action step = false"
    else
      let arms := joinWith "\n" (spec.actions.map emitStepArm)
      s!"  action step = any \{\n{arms}\n  }"
  let invBlocks := spec.invariants.map (fun i => s!"  val {i.name} = {i.expr.emit}")
  let invAllBlock :=
    if spec.invariants.isEmpty then "  val invAll = true"
    else
      let names := joinWith "\n" (spec.invariants.map (fun i => s!"    {i.name},"))
      s!"  val invAll = all \{\n{names}\n  }"
  let runBlocks := spec.smokeRuns.map (fun (nm, body) => s!"  run {nm} = \{\n{body}\n  }")
  let sections : List String :=
    (if constBlock.isEmpty then [] else [joinWith "\n" constBlock]) ++
    (if varBlock.isEmpty then [] else [joinWith "\n" varBlock]) ++
    [initBlock] ++
    (if helperBlock.isEmpty then [] else [joinWith "\n" helperBlock]) ++
    actionBlocks ++
    [stepBlock] ++
    (if invBlocks.isEmpty then [] else [joinWith "\n" invBlocks]) ++
    [invAllBlock] ++
    runBlocks
  s!"module {spec.moduleName} \{\n{joinWith "\n\n" sections}\n}"

/-- Emit a complete Quint file containing the positive module and all derived
red-team negative mutant modules. -/
def emitSuite (headerComment : String) (positive : QntSpec) (mutants : List QntSpec) : String :=
  let modules := (positive :: mutants).map QntSpec.emitModule
  if headerComment.isEmpty then
    joinWith "\n\n" modules ++ "\n"
  else
    headerComment ++ "\n\n" ++ joinWith "\n\n" modules ++ "\n"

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

end LeanPoo.Quint
