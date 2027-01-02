import LeanPoo.Prototype.MVP
import LeanPoo.Deriving.DictionaryCompiler

/-!
Prototype-oriented Quint (QNT) core state-machine specification algebra over
`LeanPoo.Prototype.Proto`, `derive_dictionary`, and `LeanPoo.Object.MOP`.

Instead of duplicating Quint's parser, typechecker, or simulator in Lean, this
module models a minimal, strongly typed Quint state-machine AST (`QntSpec`) as
a first-class `LeanPoo` prototype:
- Full typed Quint declarations (`QntImport`, `QntTypeAlias`, `QntConst`,
  `QntVar`, `QntPureDef`, `QntAction`, `QntInv`, `QntRun`) with maps (`K -> V`),
  sets, lists, records, tuples, sum types, lambdas, local `val` bindings, and
  deterministic `run ...then(...).expect(...)` trace tests.
- Composable state, action, guard, and invariant mixins compose through
  `MOP.stackProto` and commute with `QntSpec.dictionaryBridge`.
- Each `QntAction` records only the state slots it modifies (`updates`); every
  untouched declared variable in `spec.vars` receives an automatic frame
  condition (`v' = v`) with kernel-checked disjointness, total coverage, and
  cross-subsystem framing soundness under `QntSpec.product`.
- Red-team negative mutants are derived as child prototypes via single-action
  override mixins (`deriveMutant`), provably preserving the parent's exact
  state schema and invariant oracle (`invAll`).
-/

namespace LeanPoo.Quint

open LeanPoo.Prototype

/-! ## 1. Core Quint Type & Expression AST (Zero Ad-Hoc Syntax Macros) -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Quint type expressions sufficient for bounded concurrent state machines,
maps, sets, lists, records, tuples, sum types, and named type aliases. -/
inductive QntType where
  | int
  | bool
  | str
  | named (id : String)
  | list (elem : QntType)
  | set (elem : QntType)
  | map (key val : QntType)
  | tuple (elems : List QntType)
  | record (fields : List (String × QntType))
  | sum (variants : List (String × Option QntType))
  deriving Repr

/-- Binary operators supported in Quint expressions. -/
inductive QntBinOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  | and | or | implies
  deriving DecidableEq, Repr

/-- Unary operators supported in Quint expressions. -/
inductive QntUnOp where
  | not | neg
  deriving DecidableEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Core Quint expression AST (pure data, zero ad-hoc syntax macros). -/
inductive QntExpr where
  | var (name : String)
  | litInt (val : Int)
  | litBool (val : Bool)
  | litStr (val : String)
  | emptyList
  | emptySet
  | emptyMap
  | listLit (elems : List QntExpr)
  | setLit (elems : List QntExpr)
  | mapLit (entries : List (QntExpr × QntExpr))
  | record (fields : List (String × QntExpr))
  | recordWith (base : QntExpr) (fields : List (String × QntExpr))
  | field (recv : QntExpr) (name : String)
  | tuple (elems : List QntExpr)
  | index (recv idx : QntExpr)
  | bin (op : QntBinOp) (lhs rhs : QntExpr)
  | un (op : QntUnOp) (arg : QntExpr)
  | ite (cond thenBr elseBr : QntExpr)
  | call (fn : String) (args : List QntExpr)
  | method (recv : QntExpr) (name : String) (args : List QntExpr)
  | lambda (params : List String) (body : QntExpr)
  | conj (elems : List QntExpr)
  | disj (elems : List QntExpr)
  | letIn (name : String) (rhs body : QntExpr)
  deriving Repr

namespace QntExpr

@[inline] def int (n : Int) : QntExpr := .litInt n
@[inline] def bool (b : Bool) : QntExpr := .litBool b
@[inline] def str (s : String) : QntExpr := .litStr s
@[inline] def add (a b : QntExpr) : QntExpr := .bin .add a b
@[inline] def sub (a b : QntExpr) : QntExpr := .bin .sub a b
@[inline] def mul (a b : QntExpr) : QntExpr := .bin .mul a b
@[inline] def div (a b : QntExpr) : QntExpr := .bin .div a b
@[inline] def mod (a b : QntExpr) : QntExpr := .bin .mod a b
@[inline] def eq (a b : QntExpr) : QntExpr := .bin .eq a b
@[inline] def ne (a b : QntExpr) : QntExpr := .bin .ne a b
@[inline] def lt (a b : QntExpr) : QntExpr := .bin .lt a b
@[inline] def le (a b : QntExpr) : QntExpr := .bin .le a b
@[inline] def gt (a b : QntExpr) : QntExpr := .bin .gt a b
@[inline] def ge (a b : QntExpr) : QntExpr := .bin .ge a b
@[inline] def and (a b : QntExpr) : QntExpr := .bin .and a b
@[inline] def or (a b : QntExpr) : QntExpr := .bin .or a b
@[inline] def implies (a b : QntExpr) : QntExpr := .bin .implies a b
@[inline] def not (a : QntExpr) : QntExpr := .un .not a
@[inline] def neg (a : QntExpr) : QntExpr := .un .neg a

/-! Ergonomic collection & quantifier builders matching Quint's standard library. -/

@[inline] def get (m k : QntExpr) : QntExpr := .method m "get" [k]
@[inline] def set (m k v : QntExpr) : QntExpr := .method m "set" [k, v]
@[inline] def put (m k v : QntExpr) : QntExpr := .method m "put" [k, v]
@[inline] def keys (m : QntExpr) : QntExpr := .method m "keys" []
@[inline] def inSet (x s : QntExpr) : QntExpr := .method x "in" [s]
@[inline] def contains (s x : QntExpr) : QntExpr := .method s "contains" [x]
@[inline] def fst (t : QntExpr) : QntExpr := .field t "_1"
@[inline] def snd (t : QntExpr) : QntExpr := .field t "_2"
@[inline] def size (s : QntExpr) : QntExpr := .method s "size" []
@[inline] def length (xs : QntExpr) : QntExpr := .method xs "length" []
@[inline] def append (xs x : QntExpr) : QntExpr := .method xs "append" [x]
@[inline] def concat (xs ys : QntExpr) : QntExpr := .method xs "concat" [ys]
@[inline] def slice (xs lo hi : QntExpr) : QntExpr := .call "slice" [xs, lo, hi]
@[inline] def head (xs : QntExpr) : QntExpr := .call "head" [xs]
@[inline] def tail (xs : QntExpr) : QntExpr := .call "tail" [xs]
@[inline] def replaceAt (xs idx v : QntExpr) : QntExpr := .call "replaceAt" [xs, idx, v]
@[inline] def union (s1 s2 : QntExpr) : QntExpr := .method s1 "union" [s2]
@[inline] def exclude (s1 s2 : QntExpr) : QntExpr := .method s1 "exclude" [s2]
@[inline] def intersect (s1 s2 : QntExpr) : QntExpr := .method s1 "intersect" [s2]
@[inline] def range (lo hi : QntExpr) : QntExpr := .method lo "to" [hi]
@[inline] def lam1 (x : String) (body : QntExpr) : QntExpr := .lambda [x] body
@[inline] def lam2 (x y : String) (body : QntExpr) : QntExpr := .lambda [x, y] body
@[inline] def forall1 (s : QntExpr) (x : String) (body : QntExpr) : QntExpr :=
  .method s "forall" [.lambda [x] body]
@[inline] def exists1 (s : QntExpr) (x : String) (body : QntExpr) : QntExpr :=
  .method s "exists" [.lambda [x] body]
@[inline] def filter1 (s : QntExpr) (x : String) (body : QntExpr) : QntExpr :=
  .method s "filter" [.lambda [x] body]
@[inline] def map1 (s : QntExpr) (x : String) (body : QntExpr) : QntExpr :=
  .method s "map" [.lambda [x] body]
@[inline] def mapBy1 (s : QntExpr) (x : String) (body : QntExpr) : QntExpr :=
  .method s "mapBy" [.lambda [x] body]
@[inline] def foldl2 (xs init : QntExpr) (acc x : String) (body : QntExpr) : QntExpr :=
  .method xs "foldl" [init, .lambda [acc, x] body]
@[inline] def fold2 (s init : QntExpr) (acc x : String) (body : QntExpr) : QntExpr :=
  .method s "fold" [init, .lambda [acc, x] body]

end QntExpr

/-! ## 2. Module Declarations & First-Class `QntSpec` Prototype -/

/-- Module import declaration (e.g. `import helpers.*`). -/
structure QntImport where
  spec : String
  deriving DecidableEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Named type alias (`type Name = target`). -/
structure QntTypeAlias where
  name : String
  target : QntType
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Pure constant declaration (`pure val NAME = expr`). -/
structure QntConst where
  name : String
  value : QntExpr
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Typed pure helper definition (`pure def name(p1: T1, ...): retTy = body`). -/
structure QntPureDef where
  name : String
  params : List (String × QntType) := []
  retTy : QntType
  body : QntExpr
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- State-variable slot declaration (`var name: ty`, initialized in `action init`). -/
structure QntVar where
  name : String
  ty : QntType
  init : QntExpr
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Action parameter declaration. When `fixedArg` is `none`, `action step` binds
`nondet name = oneOf(domain)`; when `fixedArg` is `some expr`, `action step`
passes `expr` directly (e.g. current state slot `snapDigest` / `snapEpoch`). -/
structure QntParam where
  name : String
  ty : QntType
  domain : QntExpr := .emptySet
  fixedArg : Option QntExpr := none
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- State-transition action specifying optional pre-guard `val` bindings (`lets`),
preconditions (`guards`), optional post-guard `val` bindings (`postGuardLets`,
evaluated only after `guards` succeed—essential for guarded map `.get(k)` reads),
and modified state slots (`updates`); every untouched state variable is framed
automatically (`v' = v`). Actions with `includeInStep := false` remain callable
from deterministic `run` tests and can be promoted into `step` by red-team
mutant mixins (`setActionInStep`). -/
structure QntAction where
  name : String
  params : List QntParam := []
  nondets : List (String × QntExpr) := []
  lets : List (String × QntExpr) := []
  guards : List QntExpr := []
  postGuardLets : List (String × QntExpr) := []
  updates : List (String × QntExpr) := []
  includeInStep : Bool := true
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Named safety invariant (`val name = expr`), conjoined into `invAll`. -/
structure QntInv where
  name : String
  expr : QntExpr
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- One step in a deterministic Quint `run` test trace. -/
inductive QntRunStep where
  | call (actionName : String) (args : List QntExpr := [])
  | step
  | expect (cond : QntExpr)
  | reps (count : Nat) (body : QntRunStep)
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Deterministic Quint `run` trace / red-team refutation test. -/
structure QntRun where
  name : String
  initAction : String := "init"
  steps : List QntRunStep := []
  deriving Repr

/-- Module emission profile for multi-file Quint specifications:
- `.stateMachine`: full standalone state machine (`init`, `step`, `invAll`).
- `.library`: pure constants, type aliases, and `pure def` helpers imported by
  sibling modules (emits no `init`, `step`, or `invAll`).
- `.extension baseVars`: test or adversarial module importing a sibling state
  machine (`import base.* from "./base"`); auto-frames `baseVars ++ spec.vars`
  in any declared helper actions and emits no redundant `init` / `step` / `invAll`. -/
inductive QntModuleKind where
  | stateMachine
  | library
  | extension (baseVars : List String := [])
  deriving DecidableEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- First-class Quint module prototype compiled into `LeanPoo`'s dictionary
representation via `derive_dictionary`. -/
structure QntSpec where
  moduleName : String
  moduleKind : QntModuleKind := .stateMachine
  imports : List QntImport := []
  typeAliases : List QntTypeAlias := []
  consts : List QntConst := []
  vars : List QntVar := []
  pureDefs : List QntPureDef := []
  actions : List QntAction := []
  stepCalls : List QntExpr := []
  invariants : List QntInv := []
  runs : List QntRun := []
  helpers : List String := []
  smokeRuns : List (String × String) := []
  deriving Repr

derive_dictionary QntSpec

/-! ## 3. Frame-Condition Synthesis & Coverage Proofs -/

/-- State variable names modified by `act`. -/
def QntAction.updatedVars (act : QntAction) : List String :=
  act.updates.map Prod.fst

/-- Declared state variable names of `spec` untouched by `act` (automatically
emitted as `v' = v` frame conditions). -/
def QntSpec.frameVars (spec : QntSpec) (act : QntAction) : List String :=
  (spec.vars.map QntVar.name).filter (fun v => !act.updatedVars.contains v)

/-- Frame variable names emitted for `act`, including imported `baseVars` when
`spec.moduleKind` is `.extension baseVars`. -/
def QntSpec.emittedFrameVars (spec : QntSpec) (act : QntAction) : List String :=
  let allVars :=
    match spec.moduleKind with
    | .extension baseVars => baseVars ++ spec.vars.map QntVar.name
    | _ => spec.vars.map QntVar.name
  allVars.filter (fun v => !act.updatedVars.contains v)

/-- Declared action names of `spec`. -/
def QntSpec.actionNames (spec : QntSpec) : List String :=
  spec.actions.map QntAction.name

/-- Actions participating in `action step = any { ... }`. -/
def QntSpec.stepActions (spec : QntSpec) : List QntAction :=
  spec.actions.filter QntAction.includeInStep

/-- Every framed variable is strictly disjoint from `act.updatedVars`, ensuring
automatic framing never emits duplicate prime assignments. -/
theorem frameVars_disjoint_updates (spec : QntSpec) (act : QntAction) (v : String)
    (hv : v ∈ spec.frameVars act) :
    v ∉ act.updatedVars := by
  simp only [QntSpec.frameVars, List.mem_filter, Bool.not_eq_true'] at hv
  intro hMem
  have hContains : act.updatedVars.contains v = true := List.contains_iff_mem.mpr hMem
  rw [hContains] at hv
  exact Bool.noConfusion hv.2

/-- Total frame coverage: every state variable declared in `spec.vars` is either
explicitly updated by `act` or framed by `spec.frameVars act`. -/
theorem frameVars_cover_all_vars (spec : QntSpec) (act : QntAction) (v : QntVar)
    (hv : v ∈ spec.vars) :
    v.name ∈ act.updatedVars ∨ v.name ∈ spec.frameVars act := by
  by_cases h : act.updatedVars.contains v.name = true
  · left
    exact List.contains_iff_mem.mp h
  · right
    have hFalse : act.updatedVars.contains v.name = false := Bool.eq_false_iff.mpr h
    simp only [QntSpec.frameVars, List.mem_filter, List.mem_map, Bool.not_eq_true']
    exact ⟨⟨v, hv, rfl⟩, hFalse⟩

/-! ## 4. Native POO Mixin Algebra on `QntSpec` (`MOP.stackProto`) -/

namespace QntSpec

/-- A `QntSpec` mixin transforms an inherited specification prototype while
receiving the composed specification as `self`. -/
abbrev Mixin := Proto QntSpec QntSpec QntSpec

/-- Empty specification prototype with the given Quint module name. -/
def empty (name : String) : QntSpec :=
  { moduleName := name }

/-- Stack an ordered list of `QntSpec` mixins (most-specific first, matching C4
precedence) onto a base prototype (definitionally identical to `MOP.stackProto`). -/
@[instance_reducible] def stack (mixins : List Mixin) (base : QntSpec) : QntSpec :=
  (mixins.foldr compose identity) base base

/-- Compose an ordered list of `QntSpec` mixins (most-specific first) into a
single reusable `QntSpec.Mixin`. -/
@[instance_reducible] def composeMixins (mixins : List Mixin) : Mixin :=
  mixins.foldr compose identity

theorem stack_nil (base : QntSpec) : stack [] base = base := rfl

/-- Rename the emitted Quint module. -/
@[instance_reducible] def renameModule (newName : String) : Mixin :=
  fun _ inherited => { inherited with moduleName := newName }

/-- Set the emitted module kind (`.stateMachine`, `.library`, or `.extension`). -/
@[instance_reducible] def setModuleKind (kind : QntModuleKind) : Mixin :=
  fun _ inherited => { inherited with moduleKind := kind }

/-- Add module imports to a specification prototype. -/
@[instance_reducible] def addImports (imps : List QntImport) : Mixin :=
  fun _ inherited => { inherited with imports := inherited.imports ++ imps }

/-- Add named type aliases to a specification prototype. -/
@[instance_reducible] def addTypeAliases (ts : List QntTypeAlias) : Mixin :=
  fun _ inherited => { inherited with typeAliases := inherited.typeAliases ++ ts }

/-- Add pure constants to a specification prototype. -/
@[instance_reducible] def addConsts (cs : List QntConst) : Mixin :=
  fun _ inherited => { inherited with consts := inherited.consts ++ cs }

/-- Add state-variable slots to a specification prototype. -/
@[instance_reducible] def addVars (vs : List QntVar) : Mixin :=
  fun _ inherited => { inherited with vars := inherited.vars ++ vs }

/-- Add typed pure helper definitions (`pure def`) to a specification prototype. -/
@[instance_reducible] def addPureDefs (ds : List QntPureDef) : Mixin :=
  fun _ inherited => { inherited with pureDefs := inherited.pureDefs ++ ds }

/-- Add transition actions to a specification prototype. -/
@[instance_reducible] def addActions (acts : List QntAction) : Mixin :=
  fun _ inherited => { inherited with actions := inherited.actions ++ acts }

/-- Add explicit concrete action call arms to `action step = any { ... }`
(useful when a parameterized action is sampled at multiple concrete call sites). -/
@[instance_reducible] def addStepCalls (calls : List QntExpr) : Mixin :=
  fun _ inherited => { inherited with stepCalls := inherited.stepCalls ++ calls }

/-- Conjoin additional safety invariants onto a specification prototype
(monotonic conjunctive combination matching `Protocol.strengthenInvMixin`). -/
@[instance_reducible] def addInvariants (invs : List QntInv) : Mixin :=
  fun _ inherited => { inherited with invariants := inherited.invariants ++ invs }

/-- Add typed deterministic `run` trace tests to a specification prototype. -/
@[instance_reducible] def addRuns (rs : List QntRun) : Mixin :=
  fun _ inherited => { inherited with runs := inherited.runs ++ rs }

/-- Replace deterministic `run` tests (useful when deriving standalone mutant
modules checked by `quint run --invariant=invAll`). -/
@[instance_reducible] def setRuns (rs : List QntRun) : Mixin :=
  fun _ inherited => { inherited with runs := rs }

/-- Add raw helper definitions to a specification prototype. -/
@[instance_reducible] def addHelpers (hs : List String) : Mixin :=
  fun _ inherited => { inherited with helpers := inherited.helpers ++ hs }

/-- Add raw deterministic Quint `run` smoke tests to a specification prototype. -/
@[instance_reducible] def addSmokeRuns (rs : List (String × String)) : Mixin :=
  fun _ inherited => { inherited with smokeRuns := inherited.smokeRuns ++ rs }

/-- Surgically override a named action via `f`, preserving all other actions,
all state variables, and the complete invariant oracle. -/
@[instance_reducible] def overrideAction (target : String) (f : QntAction → QntAction) : Mixin :=
  fun _ inherited =>
    { inherited with
      actions := inherited.actions.map (fun a => if a.name == target then f a else a) }

/-- Tighten a named action with extra guard expressions (analogous to
`Protocol.guardMixin`). -/
@[instance_reducible] def extendActionGuards (target : String) (extraGuards : List QntExpr) :
    Mixin :=
  overrideAction target (fun a => { a with guards := a.guards ++ extraGuards })

/-- Append local `val` bindings to a named action. -/
@[instance_reducible] def addActionLets (target : String) (extraLets : List (String × QntExpr)) :
    Mixin :=
  overrideAction target (fun a => { a with lets := a.lets ++ extraLets })

/-- Toggle whether a named action participates in `action step = any { ... }`
(lets red-team mutants promote an adversarial helper action into `step`). -/
@[instance_reducible] def setActionInStep (target : String) (inStep : Bool) : Mixin :=
  overrideAction target (fun a => { a with includeInStep := inStep })

/-- Red-team mutation mixin: remove the `idx`-th guard from a named action. -/
@[instance_reducible] def dropActionGuard (target : String) (idx : Nat) : Mixin :=
  overrideAction target (fun a => { a with guards := a.guards.eraseIdx idx })

/-- Red-team mutation mixin: drop the update for `varName` from a named action
so that slot silently stays framed (`v' = v`). -/
@[instance_reducible] def dropActionUpdate (target : String) (varName : String) : Mixin :=
  overrideAction target (fun a =>
    { a with updates := a.updates.filter (fun p => p.1 != varName) })

/-- Red-team mutation mixin: replace the RHS expression for `varName` in a
named action (or append it if absent). -/
@[instance_reducible] def replaceActionUpdate (target : String) (varName : String)
    (rhs : QntExpr) : Mixin :=
  overrideAction target (fun a =>
    let hasKey := a.updates.any (fun p => p.1 == varName)
    let next :=
      if hasKey then
        a.updates.map (fun p => if p.1 == varName then (varName, rhs) else p)
      else
        a.updates ++ [(varName, rhs)]
    { a with updates := next })

/-- Red-team mutation mixin: append an extra buggy action to `step` without
modifying the parent's variables or invariant oracle. -/
@[instance_reducible] def injectAction (buggy : QntAction) : Mixin :=
  addActions [buggy]

/-- First-class `.extension` red-team mixin: injects `faultAct` (`includeInStep := false`,
automatically framed over all imported `baseVars ++ spec.vars`) and emits an inline
mutant step `action <stepNegName> = any { <baseStepName>, <faultAct.name> }` for
randomized `[NEG-SIM]`/`[NEG-TLC]`/`[NEG-BMC]` exploration against the inherited
on-disk `.qnt` specification. -/
@[instance_reducible] def addExtensionStepMutant (faultAct : QntAction)
    (stepNegName : String) (baseStepName : String := "step") : Mixin :=
  composeMixins
    [ addActions [{ faultAct with includeInStep := false }],
      addHelpers [s!"action {stepNegName} = any \{ {baseStepName}, {faultAct.name} }"] ]

/-- First-class `.extension` fault-refutation mixin: injects `faultAct`, optionally
emits an inline `stepNeg_*` mutant action, and adds a deterministic `run <testName>`
verifying `<invName>` catches the injected fault. -/
@[instance_reducible] def addFaultRefutation (faultAct : QntAction)
    (invName : String) (setupSteps : List QntRunStep) (testName : String)
    (stepNegName? : Option String := none) (baseStepName : String := "step") : Mixin :=
  let faultClean : QntAction := { faultAct with includeInStep := false }
  let helperDecls : List String :=
    match stepNegName? with
    | some sn => [s!"action {sn} = any \{ {baseStepName}, {faultClean.name} }"]
    | none => []
  let refutRun : QntRun :=
    { name := testName
      steps := setupSteps ++
        [ .call faultClean.name [],
          .expect (.un .not (.var invName)) ] }
  composeMixins
    [ addActions [faultClean],
      addHelpers helperDecls,
      addRuns [refutRun] ]

/-- First-class `.extension` positive lifecycle run mixin asserting `<invName>`
(and optional postcondition `postCond?`) after executing `steps`. -/
@[instance_reducible] def addLifecycleRun (testName : String)
    (steps : List QntRunStep) (invName : String)
    (postCond? : Option QntExpr := none) : Mixin :=
  let finalCond :=
    match postCond? with
    | some c => QntExpr.and (.var invName) c
    | none => .var invName
  addRuns [{ name := testName, steps := steps ++ [.expect finalCond] }]

/-- Derive a standalone negative-mutant child prototype from `base` by applying
`mutations` and renaming the module. -/
@[instance_reducible] def deriveMutant (base : QntSpec) (mutantName : String)
    (mutations : List Mixin) : QntSpec :=
  stack (renameModule mutantName :: mutations) base

/-- Independent product of two `QntSpec` prototypes over disjoint state spaces
(parallel to `LeanPoo.Proof.Protocol.product`). Every action of `s1`
automatically frames all variables of `s2` and vice versa with zero manual
frame-keeper actions. -/
def product (s1 s2 : QntSpec) (name : String) : QntSpec where
  moduleName := name
  imports := s1.imports ++ s2.imports
  typeAliases := s1.typeAliases ++ s2.typeAliases
  consts := s1.consts ++ s2.consts
  vars := s1.vars ++ s2.vars
  pureDefs := s1.pureDefs ++ s2.pureDefs
  actions := s1.actions ++ s2.actions
  stepCalls := s1.stepCalls ++ s2.stepCalls
  invariants := s1.invariants ++ s2.invariants
  runs := []
  helpers := s1.helpers ++ s2.helpers
  smokeRuns := []

/-- Fold an n-way independent product of orthogonal subsystem prototypes. -/
def productMany (specs : List QntSpec) (name : String) : QntSpec :=
  specs.foldl (fun acc s => product acc s name) (empty name)

/-! ## 5. Kernel-Checked Composition, Framing, Oracle & Dictionary Theorems -/

/-- `QntSpec` mixin composition commutes with `QntSpec.dictionaryBridge` via
`DictionaryBridge.toPrototype_compose`. -/
theorem mixin_dictionary_commutes (m1 m2 : Mixin) :
    let bridge := QntSpec.dictionaryBridge
    bridge.toPrototype bridge bridge (compose m2 m1) =
      compose (bridge.toPrototype bridge bridge m2)
              (bridge.toPrototype bridge bridge m1) :=
  DictionaryBridge.toPrototype_compose _ _ _ _ _ _

/-- `addInvariants` monotonically preserves every inherited invariant. -/
theorem addInvariants_preserves_existing (base : QntSpec) (extra : List QntInv)
    (inv : QntInv) (hMem : inv ∈ base.invariants) :
    inv ∈ (stack [addInvariants extra] base).invariants := by
  change inv ∈ base.invariants ++ extra
  exact List.mem_append_left extra hMem

/-- `extendActionGuards` preserves every action's name and declared update targets. -/
theorem extendActionGuards_preserves_names (base : QntSpec) (target : String)
    (extraGuards : List QntExpr) :
    (stack [extendActionGuards target extraGuards] base).actionNames = base.actionNames := by
  change (base.actions.map (fun a => if a.name == target then { a with guards := a.guards ++ extraGuards } else a)).map QntAction.name =
    base.actions.map QntAction.name
  rw [List.map_map]
  congr 1
  funext a
  dsimp only [Function.comp]
  split <;> rfl

/-- A mixin is oracle-preserving if it leaves `vars` and `invariants` unchanged
for every inherited prototype (guaranteeing a fair red-team mutant). -/
def OraclePreserving (m : Mixin) : Prop :=
  ∀ self inherited,
    (m self inherited).vars = inherited.vars ∧
    (m self inherited).invariants = inherited.invariants

theorem renameModule_oraclePreserving (newName : String) :
    OraclePreserving (renameModule newName) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem setModuleKind_oraclePreserving (kind : QntModuleKind) :
    OraclePreserving (setModuleKind kind) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem addImports_oraclePreserving (imps : List QntImport) :
    OraclePreserving (addImports imps) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem addTypeAliases_oraclePreserving (ts : List QntTypeAlias) :
    OraclePreserving (addTypeAliases ts) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem addPureDefs_oraclePreserving (ds : List QntPureDef) :
    OraclePreserving (addPureDefs ds) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem addRuns_oraclePreserving (rs : List QntRun) :
    OraclePreserving (addRuns rs) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem setRuns_oraclePreserving (rs : List QntRun) :
    OraclePreserving (setRuns rs) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem overrideAction_oraclePreserving (target : String) (f : QntAction → QntAction) :
    OraclePreserving (overrideAction target f) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem setActionInStep_oraclePreserving (target : String) (inStep : Bool) :
    OraclePreserving (setActionInStep target inStep) :=
  overrideAction_oraclePreserving target _

theorem addActionLets_oraclePreserving (target : String) (extraLets : List (String × QntExpr)) :
    OraclePreserving (addActionLets target extraLets) :=
  overrideAction_oraclePreserving target _

theorem dropActionGuard_oraclePreserving (target : String) (idx : Nat) :
    OraclePreserving (dropActionGuard target idx) :=
  overrideAction_oraclePreserving target _

theorem dropActionUpdate_oraclePreserving (target : String) (varName : String) :
    OraclePreserving (dropActionUpdate target varName) :=
  overrideAction_oraclePreserving target _

theorem replaceActionUpdate_oraclePreserving (target : String) (varName : String)
    (rhs : QntExpr) :
    OraclePreserving (replaceActionUpdate target varName rhs) :=
  overrideAction_oraclePreserving target _

theorem injectAction_oraclePreserving (buggy : QntAction) :
    OraclePreserving (injectAction buggy) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem addStepCalls_oraclePreserving (calls : List QntExpr) :
    OraclePreserving (addStepCalls calls) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem addHelpers_oraclePreserving (hs : List String) :
    OraclePreserving (addHelpers hs) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem composeMixins_oraclePreserving (mixins : List Mixin)
    (hAll : ∀ m ∈ mixins, OraclePreserving m) :
    OraclePreserving (composeMixins mixins) := by
  induction mixins with
  | nil => exact fun _ _ => ⟨rfl, rfl⟩
  | cons m ms ih =>
      have hm : OraclePreserving m := hAll m (by simp)
      have hms : OraclePreserving (composeMixins ms) :=
        ih (fun x hx => hAll x (by simp [hx]))
      exact fun self inh =>
        let h1 := hms self inh
        let h2 := hm self (composeMixins ms self inh)
        ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem addExtensionStepMutant_oraclePreserving (faultAct : QntAction)
    (stepNegName : String) (baseStepName : String := "step") :
    OraclePreserving (addExtensionStepMutant faultAct stepNegName baseStepName) := by
  apply composeMixins_oraclePreserving
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact fun _ _ => ⟨rfl, rfl⟩
  · exact addHelpers_oraclePreserving _

theorem addFaultRefutation_oraclePreserving (faultAct : QntAction)
    (invName : String) (setupSteps : List QntRunStep) (testName : String)
    (stepNegName? : Option String := none) (baseStepName : String := "step") :
    OraclePreserving (addFaultRefutation faultAct invName setupSteps testName stepNegName? baseStepName) := by
  apply composeMixins_oraclePreserving
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact fun _ _ => ⟨rfl, rfl⟩
  · exact addHelpers_oraclePreserving _
  · exact addRuns_oraclePreserving _

theorem addLifecycleRun_oraclePreserving (testName : String)
    (steps : List QntRunStep) (invName : String)
    (postCond? : Option QntExpr := none) :
    OraclePreserving (addLifecycleRun testName steps invName postCond?) :=
  addRuns_oraclePreserving _

/-- Automatic framing soundness for `.extension` prototypes: every imported
`v ∈ baseVars` not updated by `act` is provably included in `spec.emittedFrameVars act`. -/
theorem emittedFrameVars_extension_covers_baseVars (spec : QntSpec) (baseVars : List String)
    (act : QntAction) (v : String)
    (hExt : spec.moduleKind = .extension baseVars)
    (hv : v ∈ baseVars)
    (hDisj : v ∉ act.updatedVars) :
    v ∈ spec.emittedFrameVars act := by
  have hFalse : act.updatedVars.contains v = false :=
    Bool.eq_false_iff.mpr fun hT => hDisj (List.contains_iff_mem.mp hT)
  simp only [QntSpec.emittedFrameVars, hExt, List.mem_filter, Bool.not_eq_true']
  exact ⟨List.mem_append_left _ hv, hFalse⟩

theorem compose_oraclePreserving {m1 m2 : Mixin}
    (h1 : OraclePreserving m1) (h2 : OraclePreserving m2) :
    OraclePreserving (compose m2 m1) := by
  intro self inherited
  have hA := h1 self inherited
  have hB := h2 self (m1 self inherited)
  exact ⟨hB.1.trans hA.1, hB.2.trans hA.2⟩

theorem stack_oraclePreserving (mixins : List Mixin) (base : QntSpec)
    (hAll : ∀ m ∈ mixins, OraclePreserving m) :
    (stack mixins base).vars = base.vars ∧
    (stack mixins base).invariants = base.invariants := by
  have hFold : OraclePreserving (mixins.foldr compose identity) := by
    induction mixins with
    | nil => exact fun _ _ => ⟨rfl, rfl⟩
    | cons m ms ih =>
        have hm : OraclePreserving m := hAll m (by simp)
        have hms : OraclePreserving (ms.foldr compose identity) :=
          ih (fun x hx => hAll x (by simp [hx]))
        exact compose_oraclePreserving hms hm
  exact hFold base base

/-- Any negative mutant derived from oracle-preserving action mutations tests
against the parent prototype's EXACT state schema and invariant suite. -/
theorem deriveMutant_preserves_oracle (base : QntSpec) (mutantName : String)
    (mutations : List Mixin)
    (hAll : ∀ m ∈ mutations, OraclePreserving m) :
    (deriveMutant base mutantName mutations).vars = base.vars ∧
    (deriveMutant base mutantName mutations).invariants = base.invariants := by
  apply stack_oraclePreserving
  intro m hm
  simp only [List.mem_cons] at hm
  rcases hm with rfl | hIn
  · exact renameModule_oraclePreserving mutantName
  · exact hAll m hIn

theorem product_vars_eq (s1 s2 : QntSpec) (name : String) :
    (product s1 s2 name).vars = s1.vars ++ s2.vars := rfl

theorem product_invariants_eq (s1 s2 : QntSpec) (name : String) :
    (product s1 s2 name).invariants = s1.invariants ++ s2.invariants := rfl

theorem product_preserves_invariants_left (s1 s2 : QntSpec) (name : String)
    (inv : QntInv) (hMem : inv ∈ s1.invariants) :
    inv ∈ (product s1 s2 name).invariants :=
  List.mem_append_left s2.invariants hMem

theorem product_preserves_invariants_right (s1 s2 : QntSpec) (name : String)
    (inv : QntInv) (hMem : inv ∈ s2.invariants) :
    inv ∈ (product s1 s2 name).invariants :=
  List.mem_append_right s1.invariants hMem

/-- Cross-subsystem automatic framing soundness (left → right):
in `product s1 s2`, any variable declared in `s2` that is untouched by `act`
automatically appears in `(product s1 s2 name).frameVars act`, mathematically
eliminating manual cross-subsystem `keepSubsys` actions. -/
theorem product_left_action_frames_right (s1 s2 : QntSpec) (name : String)
    (act : QntAction) (v : QntVar)
    (hv : v ∈ s2.vars)
    (hDisj : v.name ∉ act.updatedVars) :
    v.name ∈ (product s1 s2 name).frameVars act := by
  have hvProd : v ∈ (product s1 s2 name).vars := List.mem_append_right s1.vars hv
  rcases frameVars_cover_all_vars (product s1 s2 name) act v hvProd with hUpd | hFrame
  · exact False.elim (hDisj hUpd)
  · exact hFrame

/-- Cross-subsystem automatic framing soundness (right → left):
in `product s1 s2`, any variable declared in `s1` that is untouched by `act`
automatically appears in `(product s1 s2 name).frameVars act`. -/
theorem product_right_action_frames_left (s1 s2 : QntSpec) (name : String)
    (act : QntAction) (v : QntVar)
    (hv : v ∈ s1.vars)
    (hDisj : v.name ∉ act.updatedVars) :
    v.name ∈ (product s1 s2 name).frameVars act := by
  have hvProd : v ∈ (product s1 s2 name).vars := List.mem_append_left s2.vars hv
  rcases frameVars_cover_all_vars (product s1 s2 name) act v hvProd with hUpd | hFrame
  · exact False.elim (hDisj hUpd)
  · exact hFrame

end QntSpec

end LeanPoo.Quint
