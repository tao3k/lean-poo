import LeanPoo.Object.MOP.Core

/-!
Functional (Monad-Free) CLOS Generic Functions & Prototype Mixins.

In imperative CLOS, `:before` and `:after` methods return ignored values and
rely on side effects (`SideMethod Receiver M := Receiver → M Unit`). Under
`M := Id`, every such side method is provably a no-op (`sideMethod_id_is_noop`,
`runSides_id_is_noop`).

For pure functional domain models, `MOP.Generic` provides arity-safe, total,
monad-free C4 multiple dispatch with value-level qualifiers (`:around`,
`:primary`, `:refine`) composable via `LeanPoo.Prototype.Proto` mixins
(`Generic.extend`, `self [...]`). Contracts remain strictly orthogonal
(`LeanPoo.Functional.ObjectContract`, `LeanPoo.Functional.DeclarativeMetadata.Contract`)
and wrap `Generic.asExecutor` from the outside.
-/

namespace LeanPoo.Object.MOP

open LeanPoo.Prototype
open LeanPoo.Object.MethodCombination

/-- Under `M := Id`, any CLOS `:before`/`:after` `SideMethod Receiver Id`
returns `()` unconditionally — carrying zero observable effect or veto power. -/
theorem sideMethod_id_is_noop {Receiver : Type}
    (method : SideMethod Receiver Id) (receiver : Receiver) :
    method receiver = () := rfl

/-- Running an arbitrary list of CLOS `:before`/`:after` side methods under
`Id` evaluates identically to `()`. -/
theorem runSides_id_is_noop {Receiver : Type}
    (methods : List (SideMethod Receiver Id)) (receiver : Receiver) :
    runSides (M := Id) methods receiver = () := by
  induction methods with
  | nil => rfl
  | cons _ rest ih => exact ih

namespace Generic

/-- Functional `call-next-method` body without a monad wrapper. -/
abbrev SubMethod (Args Result : Type) :=
  (Unit → Result) → Args → Result

/-- Functional post-result transformer (value-level analogue of `:after`). -/
abbrev Transform (Args Result : Type) :=
  Args → Result → Result

/-- Functional CLOS method qualifiers (`:around`, `:primary`, `:refine`). -/
inductive Entry (Args Result : Type) where
  | around (method : SubMethod Args Result)
  | primary (method : SubMethod Args Result)
  | refine (transform : Transform Args Result)

/-- Accumulated C4-ordered (most-specific-first) functional method groups. -/
structure Methods (Args Result : Type) where
  around : List (SubMethod Args Result) := []
  primary : List (SubMethod Args Result) := []
  refine : List (Transform Args Result) := []

def Methods.prepend {Args Result : Type}
    (methods : Methods Args Result) (entry : Entry Args Result) :
    Methods Args Result :=
  match entry with
  | .around m => { methods with around := m :: methods.around }
  | .primary m => { methods with primary := m :: methods.primary }
  | .refine t => { methods with refine := t :: methods.refine }

/-- Functional `call-next-method` chain (most-specific-first). -/
def callChain {Args Result : Type}
    (methods : List (SubMethod Args Result))
    (onExhausted : Args → Result) : Args → Result :=
  methods.foldr (fun method next args => method (fun _ => next args) args) onExhausted

theorem callChain_nil {Args Result : Type} (onExhausted : Args → Result) :
    callChain ([] : List (SubMethod Args Result)) onExhausted = onExhausted := rfl

theorem callChain_cons {Args Result : Type}
    (method : SubMethod Args Result)
    (rest : List (SubMethod Args Result))
    (onExhausted : Args → Result) (args : Args) :
    callChain (method :: rest) onExhausted args =
      method (fun _ => callChain rest onExhausted args) args := rfl

theorem callChain_append {Args Result : Type}
    (outer inner : List (SubMethod Args Result))
    (onExhausted : Args → Result) :
    callChain (outer ++ inner) onExhausted =
      callChain outer (callChain inner onExhausted) := by
  simp [callChain, List.foldr_append]

/-- An `:around` or `:primary` method declining `next ()` unconditionally
short-circuits all remaining methods and `onExhausted`. -/
theorem callChain_stop {Args Result : Type}
    (stop : Args → Result)
    (rest : List (SubMethod Args Result))
    (onExhausted : Args → Result) :
    callChain ((fun _ args => stop args) :: rest) onExhausted = stop := rfl

/-- Apply `:refine` transformations (most-specific innermost, least-specific
outermost, matching CLOS `:after` nesting). -/
def applyRefinements {Args Result : Type}
    (transforms : List (Transform Args Result)) (args : Args) (value : Result) : Result :=
  transforms.foldl (fun acc t => t args acc) value

/-- Effective functional CLOS dispatch: `:around` wraps `:primary` then `:refine`. -/
def effective {Args Result : Type}
    (methods : Methods Args Result)
    (onMissing : Args → Result) : Args → Result :=
  callChain methods.around fun args =>
    let primaryResult := callChain methods.primary onMissing args
    applyRefinements methods.refine args primaryResult

/-- A vetoing outermost `:around` blocks both `:primary` and `:refine`. -/
theorem effective_around_veto {Args Result : Type}
    (veto : Args → Result)
    (restAround : List (SubMethod Args Result))
    (primary : List (SubMethod Args Result))
    (refine : List (Transform Args Result))
    (onMissing : Args → Result) (args : Args) :
    effective
      { around := (fun _ a => veto a) :: restAround
        primary := primary
        refine := refine }
      onMissing args = veto args := rfl

end Generic

/-- Arity-safe, total, monad-free C4 multiple-dispatch generic function backed
directly by `LeanPoo.Object.Multimethod`. -/
structure Generic (Args Result : Type) where
  generic : Multimethod Args (Generic.Entry Args Result) Result
  arityValid : ∀ args, (generic.precedence args).length = generic.arity

namespace Generic

/-- Prototype mixin over a `Generic` (`self [proto ...]`). -/
abbrev Mixin (Args Result : Type) :=
  Proto (Generic Args Result) (Generic Args Result) (Generic Args Result)

/-- Combine selected C4 contributions into a functional effective method. -/
def combine {Args Result : Type} (onMissing : Args → Result)
    (contributions : Array (Entry Args Result)) (args : Args) : Result :=
  let methods := contributions.toList.foldr
    (fun entry acc => acc.prepend entry)
    ({} : Methods Args Result)
  effective methods onMissing args

/-- Single-dispatch functional CLOS generic over `[C4Dispatch α]`. -/
def unary {α Result : Type} [C4Dispatch α] (onMissing : α → Result) :
    Generic α Result where
  generic :=
    { arity := 1
      precedence := fun a => [C4Dispatch.precedence a]
      combine := combine onMissing }
  arityValid := fun _ => rfl

/-- Binary multiple-dispatch functional CLOS generic over `[C4Dispatch α]` × `[C4Dispatch β]`. -/
def binary {α β Result : Type} [C4Dispatch α] [C4Dispatch β]
    (onMissing : (α × β) → Result) :
    Generic (α × β) Result where
  generic :=
    { arity := 2
      precedence := fun p => [C4Dispatch.precedence p.1, C4Dispatch.precedence p.2]
      combine := combine onMissing }
  arityValid := fun _ => rfl

/-- Total C4 dispatch evaluation (zero `Monad`, zero `Except`, zero manual
cache-state threading), reusing `Multimethod.candidatesFor` sparse-trie lookup. -/
def eval {Args Result : Type} (g : Generic Args Result) (args : Args) : Result :=
  let candidates := g.generic.candidatesFor (g.generic.precedence args)
  let methods := MethodCandidate.select candidates args
  g.generic.combine methods args

/-- Total `Generic.eval` agrees identically with `Multimethod.referenceCall`. -/
theorem eval_eq_referenceCall {Args Result : Type}
    (g : Generic Args Result) (args : Args) :
    g.generic.referenceCall args = .ok (g.eval args) := by
  unfold Multimethod.referenceCall eval
  have hArity : (g.generic.precedence args).length = g.generic.arity := g.arityValid args
  have hMethods : MethodCandidate.select (g.generic.candidatesFor (g.generic.precedence args)) args =
      ((g.generic.index.reference ((g.generic.precedence args).map fun order =>
        order.map Specializer.prototype ++ [.any])).filterMap
          (MethodCandidate.selected args)).toArray := by
    apply Array.toList_inj.mp
    rw [MethodCandidate.select_reference, g.generic.candidates_reference, List.toList_toArray]
  simp [hArity, hMethods]

/-- Adapt `Generic.eval` into a stateless executor for orthogonal wrapping by
`LeanPoo.Functional.DeclarativeMetadata.Contract.invoke`. -/
def asExecutor {Args Result Error : Type} (g : Generic Args Result) :
    Args → Except Error (Result × Unit) :=
  fun args => .ok (g.eval args, ())

/-- Total, arity-checked unconditional method installation. -/
def contribute {Args Result : Type} (g : Generic Args Result)
    (specializers : List Specializer)
    (entry : Entry Args Result)
    (_hArity : specializers.length = g.generic.arity := by rfl) :
    Generic Args Result where
  generic :=
    { g.generic with
      index := g.generic.index.prepend specializers (.always entry)
      cache := {} }
  arityValid := g.arityValid

/-- Total, arity-checked value-guarded method installation. -/
def contributeWhen {Args Result : Type} (g : Generic Args Result)
    (specializers : List Specializer)
    (predicate : Args → Bool)
    (entry : Entry Args Result)
    (_hArity : specializers.length = g.generic.arity := by rfl) :
    Generic Args Result where
  generic :=
    { g.generic with
      index := g.generic.index.prepend specializers (.when predicate entry)
      cache := {} }
  arityValid := g.arityValid

/-- Compose an open list of `Generic.Mixin`s via `MOP.stackProto` (`self [...]`). -/
def extend {Args Result : Type} (base : Generic Args Result)
    (mixins : List (Mixin Args Result)) : Generic Args Result :=
  stackProto mixins base

theorem extend_nil {Args Result : Type} (base : Generic Args Result) :
    base.extend [] = base := rfl

end Generic

/-- Single-dispatch `:primary` mixin on prototype `proto`. -/
def primary1 {α Result : Type} [C4Dispatch α]
    (proto : String) (body : Generic.SubMethod α Result) :
    Generic.Mixin α Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on1 proto) (.always (.primary body))
          cache := {} } }

/-- Single-dispatch `:around` mixin on prototype `proto`. -/
def around1 {α Result : Type} [C4Dispatch α]
    (proto : String) (body : Generic.SubMethod α Result) :
    Generic.Mixin α Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on1 proto) (.always (.around body))
          cache := {} } }

/-- Single-dispatch `:refine` mixin on prototype `proto`. -/
def refine1 {α Result : Type} [C4Dispatch α]
    (proto : String) (transform : Generic.Transform α Result) :
    Generic.Mixin α Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on1 proto) (.always (.refine transform))
          cache := {} } }

/-- Binary multiple-dispatch `:primary` mixin on `(first, second)`. -/
def primary2 {α β Result : Type} [C4Dispatch α] [C4Dispatch β]
    (first second : String) (body : Generic.SubMethod (α × β) Result) :
    Generic.Mixin (α × β) Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on2 first second) (.always (.primary body))
          cache := {} } }

/-- Binary multiple-dispatch value-guarded `:primary` mixin on `(first, second)`. -/
def primaryWhen2 {α β Result : Type} [C4Dispatch α] [C4Dispatch β]
    (first second : String) (predicate : (α × β) → Bool)
    (body : Generic.SubMethod (α × β) Result) :
    Generic.Mixin (α × β) Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on2 first second) (.when predicate (.primary body))
          cache := {} } }

/-- Binary multiple-dispatch `:around` mixin on `(first, second)`. -/
def around2 {α β Result : Type} [C4Dispatch α] [C4Dispatch β]
    (first second : String) (body : Generic.SubMethod (α × β) Result) :
    Generic.Mixin (α × β) Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on2 first second) (.always (.around body))
          cache := {} } }

/-- Binary multiple-dispatch wildcard `:around` mixin matching any pair. -/
def aroundAny2 {α β Result : Type} [C4Dispatch α] [C4Dispatch β]
    (body : Generic.SubMethod (α × β) Result) :
    Generic.Mixin (α × β) Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (onAny 2) (.always (.around body))
          cache := {} } }

/-- Binary multiple-dispatch `:refine` mixin on `(first, second)`. -/
def refine2 {α β Result : Type} [C4Dispatch α] [C4Dispatch β]
    (first second : String) (transform : Generic.Transform (α × β) Result) :
    Generic.Mixin (α × β) Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on2 first second) (.always (.refine transform))
          cache := {} } }

end LeanPoo.Object.MOP
