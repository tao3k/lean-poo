import LeanPoo.Object.MOP.Generic
import LeanPoo.Object.SimplePolicies

/-!
Functional CLOS Short-Form (`SimplePolicy`) Generic Functions.

Mirrors Scheme POO's short-form CLOS method combinations (`and`, `or`, `list`,
`+`, `append`, `max`, `min`, `progn`) over `MethodCombination.SimplePolicy`,
without forcing a monad wrapper. Control policies (`all`, `any`) short-circuit
before invoking later item methods; `:around` wrappers retain unconditional veto
power. Contracts remain strictly orthogonal (`DeclarativeMetadata.Contract`).
-/

namespace LeanPoo.Object.MOP

open LeanPoo.Prototype
open LeanPoo.Object.MethodCombination

namespace SimpleGeneric

/-- Functional short-form method contribution (`:around` or policy `item`). -/
inductive Entry (Args Item Result : Type) where
  | around (method : Generic.SubMethod Args Result)
  | item (method : Args → Item)

/-- Accumulated C4-ordered (most-specific-first) short-form method groups. -/
structure Methods (Args Item Result : Type) where
  around : List (Generic.SubMethod Args Result) := []
  items : List (Args → Item) := []

def Methods.prepend {Args Item Result : Type}
    (methods : Methods Args Item Result) (entry : Entry Args Item Result) :
    Methods Args Item Result :=
  match entry with
  | .around m => { methods with around := m :: methods.around }
  | .item m => { methods with items := m :: methods.items }

/-- Short-circuiting functional tail evaluation for `SimplePolicy`: once
`policy.stop acc = true`, remaining item closures are never invoked. -/
def evalItemsTail {Args Item Acc Result : Type}
    (policy : SimplePolicy Item Acc Result) (args : Args) :
    Acc → List (Args → Item) → Acc
  | acc, [] => acc
  | acc, m :: rest =>
    if policy.stop acc then acc
    else evalItemsTail policy args (policy.step (m args) acc) rest

/-- Short-circuiting functional reduction of item methods under `policy`. -/
def evalItems {Args Item Acc Result : Type}
    (policy : SimplePolicy Item Acc Result) (args : Args)
    (items : List (Args → Item)) : Result :=
  policy.finish (match items with
    | [] => policy.empty
    | m :: rest => evalItemsTail policy args (policy.first (m args)) rest)

theorem evalItemsTail_eq_reduceTail {Args Item Acc Result : Type}
    (policy : SimplePolicy Item Acc Result) (args : Args)
    (acc : Acc) (items : List (Args → Item)) :
    evalItemsTail policy args acc items =
      SimplePolicy.reduceTail policy acc (items.map fun m => m args) := by
  induction items generalizing acc with
  | nil => rfl
  | cons m rest ih =>
    simp only [evalItemsTail, List.map_cons, SimplePolicy.reduceTail]
    split
    · rfl
    · exact ih (policy.step (m args) acc)

/-- Lazy short-circuiting `evalItems` agrees identically with the pure
`SimplePolicy.reduce` reference over mapped item outputs. -/
theorem evalItems_eq_reduce {Args Item Acc Result : Type}
    (policy : SimplePolicy Item Acc Result) (args : Args)
    (items : List (Args → Item)) :
    evalItems policy args items =
      SimplePolicy.reduce policy (items.map fun m => m args) := by
  cases items with
  | nil => rfl
  | cons m rest =>
    simp only [evalItems, List.map_cons, SimplePolicy.reduce]
    congr 1
    exact evalItemsTail_eq_reduceTail policy args (policy.first (m args)) rest

/-- Effective functional short-form dispatch: `:around` wraps `evalItems`. -/
def effective {Args Item Acc Result : Type}
    (policy : SimplePolicy Item Acc Result)
    (methods : Methods Args Item Result) : Args → Result :=
  Generic.callChain methods.around fun args =>
    evalItems policy args methods.items

/-- An outermost `:around` omitting `next ()` unconditionally vetoes all
short-form policy items. -/
theorem effective_around_veto {Args Item Acc Result : Type}
    (policy : SimplePolicy Item Acc Result)
    (veto : Args → Result)
    (restAround : List (Generic.SubMethod Args Result))
    (items : List (Args → Item)) (args : Args) :
    effective policy
      { around := (fun _ a => veto a) :: restAround, items := items } args =
      veto args := rfl

private theorem reduceTail_all_false (xs : List Bool) :
    SimplePolicy.reduceTail SimplePolicy.all false xs = false := by
  cases xs with
  | nil => rfl
  | cons _ _ => rfl

private theorem reduceTail_all_true_iff (xs : List Bool) :
    SimplePolicy.reduceTail SimplePolicy.all true xs = true ↔ ∀ b ∈ xs, b = true := by
  induction xs with
  | nil => simp [SimplePolicy.reduceTail]
  | cons b rest ih =>
    cases b with
    | false =>
      have hStep : SimplePolicy.reduceTail SimplePolicy.all true (false :: rest) =
          SimplePolicy.reduceTail SimplePolicy.all false rest := rfl
      rw [hStep, reduceTail_all_false]
      simp
    | true =>
      have hStep : SimplePolicy.reduceTail SimplePolicy.all true (true :: rest) =
          SimplePolicy.reduceTail SimplePolicy.all true rest := rfl
      rw [hStep, ih]
      simp

/-- Under `SimplePolicy.all`, a short-form combination evaluates to `true` if
and only if every applicable C4 item method returns `true`. -/
theorem evalItems_all_eq_true_iff {Args : Type}
    (args : Args) (items : List (Args → Bool)) :
    evalItems SimplePolicy.all args items = true ↔ ∀ m ∈ items, m args = true := by
  rw [evalItems_eq_reduce]
  cases items with
  | nil => simp [SimplePolicy.reduce, SimplePolicy.all]
  | cons m rest =>
    cases hFirst : m args with
    | false =>
      have hRed : SimplePolicy.reduce SimplePolicy.all ((m :: rest).map fun f => f args) =
          SimplePolicy.reduceTail SimplePolicy.all false (rest.map fun f => f args) := by
        simp [SimplePolicy.reduce, SimplePolicy.all, hFirst]
      rw [hRed, reduceTail_all_false]
      constructor
      · intro h; cases h
      · intro h; have := h m (List.mem_cons_self ..); rw [hFirst] at this; cases this
    | true =>
      have hRed : SimplePolicy.reduce SimplePolicy.all ((m :: rest).map fun f => f args) =
          SimplePolicy.reduceTail SimplePolicy.all true (rest.map fun f => f args) := by
        simp [SimplePolicy.reduce, SimplePolicy.all, hFirst]
      rw [hRed, reduceTail_all_true_iff]
      simp only [List.mem_cons, forall_eq_or_imp, hFirst, true_and]
      constructor
      · intro hAll f hMem
        exact hAll (f args) (List.mem_map_of_mem hMem)
      · intro hAll b hMem
        rcases List.mem_map.mp hMem with ⟨f, hF, rfl⟩
        exact hAll f hF

end SimpleGeneric

/-- Arity-safe, total, monad-free short-form CLOS generic function backed
directly by `LeanPoo.Object.Multimethod` and `SimplePolicy`. -/
structure SimpleGeneric (Args Item Result : Type) where
  generic : Multimethod Args (SimpleGeneric.Entry Args Item Result) Result
  arityValid : ∀ args, (generic.precedence args).length = generic.arity

namespace SimpleGeneric

/-- Prototype mixin over a `SimpleGeneric` (`self [proto ...]`). -/
abbrev Mixin (Args Item Result : Type) :=
  Proto (SimpleGeneric Args Item Result)
        (SimpleGeneric Args Item Result)
        (SimpleGeneric Args Item Result)

/-- Combine selected C4 contributions under a `SimplePolicy`. -/
def combine {Args Item Acc Result : Type}
    (policy : SimplePolicy Item Acc Result)
    (contributions : Array (Entry Args Item Result)) (args : Args) : Result :=
  let methods := contributions.toList.foldr
    (fun entry acc => acc.prepend entry)
    ({} : Methods Args Item Result)
  effective policy methods args

/-- Unary functional short-form CLOS generic over `[C4Dispatch α]`. -/
def unary {α Item Acc Result : Type} [C4Dispatch α]
    (policy : SimplePolicy Item Acc Result) : SimpleGeneric α Item Result where
  generic :=
    { arity := 1
      precedence := fun a => [C4Dispatch.precedence a]
      combine := combine policy }
  arityValid := fun _ => rfl

/-- Binary functional short-form CLOS generic over `[C4Dispatch α]` × `[C4Dispatch β]`. -/
def binary {α β Item Acc Result : Type} [C4Dispatch α] [C4Dispatch β]
    (policy : SimplePolicy Item Acc Result) : SimpleGeneric (α × β) Item Result where
  generic :=
    { arity := 2
      precedence := fun p => [C4Dispatch.precedence p.1, C4Dispatch.precedence p.2]
      combine := combine policy }
  arityValid := fun _ => rfl

/-- Total C4 dispatch evaluation under `SimplePolicy`. -/
def eval {Args Item Result : Type} (g : SimpleGeneric Args Item Result) (args : Args) : Result :=
  let candidates := g.generic.candidatesFor (g.generic.precedence args)
  let methods := MethodCandidate.select candidates args
  g.generic.combine methods args

/-- Total `SimpleGeneric.eval` agrees identically with `Multimethod.referenceCall`. -/
theorem eval_eq_referenceCall {Args Item Result : Type}
    (g : SimpleGeneric Args Item Result) (args : Args) :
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

/-- Adapt `SimpleGeneric.eval` into a stateless executor for orthogonal wrapping
by `LeanPoo.Functional.DeclarativeMetadata.Contract.invoke`. -/
def asExecutor {Args Item Result Error : Type} (g : SimpleGeneric Args Item Result) :
    Args → Except Error (Result × Unit) :=
  fun args => .ok (g.eval args, ())

/-- Compose an open list of `SimpleGeneric.Mixin`s via `MOP.stackProto`. -/
def extend {Args Item Result : Type} (base : SimpleGeneric Args Item Result)
    (mixins : List (Mixin Args Item Result)) : SimpleGeneric Args Item Result :=
  stackProto mixins base

theorem extend_nil {Args Item Result : Type} (base : SimpleGeneric Args Item Result) :
    base.extend [] = base := rfl

end SimpleGeneric

/-- Unary short-form `item` mixin on prototype `proto`. -/
def item1 {α Item Result : Type} [C4Dispatch α]
    (proto : String) (body : α → Item) :
    SimpleGeneric.Mixin α Item Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on1 proto) (.always (.item body))
          cache := {} } }

/-- Unary short-form `:around` mixin on prototype `proto`. -/
def aroundSimple1 {α Item Result : Type} [C4Dispatch α]
    (proto : String) (body : Generic.SubMethod α Result) :
    SimpleGeneric.Mixin α Item Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on1 proto) (.always (.around body))
          cache := {} } }

/-- Binary short-form `item` mixin on `(first, second)`. -/
def item2 {α β Item Result : Type} [C4Dispatch α] [C4Dispatch β]
    (first second : String) (body : (α × β) → Item) :
    SimpleGeneric.Mixin (α × β) Item Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on2 first second) (.always (.item body))
          cache := {} } }

/-- Binary value-guarded short-form `item` mixin on `(first, second)`. -/
def itemWhen2 {α β Item Result : Type} [C4Dispatch α] [C4Dispatch β]
    (first second : String) (predicate : (α × β) → Bool) (body : (α × β) → Item) :
    SimpleGeneric.Mixin (α × β) Item Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on2 first second) (.when predicate (.item body))
          cache := {} } }

/-- Binary short-form `:around` mixin on `(first, second)`. -/
def aroundSimple2 {α β Item Result : Type} [C4Dispatch α] [C4Dispatch β]
    (first second : String) (body : Generic.SubMethod (α × β) Result) :
    SimpleGeneric.Mixin (α × β) Item Result :=
  fun _ super =>
    { super with
      generic :=
        { super.generic with
          index := super.generic.index.prepend (on2 first second) (.always (.around body))
          cache := {} } }

end LeanPoo.Object.MOP
