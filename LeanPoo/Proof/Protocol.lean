import LeanPoo.Functional.TransformationResources
import LeanPoo.Prototype.MVP
import LeanPoo.Deriving.DictionaryCompiler

/-!
Record-style protocol prototypes over `LeanPoo.Functional.Transformation.EffectSystem`.

A `Protocol State Effect` bundles a state invariant, authorization predicate,
transition relation, and single-step soundness proof. Compiling it with
`derive_dictionary` makes protocol guards and invariant strengthenings
composable `LeanPoo.Prototype.Proto` mixins whose dictionary representation
commutes with `Prototype.compose`.
-/

namespace LeanPoo.Proof

open LeanPoo.Functional.Transformation
open LeanPoo.Prototype

universe u v

/-- Any state invariant preserved by every authorized single step of an
`EffectSystem` holds across every finite `AuthorizedTrace`. -/
theorem authorized_trace_preserves_invariant
    {S : EffectSystem.{u, v}}
    (Inv : S.State → Prop)
    (hStep : ∀ s e s', Inv s → S.Authorized s e → S.Transition s e s' → Inv s')
    {s0 s1 : S.State} {tr : List S.Effect}
    (hInit : Inv s0)
    (hTr : AuthorizedTrace S s0 tr s1) :
    Inv s1 := by
  induction hTr with
  | nil _ => exact hInit
  | step hAuth hTrans _ ih =>
      exact ih (hStep _ _ _ hInit hAuth hTrans)

/-- Concatenating two authorized traces preserves the invariant end-to-end. -/
theorem authorized_trace_compose_preserves_invariant
    {S : EffectSystem.{u, v}}
    (Inv : S.State → Prop)
    (hStep : ∀ s e s', Inv s → S.Authorized s e → S.Transition s e s' → Inv s')
    {a b c : S.State} {tr1 tr2 : List S.Effect}
    (hInit : Inv a)
    (h1 : AuthorizedTrace S a tr1 b)
    (h2 : AuthorizedTrace S b tr2 c) :
    Inv c :=
  authorized_trace_preserves_invariant Inv hStep hInit
    (authorized_trace_append h1 h2)

/-- Record-style prototype specification of a state-transition protocol. -/
class Protocol (State Effect : Type) where
  inv : State → Prop
  authorized : State → Effect → Prop
  transition : State → Effect → State → Prop
  step_sound : ∀ s e s', inv s → authorized s e → transition s e s' → inv s'

derive_dictionary Protocol

namespace Protocol

/-- Project a `Protocol` to a `LeanPoo.Functional.Transformation.EffectSystem`. -/
def toEffectSystem {State Effect : Type} (P : Protocol State Effect) :
    EffectSystem where
  State := State
  Effect := Effect
  Authorized := P.authorized
  Transition := P.transition

/-- Every `Protocol` preserves its invariant across arbitrary finite
`AuthorizedTrace`s without repeating trace induction per model. -/
theorem trace_sound
    {State Effect : Type} (P : Protocol State Effect)
    {s0 s1 : State} {tr : List Effect}
    (hInit : P.inv s0)
    (hTr : AuthorizedTrace P.toEffectSystem s0 tr s1) :
    P.inv s1 :=
  authorized_trace_preserves_invariant (S := P.toEffectSystem) P.inv P.step_sound hInit hTr

/-- Composing two authorized traces of a `Protocol` preserves its invariant. -/
theorem compose_trace_sound
    {State Effect : Type} (P : Protocol State Effect)
    {a b c : State} {tr1 tr2 : List Effect}
    (hInit : P.inv a)
    (h1 : AuthorizedTrace P.toEffectSystem a tr1 b)
    (h2 : AuthorizedTrace P.toEffectSystem b tr2 c) :
    P.inv c :=
  P.trace_sound hInit (authorized_trace_append h1 h2)

/-- A protocol mixin transforms an inherited `Protocol` while receiving the
final composed protocol as `self`. -/
abbrev Mixin (State Effect : Type) :=
  Proto (Protocol State Effect) (Protocol State Effect) (Protocol State Effect)

/-- Apply a single mixin to a base `Protocol`. -/
@[instance_reducible] def applyMixin {State Effect : Type}
    (mixin : Mixin State Effect) (base : Protocol State Effect) :
    Protocol State Effect :=
  mixin base base

/-- Apply an ordered list of mixins (most-specific first, matching C4/Scheme POO
precedence) onto a base `Protocol`. -/
@[instance_reducible] def stackMixins {State Effect : Type}
    (mixins : List (Mixin State Effect)) (base : Protocol State Effect) :
    Protocol State Effect :=
  applyMixin (mixins.foldr compose identity) base

theorem stackMixins_nil {State Effect : Type} (base : Protocol State Effect) :
    stackMixins [] base = base := rfl

/-- Tighten a protocol's authorization predicate with `extraGuard` while
preserving `step_sound` automatically. -/
@[instance_reducible] def guardMixin {State Effect : Type}
    (extraGuard : State → Effect → Prop) : Mixin State Effect :=
  fun _ inherited =>
    { inv := inherited.inv
      authorized := fun s e => inherited.authorized s e ∧ extraGuard s e
      transition := inherited.transition
      step_sound := fun s e s' hInv hAuth hTr =>
        inherited.step_sound s e s' hInv hAuth.1 hTr }

/-- Conjoin an additional inductive invariant `extraInv` onto an inherited
`Protocol`, narrowing transitions with `stepFilter` so `extraInv` is preserved
automatically without repeating base soundness proofs. -/
@[instance_reducible] def strengthenInvMixin
    {State Effect : Type}
    (extraInv : State → Prop)
    (stepFilter : State → Effect → State → Prop)
    (hExtra : ∀ s e s', extraInv s → stepFilter s e s' → extraInv s') :
    Mixin State Effect :=
  fun _ inherited =>
    { inv := fun s => inherited.inv s ∧ extraInv s
      authorized := inherited.authorized
      transition := fun s e s' => inherited.transition s e s' ∧ stepFilter s e s'
      step_sound := fun s e s' hInv hAuth hTr =>
        ⟨inherited.step_sound s e s' hInv.1 hAuth hTr.1,
         hExtra s e s' hInv.2 hTr.2⟩ }

/-- Guard-mixin composition commutes with `Protocol.dictionaryBridge` via
`DictionaryBridge.toPrototype_compose`. -/
theorem guard_mixin_dictionary_commutes
    {State Effect : Type}
    (g1 g2 : State → Effect → Prop) :
    let bridge := Protocol.dictionaryBridge (State := State) (Effect := Effect)
    bridge.toPrototype bridge bridge (compose (guardMixin g2) (guardMixin g1)) =
      compose (bridge.toPrototype bridge bridge (guardMixin g2))
              (bridge.toPrototype bridge bridge (guardMixin g1)) :=
  DictionaryBridge.toPrototype_compose _ _ _ _ _ _

/-- Stacking two guard mixins onto a base `Protocol` preserves the base
invariant across all traces whose steps satisfy both guards. -/
theorem guard_mixin_compose_trace_sound
    {State Effect : Type}
    (base : Protocol State Effect)
    (g1 g2 : State → Effect → Prop)
    {s0 s1 : State} {tr : List Effect}
    (hInit : base.inv s0)
    (hTr : AuthorizedTrace (stackMixins [guardMixin g2, guardMixin g1] base).toEffectSystem
      s0 tr s1) :
    base.inv s1 :=
  (stackMixins [guardMixin g2, guardMixin g1] base).trace_sound hInit hTr

/-- Independent product of two protocols over disjoint state spaces, interleaving
their effects while framing the untouched side. -/
@[instance_reducible] def product
    {S1 E1 S2 E2 : Type}
    (P1 : Protocol S1 E1) (P2 : Protocol S2 E2) :
    Protocol (S1 × S2) (E1 ⊕ E2) where
  inv := fun s => P1.inv s.1 ∧ P2.inv s.2
  authorized := fun s e =>
    match e with
    | .inl e1 => P1.authorized s.1 e1
    | .inr e2 => P2.authorized s.2 e2
  transition := fun s e s' =>
    match e with
    | .inl e1 => P1.transition s.1 e1 s'.1 ∧ s'.2 = s.2
    | .inr e2 => P2.transition s.2 e2 s'.2 ∧ s'.1 = s.1
  step_sound := by
    intro s e s' hInv hAuth hTr
    cases e with
    | inl e1 =>
        exact ⟨P1.step_sound s.1 e1 s'.1 hInv.1 hAuth hTr.1, hTr.2 ▸ hInv.2⟩
    | inr e2 =>
        exact ⟨hTr.2 ▸ hInv.1, P2.step_sound s.2 e2 s'.2 hInv.2 hAuth hTr.1⟩

/-- The product of two protocols automatically preserves both component
invariants across arbitrary interleaved traces. -/
theorem product_trace_sound
    {S1 E1 S2 E2 : Type}
    (P1 : Protocol S1 E1) (P2 : Protocol S2 E2)
    {s0 s1 : S1 × S2} {tr : List (E1 ⊕ E2)}
    (hInit : P1.inv s0.1 ∧ P2.inv s0.2)
    (hTr : AuthorizedTrace (P1.product P2).toEffectSystem s0 tr s1) :
    P1.inv s1.1 ∧ P2.inv s1.2 :=
  (P1.product P2).trace_sound hInit hTr

end Protocol

end LeanPoo.Proof
