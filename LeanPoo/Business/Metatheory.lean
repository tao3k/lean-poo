import LeanPoo.Business.Syntax
import LeanPoo.Business.Projection

/-!
  Formal Scientific Metatheory of the POO-Based Lean-Prolog Declarative DSL
  (`LeanPoo.Business.Metatheory`).

  Establishes the mathematical foundations and metatheoretic soundness of
  `LeanPoo.Business.{Interface,Combinators,Projection,Syntax}` strictly inside
  the Lean 4 kernel (`0 sorryAx`, `0 native_decide`, zero SMT in the TCB):

  1. **Behavioral Refinement Preorder (`BusinessRefines`) & Trace Simulation**:
     Proves that `BusinessRefines` is a preorder (`refl`, `trans`), induces
     exact `AuthorizedTrace` inclusion (`trace_inclusion`), transfers arbitrary
     trace properties in O(1) (`transfers_trace_property`), and structurally
     forbids Liskov precondition weakening (`cannot_bypass_parent_sealedGuards`).
  2. **Monotonicity & Zero-Brittleness Conservative Extension**:
     Classifies DSL mixins (`PolicyMixin`, `ConservativeMixin`) and proves that
     arbitrary finite stacks of `sealed_guard:`, `idempotency:`, `threat:`, and
     `contract:` clauses preserve `inv`, `transition`, and `isSealedConsistent`
     with O(1) certificate reuse—mathematically eliminating solver brittleness
     on policy evolution.
  3. **Meet-Semilattice Laws of Horn-Clause `sealed_rule` Composition**:
     Unlike imperative OOP method overrides, declarative `sealed_rule` guards
     are commutative (`sealedGuard_comm`), associative (`sealedGuard_assoc`),
     idempotent (`sealedGuard_idem`), bounded by `True`/`False` identity and
     absorber elements, and faithfully preserve Horn-clause conjunction under
     macro elaboration (`sealed_rule_horn_conjunction_eq`).
  4. **Prolog Forward–Backward Duality**:
     Proves the exact logical duality between forward kernel invariant proofs
     and backward goal-directed Prolog resolution (`refuteBusinessThreats`):
     - Forward Proof ⇒ Backward Resolution can NEVER refute
       (`prolog_duality_proof_precludes_refutation`).
     - Backward Refutation ⇒ NO inductive safety invariant can exist, proving
       zero spurious counterexamples (`prolog_duality_refutation_precludes_inductive_inv`).
     - Refinement preserves forward–backward non-refutability
       (`prolog_duality_refinement_preserves_nonrefutability`).
  5. **Non-Vacuity Witness**:
     Proves that declarative `business_refine` specifications neither collapse
     to `False` nor admit policy violations (`dsl_non_vacuity_witness`).
-/

namespace LeanPoo.Business.Metatheory

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Business
open scoped LeanPoo.Business.Syntax

/-! ## 1. Behavioral Refinement Preorder & Trace Simulation -/

/-- Behavioral refinement preorder between a derived `child` specification and
its `parent` prototype:
- `inv_implies`: `child`'s state invariant is at least as strong as `parent`'s;
- `auth_antitone`: `child` can only narrow (never weaken) `authorized` effects;
- `trans_antitone`: `child` can only narrow (never widen) state transitions;
- `threat_monotone`: `child` preserves every adversarial `ThreatGoal` of `parent`. -/
structure BusinessRefines {State Effect : Type}
    (child parent : BusinessSpec State Effect) : Prop where
  inv_implies : ∀ s, child.protocol.inv s → parent.protocol.inv s
  auth_antitone : ∀ s e, child.protocol.authorized s e → parent.protocol.authorized s e
  trans_antitone : ∀ s e s',
    child.protocol.transition s e s' → parent.protocol.transition s e s'
  threat_monotone : ∀ s,
    parent.anyThreatActive s = true → child.anyThreatActive s = true

theorem BusinessRefines.refl {State Effect : Type}
    (spec : BusinessSpec State Effect) :
    BusinessRefines spec spec where
  inv_implies _ h := h
  auth_antitone _ _ h := h
  trans_antitone _ _ _ h := h
  threat_monotone _ h := h

theorem BusinessRefines.trans {State Effect : Type}
    {a b c : BusinessSpec State Effect}
    (hab : BusinessRefines a b) (hbc : BusinessRefines b c) :
    BusinessRefines a c where
  inv_implies s h := hbc.inv_implies s (hab.inv_implies s h)
  auth_antitone s e h := hbc.auth_antitone s e (hab.auth_antitone s e h)
  trans_antitone s e s' h := hbc.trans_antitone s e s' (hab.trans_antitone s e s' h)
  threat_monotone s h := hab.threat_monotone s (hbc.threat_monotone s h)

/-- **Trace Simulation / Inclusion Theorem**: every authorized trace admissible
under a refined `child` specification is simultaneously a valid authorized trace
of its `parent` specification. -/
theorem BusinessRefines.trace_inclusion {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent) :
    ∀ {s0 s1 : State} {tr : List Effect},
      AuthorizedTrace child.protocol.toEffectSystem s0 tr s1 →
      AuthorizedTrace parent.protocol.toEffectSystem s0 tr s1
  | _, _, _, .nil s => AuthorizedTrace.nil (S := parent.protocol.toEffectSystem) s
  | _, _, _, .step hAuth hTrans hRest =>
      AuthorizedTrace.step (S := parent.protocol.toEffectSystem)
        (hRef.auth_antitone _ _ hAuth) (hRef.trans_antitone _ _ _ hTrans)
        (hRef.trace_inclusion hRest)

/-- **Universal O(1) Safety & Trace-Property Transfer**: any behavioral trace
property `P` proved for `parent` automatically holds for every `child` refining
`parent` with zero re-proof of base transitions. -/
theorem BusinessRefines.transfers_trace_property {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    (P : State → List Effect → State → Prop)
    (hParent : ∀ s0 tr s1,
      AuthorizedTrace parent.protocol.toEffectSystem s0 tr s1 → P s0 tr s1)
    {s0 s1 : State} {tr : List Effect}
    (hChild : AuthorizedTrace child.protocol.toEffectSystem s0 tr s1) :
    P s0 tr s1 :=
  hParent s0 tr s1 (hRef.trace_inclusion hChild)

/-- **Universal O(1) 2-Trace Hyperproperty Transfer**: any relational 2-trace
property `R` (split-order non-arbitrage, commutativity, cross-tenant
non-interference) proved for `parent` transfers automatically to EVERY refined
`child` without re-proving a single transition (overcoming single-method
single-trace verifier limits). -/
theorem BusinessRefines.transfers_twoTrace_property {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    (R : TwoTraceProperty State Effect)
    (hParent : ∀ a0 trA a1 b0 trB b1,
      AuthorizedTrace parent.protocol.toEffectSystem a0 trA a1 →
      AuthorizedTrace parent.protocol.toEffectSystem b0 trB b1 →
      R a0 trA a1 b0 trB b1)
    {a0 a1 b0 b1 : State} {trA trB : List Effect}
    (hA : AuthorizedTrace child.protocol.toEffectSystem a0 trA a1)
    (hB : AuthorizedTrace child.protocol.toEffectSystem b0 trB b1) :
    R a0 trA a1 b0 trB b1 :=
  hParent a0 trA a1 b0 trB b1 (hRef.trace_inclusion hA) (hRef.trace_inclusion hB)

/-- **O(1) Cross-Tenant / Slice Non-Interference Transfer**: eliminates Dynamic
Frames (`Repr`/`reads`/`modifies`) boilerplate across arbitrarily deep policy
refinement stacks. -/
theorem BusinessRefines.preserves_nonInterference {State Effect Slice : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    (project : State → Slice) (disjoint : Effect → Prop)
    (hParent : SliceNonInterference parent project disjoint) :
    SliceNonInterference child project disjoint := by
  intro s0 tr s1 hTr hDisj
  exact hParent s0 tr s1 (hRef.trace_inclusion hTr) hDisj

/-- **O(1) Trace-Potential Bound Transfer**: any `TracePotentialBound`
(monotonic non-increasing potential, bounded loss/slippage, bounded resource
gain) proved for `parent` transfers automatically to EVERY refined `child`
prototype with zero re-proof. -/
theorem BusinessRefines.preserves_tracePotentialBound {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    (potential : State → Int) (maxGain : Int)
    (hParent : TracePotentialBound parent potential maxGain) :
    TracePotentialBound child potential maxGain := by
  intro s0 tr s1 hInv hTr
  exact hParent s0 tr s1 (hRef.inv_implies s0 hInv) (hRef.trace_inclusion hTr)

/-- **Structural Immunity to Liskov Precondition Weakening**: if `parent` is
sealed-consistent and `child` refines `parent`, then every authorized transition
of `child` MUST satisfy all `SealedGuard`s registered on `parent`. -/
theorem BusinessRefines.cannot_bypass_parent_sealedGuards {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    (hParentSealed : parent.isSealedConsistent)
    (s : State) (e : Effect)
    (hAuth : child.protocol.authorized s e) :
    allSealedGuardsHold parent.sealedGuards s e :=
  hParentSealed s e (hRef.auth_antitone s e hAuth)

/-! ## 2. Policy Mixin Algebra & Zero-Brittleness Conservative Extension -/

/-- A `BusinessMixin` is a sound `PolicyMixin` when every application refines
its inherited prototype regardless of late-bound `self`. -/
def PolicyMixin {State Effect : Type} (m : BusinessMixin State Effect) : Prop :=
  ∀ self inherited, BusinessRefines (m self inherited) inherited

/-- A `BusinessMixin` is a `ConservativeMixin` when it is a `PolicyMixin` that
preserves `protocol.inv` and `protocol.transition` identically and preserves
`isSealedConsistent`. -/
structure ConservativeMixin {State Effect : Type}
    (m : BusinessMixin State Effect) : Prop where
  refines : PolicyMixin m
  preserves_inv : ∀ self inherited, (m self inherited).protocol.inv = inherited.protocol.inv
  preserves_trans : ∀ self inherited,
    (m self inherited).protocol.transition = inherited.protocol.transition
  preserves_sealed : ∀ self inherited,
    inherited.isSealedConsistent → (m self inherited).isSealedConsistent

theorem identity_policyMixin {State Effect : Type} :
    PolicyMixin (identity : BusinessMixin State Effect) :=
  fun _ inherited => BusinessRefines.refl inherited

theorem compose_policyMixin {State Effect : Type}
    {m2 m1 : BusinessMixin State Effect}
    (h2 : PolicyMixin m2) (h1 : PolicyMixin m1) :
    PolicyMixin (compose m2 m1) :=
  fun self inherited =>
    BusinessRefines.trans (h2 self (m1 self inherited)) (h1 self inherited)

theorem withSealedGuard_conservative {State Effect : Type}
    (g : SealedGuard State Effect) :
    ConservativeMixin (withSealedGuard g) where
  refines _ inherited :=
    { inv_implies := fun _ h => h
      auth_antitone := fun _ _ h => h.1
      trans_antitone := fun _ _ _ h => h
      threat_monotone := fun _ h => h }
  preserves_inv _ _ := rfl
  preserves_trans _ _ := rfl
  preserves_sealed _ inherited hSealed := by
    intro s e hAuth
    exact ⟨hAuth.2, hSealed s e hAuth.1⟩

theorem withIdempotency_conservative {State Effect Key : Type}
    (law : IdempotencyLaw State Effect Key) :
    ConservativeMixin (withIdempotency law) :=
  withSealedGuard_conservative _

theorem withObservation_conservative {State Effect Obs Ref : Type}
    (law : ObservationLaw State Effect Obs Ref) :
    ConservativeMixin (withObservation law) :=
  withSealedGuard_conservative _

theorem withForbid_conservative {State Effect : Type}
    (name : String) (forbid : State → Effect → Prop) (reason : String := "") :
    ConservativeMixin (withForbid name forbid reason) :=
  withSealedGuard_conservative _

theorem withThreat_conservative {State Effect : Type}
    (t : ThreatGoal State) :
    ConservativeMixin (withThreat (Effect := Effect) t) where
  refines _ inherited :=
    { inv_implies := fun _ h => h
      auth_antitone := fun _ _ h => h
      trans_antitone := fun _ _ _ h => h
      threat_monotone := fun s h => withThreat_anyThreatActive_monotone inherited t s h }
  preserves_inv _ _ := rfl
  preserves_trans _ _ := rfl
  preserves_sealed _ _ hSealed := hSealed

theorem withAssumeGuarantee_conservative {State Effect : Type}
    (assumes guarantees : List String) :
    ConservativeMixin (withAssumeGuarantee (State := State) (Effect := Effect) assumes guarantees) where
  refines _ _ :=
    { inv_implies := fun _ h => h
      auth_antitone := fun _ _ h => h
      trans_antitone := fun _ _ _ h => h
      threat_monotone := fun _ h => h }
  preserves_inv _ _ := rfl
  preserves_trans _ _ := rfl
  preserves_sealed _ _ hSealed := hSealed

theorem withStrengthenedInv_policyMixin {State Effect : Type}
    (extraInv : State → Prop)
    (stepFilter : State → Effect → State → Prop)
    (hExtra : ∀ s e s', extraInv s → stepFilter s e s' → extraInv s') :
    PolicyMixin (withStrengthenedInv extraInv stepFilter hExtra) :=
  fun _ _ =>
    { inv_implies := fun _ h => h.1
      auth_antitone := fun _ _ h => h
      trans_antitone := fun _ _ _ h => h.1
      threat_monotone := fun _ h => h }

theorem withConservation_policyMixin {State Effect : Type}
    (law : ConservationLaw State) (targetTotal : Int) :
    PolicyMixin (withConservation (Effect := Effect) law targetTotal) :=
  fun _ _ =>
    { inv_implies := fun _ h => h.1
      auth_antitone := fun _ _ h => h
      trans_antitone := fun _ _ _ h => h.1
      threat_monotone := fun _ h => h }

theorem withLifecycle_policyMixin {State Effect Phase : Type}
    (law : LifecycleLaw State Phase) :
    PolicyMixin (withLifecycle (Effect := Effect) law) :=
  fun _ _ =>
    { inv_implies := fun _ h => h.1
      auth_antitone := fun _ _ h => h
      trans_antitone := fun _ _ _ h => h.1
      threat_monotone := fun _ h => h }

/-- Every finite stack of `PolicyMixin`s refines its base `BusinessSpec`. -/
theorem stackBusinessMixins_refines {State Effect : Type}
    (ms : List (BusinessMixin State Effect))
    (hMs : ∀ m, m ∈ ms → PolicyMixin m)
    (base : BusinessSpec State Effect) :
    BusinessRefines (stackBusinessMixins ms base) base := by
  have hFold : PolicyMixin (ms.foldr compose identity) := by
    induction ms with
    | nil => exact identity_policyMixin
    | cons m rest ih =>
        exact compose_policyMixin
          (hMs m (List.mem_cons_self ..))
          (ih fun m' hm' => hMs m' (List.mem_cons_of_mem m hm'))
  exact hFold base base

/-- **Downward-Closed Forbid Dominance**: once a `withForbid` complement guard
is layered onto a base `BusinessSpec`, NO finite stack of `PolicyMixin`s can
ever authorize a forbidden `(s, e)` transition. -/
theorem forbid_dominates_any_refinement_stack {State Effect : Type}
    (base : BusinessSpec State Effect)
    (name : String) (forbid : State → Effect → Prop) (reason : String)
    (ms : List (BusinessMixin State Effect))
    (hMs : ∀ m, m ∈ ms → PolicyMixin m)
    (s : State) (e : Effect)
    (hForbid : forbid s e) :
    ¬ (stackBusinessMixins ms
        (applyBusinessMixin (withForbid name forbid reason) base)).protocol.authorized s e := by
  intro hAuth
  have hRef := stackBusinessMixins_refines ms hMs
    (applyBusinessMixin (withForbid name forbid reason) base)
  exact withForbid_blocks_forbidden base name forbid reason s e hForbid
    (hRef.auth_antitone s e hAuth)

/-- **Zero-Brittleness Conservative Extension Theorem**: any finite stack of
`ConservativeMixin`s (all four `business_refine` clauses: `sealed_guard:`,
`idempotency:`, `threat:`, `contract:`) preserves `protocol.inv` and
`protocol.transition` identically, preserves `isSealedConsistent`, and transfers
base safety across arbitrary traces without re-proving any base transition. -/
theorem stackBusinessMixins_conservative {State Effect : Type}
    (ms : List (BusinessMixin State Effect))
    (hMs : ∀ m, m ∈ ms → ConservativeMixin m)
    (base : BusinessSpec State Effect) :
    BusinessRefines (stackBusinessMixins ms base) base ∧
      (stackBusinessMixins ms base).protocol.inv = base.protocol.inv ∧
      (stackBusinessMixins ms base).protocol.transition = base.protocol.transition ∧
      (base.isSealedConsistent → (stackBusinessMixins ms base).isSealedConsistent) := by
  have hFold : ConservativeMixin (ms.foldr compose identity) := by
    induction ms with
    | nil =>
        exact
          { refines := identity_policyMixin
            preserves_inv := fun _ _ => rfl
            preserves_trans := fun _ _ => rfl
            preserves_sealed := fun _ _ h => h }
    | cons m rest ih =>
        have hm := hMs m (List.mem_cons_self ..)
        have hRest := ih fun m' hm' => hMs m' (List.mem_cons_of_mem m hm')
        exact
          { refines := compose_policyMixin hm.refines hRest.refines
            preserves_inv := fun self inh =>
              (hm.preserves_inv self _).trans (hRest.preserves_inv self inh)
            preserves_trans := fun self inh =>
              (hm.preserves_trans self _).trans (hRest.preserves_trans self inh)
            preserves_sealed := fun self inh hS =>
              hm.preserves_sealed self _ (hRest.preserves_sealed self inh hS) }
  exact ⟨hFold.refines base base,
         hFold.preserves_inv base base,
         hFold.preserves_trans base base,
         hFold.preserves_sealed base base⟩

/-! ## 3. Meet-Semilattice Laws of Declarative Horn-Clause `sealed_rule`s -/

/-- **Commutativity (Order-Independence)**: unlike imperative OOP overrides,
stacking two `SealedGuard`s in either order induces logically equivalent
authorization predicates. -/
theorem sealedGuard_comm {State Effect : Type}
    (base : BusinessSpec State Effect)
    (g1 g2 : SealedGuard State Effect)
    (s : State) (e : Effect) :
    (stackBusinessMixins [withSealedGuard g1, withSealedGuard g2] base).protocol.authorized s e ↔
    (stackBusinessMixins [withSealedGuard g2, withSealedGuard g1] base).protocol.authorized s e := by
  constructor
  · intro ⟨⟨hBase, h2⟩, h1⟩
    exact ⟨⟨hBase, h1⟩, h2⟩
  · intro ⟨⟨hBase, h1⟩, h2⟩
    exact ⟨⟨hBase, h2⟩, h1⟩

/-- **Associativity**: grouping three `SealedGuard` compositions left-nested
vs right-nested induces logically equivalent authorization predicates. -/
theorem sealedGuard_assoc {State Effect : Type}
    (base : BusinessSpec State Effect)
    (g1 g2 g3 : SealedGuard State Effect)
    (s : State) (e : Effect) :
    (applyBusinessMixin (withSealedGuard g1)
      (stackBusinessMixins [withSealedGuard g2, withSealedGuard g3] base)).protocol.authorized s e ↔
    (stackBusinessMixins [withSealedGuard g1, withSealedGuard g2]
      (applyBusinessMixin (withSealedGuard g3) base)).protocol.authorized s e := by
  constructor
  · intro ⟨⟨⟨hBase, h3⟩, h2⟩, h1⟩
    exact ⟨⟨⟨hBase, h3⟩, h2⟩, h1⟩
  · intro ⟨⟨⟨hBase, h3⟩, h2⟩, h1⟩
    exact ⟨⟨⟨hBase, h3⟩, h2⟩, h1⟩

/-- **Idempotence (Duplicate Rule Absorption)**: stacking the same `SealedGuard`
twice is logically equivalent to stacking it once. -/
theorem sealedGuard_idem {State Effect : Type}
    (base : BusinessSpec State Effect)
    (g : SealedGuard State Effect)
    (s : State) (e : Effect) :
    (stackBusinessMixins [withSealedGuard g, withSealedGuard g] base).protocol.authorized s e ↔
    (applyBusinessMixin (withSealedGuard g) base).protocol.authorized s e := by
  constructor
  · intro ⟨⟨hBase, hG⟩, _⟩
    exact ⟨hBase, hG⟩
  · intro ⟨hBase, hG⟩
    exact ⟨⟨hBase, hG⟩, hG⟩

/-- **Top Identity Element**: the tautological Horn clause `sealed_rule ... :- True`
leaves authorization unchanged. -/
theorem sealedGuard_top_identity {State Effect : Type}
    (base : BusinessSpec State Effect) (s : State) (e : Effect) :
    let topRule : SealedGuard State Effect :=
      sealed_rule "top" (_s : State) (_e : Effect) :- True
    (applyBusinessMixin (withSealedGuard topRule) base).protocol.authorized s e ↔
    base.protocol.authorized s e := by
  dsimp only
  constructor
  · intro ⟨hBase, _⟩; exact hBase
  · intro hBase; exact ⟨hBase, trivial⟩

/-- **Bottom Absorber Element**: the contradictory Horn clause `sealed_rule ... :- False`
forbids every transition regardless of `base`. -/
theorem sealedGuard_bottom_absorbs {State Effect : Type}
    (base : BusinessSpec State Effect) (s : State) (e : Effect) :
    let botRule : SealedGuard State Effect :=
      sealed_rule "deny-all" (_s : State) (_e : Effect) :- False
    (applyBusinessMixin (withSealedGuard botRule) base).protocol.authorized s e ↔ False := by
  dsimp only
  constructor
  · intro ⟨_, hFalse⟩; exact hFalse
  · intro hFalse; exact False.elim hFalse

/-- **Exact Macro Desugaring Soundness**: a multi-premise `sealed_rule` macro
elaborates to the exact conjunction of its Horn premises. -/
theorem sealed_rule_horn_conjunction_eq {State Effect : Type}
    (P1 P2 P3 : State → Effect → Prop) (s : State) (e : Effect) :
    (sealed_rule "horn-3" (st : State) (ef : Effect)
      :- P1 st ef; P2 st ef; P3 st ef).admits s e ↔
    (P1 s e ∧ P2 s e ∧ P3 s e) :=
  Iff.rfl

/-- **Declarative `business_refine` Order-Independence**: swapping two
`sealed_guard:` clauses inside a `business_refine` block yields logically
equivalent authorization predicates and identical `inv`/`transition`. -/
theorem business_refine_sealed_guard_order_independent {State Effect : Type}
    (base : BusinessSpec State Effect)
    (g1 g2 : SealedGuard State Effect)
    (s : State) (e : Effect) :
    let spec12 := business_refine base where
      sealed_guard: g1
      sealed_guard: g2
    let spec21 := business_refine base where
      sealed_guard: g2
      sealed_guard: g1
    spec12.protocol.authorized s e ↔ spec21.protocol.authorized s e :=
  sealedGuard_comm base g1 g2 s e

/-! ## 4. Prolog Forward–Backward Duality (Kernel Proof ↔ Goal-Directed Resolution) -/

/-- Alignment relation stating that a finite/executable `BackwardSystem` obeys
the initial invariant, authorization guard, and transition relation of a
`BusinessSpec`. -/
structure BackwardAligned {S A : Type}
    (spec : BusinessSpec S A) (sys : BackwardSystem S A) : Prop where
  init_inv : ∀ s, sys.isInit s = true → spec.protocol.inv s
  step_authorized : ∀ s a s', sys.stepRel s a s' → spec.protocol.authorized s a
  step_transition : ∀ s a s', sys.stepRel s a s' → spec.protocol.transition s a s'

/-- Every state reachable in an aligned `BackwardSystem` satisfies `spec.protocol.inv`. -/
theorem backwardAligned_reachable_inv {S A : Type}
    (spec : BusinessSpec S A) (sys : BackwardSystem S A)
    (hAlign : BackwardAligned spec sys)
    {s : S} (hReach : Reachable sys.isInit sys.stepRel s) :
    spec.protocol.inv s := by
  induction hReach with
  | init hInit => exact hAlign.init_inv _ hInit
  | step _ hStep ih =>
      exact spec.protocol.step_sound _ _ _ ih
        (hAlign.step_authorized _ _ _ hStep)
        (hAlign.step_transition _ _ _ hStep)

/-- **Prolog Duality Theorem I (Forward Proof Precludes Backward Refutation)**:
if `spec.protocol.inv` rules out every `threat_query ?-` state, then backward
goal-directed resolution (`refuteBusinessThreats`) can NEVER synthesize a
counterexample trace for any search depth or state universe. -/
theorem prolog_duality_proof_precludes_refutation {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A) (sys : BackwardSystem S A)
    (hAlign : BackwardAligned spec sys)
    (hSafe : ∀ s, spec.protocol.inv s → spec.anyThreatActive s = false)
    (states : List S) (maxDepth maxExpanded : Nat) (tr : AttackTrace S A) :
    refuteBusinessThreats spec sys states maxDepth maxExpanded ≠ .refuted tr := by
  intro hRefuted
  have hNotSafe := refuteBusinessThreats_disproves_safety spec sys states maxDepth maxExpanded tr hRefuted
  apply hNotSafe
  intro s hReach
  exact hSafe s (backwardAligned_reachable_inv spec sys hAlign hReach)

/-- **Prolog Duality Theorem II (Backward Refutation Precludes Any Inductive
Safety Invariant — Zero Spurious Counterexamples)**: whenever
`refuteBusinessThreats` returns `.refuted tr`, NO inductive invariant `I`
separating `sys.isInit` from `spec.anyThreatActive` can exist. This formally
eliminates spurious counterexamples (cf. `dafny#1628`). -/
theorem prolog_duality_refutation_precludes_inductive_inv {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A) (sys : BackwardSystem S A)
    (states : List S) (maxDepth maxExpanded : Nat) (tr : AttackTrace S A)
    (hRefuted : refuteBusinessThreats spec sys states maxDepth maxExpanded = .refuted tr) :
    ¬ ∃ I : S → Prop,
        (∀ s, sys.isInit s = true → I s) ∧
        (∀ s a s', I s → sys.stepRel s a s' → I s') ∧
        (∀ s, I s → spec.anyThreatActive s = false) := by
  rintro ⟨I, hInit, hInd, hDisjoint⟩
  have hNotSafe := refuteBusinessThreats_disproves_safety spec sys states maxDepth maxExpanded tr hRefuted
  apply hNotSafe
  intro s hReach
  have hInvS : I s := by
    induction hReach with
    | init hi => exact hInit _ hi
    | step _ hs ih => exact hInd _ _ _ ih hs
  exact hDisjoint s hInvS

/-- **Prolog Duality Theorem III (Refinement Preserves Non-Refutability)**:
if `child` refines `parent`, `sys` is aligned with `child`, and `parent`'s
invariant already rules out `child`'s threats, then `child` inherits backward
non-refutability with zero re-proof. -/
theorem prolog_duality_refinement_preserves_nonrefutability {S A : Type} [DecidableEq S]
    {child parent : BusinessSpec S A} (sys : BackwardSystem S A)
    (hRef : BusinessRefines child parent)
    (hAlign : BackwardAligned child sys)
    (hParentSafe : ∀ s, parent.protocol.inv s → child.anyThreatActive s = false)
    (states : List S) (maxDepth maxExpanded : Nat) (tr : AttackTrace S A) :
    refuteBusinessThreats child sys states maxDepth maxExpanded ≠ .refuted tr :=
  prolog_duality_proof_precludes_refutation child sys hAlign
    (fun s hChildInv => hParentSafe s (hRef.inv_implies s hChildInv))
    states maxDepth maxExpanded tr

/-! ## 5. Constructive Non-Vacuity Witness (Separation from `False` Collapse) -/

private def nonVacuousBase : BusinessSpec Nat Nat where
  name := "non-vacuous-counter"
  protocol :=
    { inv := fun s => s ≤ 10
      authorized := fun s e => s + e ≤ 10
      transition := fun s e s' => s' = s + e
      step_sound := fun _ _ _ _ hAuth hTrans => by omega }

private def nonVacuousSpec : BusinessSpec Nat Nat :=
  business_refine nonVacuousBase where
    sealed_guard: (sealed_rule "positive-bounded-step" (_s : Nat) (e : Nat)
      :- 1 ≤ e; e ≤ 5)
    threat: (threat_query "overflow" (s : Nat) ?- decide (10 < s))

/-- **Non-Vacuity & Separation Theorem**: a declarative `business_refine`
specification simultaneously admits valid legal transitions, rejects forbidden
transitions, preserves `isSealedConsistent`, and enforces `inv` across all
authorized traces—proving safety is nontrivial and not caused by `False` collapse. -/
theorem dsl_non_vacuity_witness :
    (∃ s e, nonVacuousSpec.protocol.authorized s e) ∧
    (∃ s e, ¬ nonVacuousSpec.protocol.authorized s e) ∧
    nonVacuousSpec.isSealedConsistent ∧
    (∀ s0 s1 tr, nonVacuousSpec.protocol.inv s0 →
      AuthorizedTrace nonVacuousSpec.protocol.toEffectSystem s0 tr s1 →
      nonVacuousSpec.protocol.inv s1) := by
  refine ⟨⟨0, 3, by change (0 + 3 ≤ 10) ∧ (1 ≤ 3 ∧ 3 ≤ 5); omega⟩,
    ⟨0, 8, by change ¬ ((0 + 8 ≤ 10) ∧ (1 ≤ 8 ∧ 8 ≤ 5)); omega⟩,
    ?_, ?_⟩
  · intro s e hAuth
    exact ⟨hAuth.2, trivial⟩
  · intro s0 s1 tr hInit hTr
    exact nonVacuousSpec.trace_sound hInit hTr

end LeanPoo.Business.Metatheory
