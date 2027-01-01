import LeanPoo.Business.Interface

/-!
  Functional Prototype Combinators & Incremental Proof-Reuse Theorems
  (`LeanPoo.Business.Combinators`).

  Provides monotonic POO mixins over `BusinessSpec State Effect` that delegate
  all transition/guard semantics directly to `LeanPoo.Proof.Protocol`:

  - `withSealedGuard`: tightens authorization via `Protocol.guardMixin`
    (`contract-and`) while automatically preserving `step_sound`,
    `isSealedConsistent`, and `trace_sound` with zero re-proof of base steps.
  - `withIdempotency`: enforces replay rejection for any executed request key.
  - `withStrengthenedInv` / `withConservation`: conjoins inductive state
    invariants via `Protocol.strengthenInvMixin`.
  - `withThreat`: `$appendOnly` adversarial red-team oracle accumulation.
  - `withAssumeGuarantee`: `$appendOnly` cross-service contract obligations.

  Every theorem is kernel-checked (`0 sorryAx`, `0 native_decide`).
-/

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation

/-! ## 1. Monotonic Business Prototype Mixins -/

/-- Tighten a `BusinessSpec` with a non-bypassable `SealedGuard` via
`Protocol.guardMixin` (`contract-and`). -/
@[instance_reducible] def withSealedGuard {State Effect : Type}
    (g : SealedGuard State Effect) : BusinessMixin State Effect :=
  fun _ inherited =>
    { inherited with
      protocol := Protocol.applyMixin (Protocol.guardMixin g.admits) inherited.protocol
      sealedGuards := g :: inherited.sealedGuards }

/-- Tighten a `BusinessSpec` with an ordered list of `SealedGuard`s. -/
@[instance_reducible] def withSealedGuards {State Effect : Type}
    (guards : List (SealedGuard State Effect)) : BusinessMixin State Effect :=
  guards.foldr (fun g acc => compose (withSealedGuard g) acc) identity

/-- Enforce an `IdempotencyLaw` as a non-bypassable `SealedGuard`. -/
@[instance_reducible] def withIdempotency {State Effect Key : Type}
    (law : IdempotencyLaw State Effect Key) : BusinessMixin State Effect :=
  withSealedGuard
    { name := law.name
      admits := law.admits
      reason := s!"idempotency replay guard: {law.name}" }

/-- Conjoin an inductive state invariant and transition filter onto a
`BusinessSpec` via `Protocol.strengthenInvMixin`. -/
@[instance_reducible] def withStrengthenedInv {State Effect : Type}
    (extraInv : State → Prop)
    (stepFilter : State → Effect → State → Prop)
    (hExtra : ∀ s e s', extraInv s → stepFilter s e s' → extraInv s') :
    BusinessMixin State Effect :=
  fun _ inherited =>
    { inherited with
      protocol := Protocol.applyMixin
        (Protocol.strengthenInvMixin extraInv stepFilter hExtra) inherited.protocol }

/-- Attach a `ConservationLaw` enforcing `law.total s = targetTotal ∧ law.bound s`
on every authorized step. -/
@[instance_reducible] def withConservation {State Effect : Type}
    (law : ConservationLaw State) (targetTotal : Int) : BusinessMixin State Effect :=
  fun _ inherited =>
    { inherited with
      protocol := Protocol.applyMixin
        (Protocol.strengthenInvMixin
          (fun s => law.total s = targetTotal ∧ law.bound s)
          (fun s _ s' => law.stepConserved s s')
          (fun _ _ _ hInv hStep => ⟨hStep.1.trans hInv.1, hStep.2⟩))
        inherited.protocol
      conservation := law :: inherited.conservation }

/-- Append an adversarial `ThreatGoal` (`$appendOnly`: child prototypes inherit
every parent threat without modifying the verified `protocol`). -/
@[instance_reducible] def withThreat {State Effect : Type}
    (t : ThreatGoal State) : BusinessMixin State Effect :=
  fun _ inherited =>
    { inherited with threats := t :: inherited.threats }

/-- Append cross-service Assume-Guarantee obligations (`$appendOnly`). -/
@[instance_reducible] def withAssumeGuarantee {State Effect : Type}
    (assumes guarantees : List String) : BusinessMixin State Effect :=
  fun _ inherited =>
    { inherited with
      assumptions := inherited.assumptions ++ assumes
      guarantees := inherited.guarantees ++ guarantees }

/-! ## 2. Dictionary Commutativity, Non-Bypassability & Incremental Proof Reuse -/

/-- Composing any two `BusinessMixin`s commutes with `BusinessSpec.dictionaryBridge`. -/
theorem businessMixin_dictionary_commutes {State Effect : Type}
    (m2 m1 : BusinessMixin State Effect) :
    let bridge := BusinessSpec.dictionaryBridge (State := State) (Effect := Effect)
    bridge.toPrototype bridge bridge (compose m2 m1) =
      compose (bridge.toPrototype bridge bridge m2)
              (bridge.toPrototype bridge bridge m1) :=
  DictionaryBridge.toPrototype_compose _ _ _ _ _ _

/-- **Sealed Guard Non-Bypassability**: any authorized transition of a guarded
`BusinessSpec` MUST satisfy both the inherited authorization and `g.admits`. -/
theorem withSealedGuard_cannot_bypass {State Effect : Type}
    (base : BusinessSpec State Effect) (g : SealedGuard State Effect)
    (s : State) (e : Effect)
    (hAuth : (applyBusinessMixin (withSealedGuard g) base).protocol.authorized s e) :
    base.protocol.authorized s e ∧ g.admits s e :=
  hAuth

/-- Stacking `withSealedGuard` preserves `isSealedConsistent`: every previously
sealed guard AND the newly added guard hold on every authorized step. -/
theorem withSealedGuard_preserves_sealedConsistent {State Effect : Type}
    (base : BusinessSpec State Effect) (g : SealedGuard State Effect)
    (hBase : base.isSealedConsistent) :
    (applyBusinessMixin (withSealedGuard g) base).isSealedConsistent := by
  intro s e hAuth
  exact ⟨hAuth.2, hBase s e hAuth.1⟩

/-- **Incremental Proof Reuse (Single Sealed Guard)**: adding any `SealedGuard`
automatically transfers the base invariant across arbitrary finite
`AuthorizedTrace`s with ZERO re-proof of base transitions. -/
theorem withSealedGuard_trace_sound {State Effect : Type}
    (base : BusinessSpec State Effect) (g : SealedGuard State Effect)
    {s0 s1 : State} {tr : List Effect}
    (hInit : base.protocol.inv s0)
    (hTr : AuthorizedTrace (applyBusinessMixin (withSealedGuard g) base).protocol.toEffectSystem
      s0 tr s1) :
    base.protocol.inv s1 :=
  (applyBusinessMixin (withSealedGuard g) base).trace_sound hInit hTr

/-- Adding a list of `SealedGuard`s preserves the base invariant across all traces
and preserves `isSealedConsistent`. -/
theorem withSealedGuards_preserves_inv_field {State Effect : Type}
    (guards : List (SealedGuard State Effect)) (base : BusinessSpec State Effect) :
    (applyBusinessMixin (withSealedGuards guards) base).protocol.inv = base.protocol.inv := by
  induction guards with
  | nil => rfl
  | cons g gs ih =>
      exact ih

theorem withSealedGuards_trace_sound {State Effect : Type}
    (guards : List (SealedGuard State Effect)) (base : BusinessSpec State Effect)
    {s0 s1 : State} {tr : List Effect}
    (hInit : base.protocol.inv s0)
    (hTr : AuthorizedTrace (applyBusinessMixin (withSealedGuards guards) base).protocol.toEffectSystem
      s0 tr s1) :
    base.protocol.inv s1 := by
  have hInvEq := withSealedGuards_preserves_inv_field guards base
  have hInit' : (applyBusinessMixin (withSealedGuards guards) base).protocol.inv s0 := by
    rw [hInvEq]; exact hInit
  have hEnd := (applyBusinessMixin (withSealedGuards guards) base).trace_sound hInit' hTr
  rw [hInvEq] at hEnd
  exact hEnd

/-- **Idempotency Replay Refusal**: once a request key `k` is recorded in
`law.seenKeys s`, any effect carrying `reqKey e = some k` is provably rejected. -/
theorem withIdempotency_rejects_replay {State Effect Key : Type}
    (base : BusinessSpec State Effect) (law : IdempotencyLaw State Effect Key)
    (s : State) (e : Effect) (k : Key)
    (hKey : law.reqKey e = some k)
    (hSeen : law.seenKeys s k) :
    ¬ (applyBusinessMixin (withIdempotency law) base).protocol.authorized s e := by
  intro hAuth
  have hAdmits : law.admits s e := hAuth.2
  unfold IdempotencyLaw.admits at hAdmits
  rw [hKey] at hAdmits
  exact hAdmits hSeen

/-- Incremental proof reuse for `withIdempotency`. -/
theorem withIdempotency_trace_sound {State Effect Key : Type}
    (base : BusinessSpec State Effect) (law : IdempotencyLaw State Effect Key)
    {s0 s1 : State} {tr : List Effect}
    (hInit : base.protocol.inv s0)
    (hTr : AuthorizedTrace (applyBusinessMixin (withIdempotency law) base).protocol.toEffectSystem
      s0 tr s1) :
    base.protocol.inv s1 :=
  withSealedGuard_trace_sound base _ hInit hTr

/-- Adding a `ThreatGoal` leaves the verified `protocol` definitionally unchanged. -/
theorem withThreat_preserves_protocol {State Effect : Type}
    (base : BusinessSpec State Effect) (t : ThreatGoal State) :
    (applyBusinessMixin (withThreat t) base).protocol = base.protocol := rfl

/-- `$appendOnly` monotonicity for inherited threats: every parent threat
remains active in any child extended with `withThreat`. -/
theorem withThreat_appendOnly {State Effect : Type}
    (base : BusinessSpec State Effect) (t old : ThreatGoal State)
    (hMem : old ∈ base.threats) :
    old ∈ (applyBusinessMixin (withThreat t) base).threats :=
  List.mem_cons_of_mem t hMem

/-- If any parent threat fires in state `s`, `anyThreatActive` still fires after
adding a new child threat via `withThreat`. -/
theorem withThreat_anyThreatActive_monotone {State Effect : Type}
    (base : BusinessSpec State Effect) (t : ThreatGoal State) (s : State)
    (hBase : base.anyThreatActive s = true) :
    (applyBusinessMixin (withThreat t) base).anyThreatActive s = true := by
  unfold BusinessSpec.anyThreatActive at hBase ⊢
  simp [applyBusinessMixin, withThreat, hBase]

/-- Adding cross-service Assume-Guarantee obligations leaves `protocol` unchanged. -/
theorem withAssumeGuarantee_preserves_protocol {State Effect : Type}
    (base : BusinessSpec State Effect) (assumes guarantees : List String) :
    (applyBusinessMixin (withAssumeGuarantee assumes guarantees) base).protocol =
      base.protocol := rfl

/-- Adding a `ConservationLaw` via `withConservation` guarantees both the base
invariant and exact total conservation across arbitrary finite `AuthorizedTrace`s. -/
theorem withConservation_trace_sound {State Effect : Type}
    (base : BusinessSpec State Effect) (law : ConservationLaw State) (targetTotal : Int)
    {s0 s1 : State} {tr : List Effect}
    (hInitBase : base.protocol.inv s0)
    (hInitTotal : law.total s0 = targetTotal)
    (hInitBound : law.bound s0)
    (hTr : AuthorizedTrace (applyBusinessMixin (withConservation law targetTotal) base).protocol.toEffectSystem
      s0 tr s1) :
    base.protocol.inv s1 ∧ law.total s1 = targetTotal ∧ law.bound s1 := by
  have h := (applyBusinessMixin (withConservation law targetTotal) base).trace_sound
    ⟨hInitBase, hInitTotal, hInitBound⟩ hTr
  exact ⟨h.1, h.2.1, h.2.2⟩

end LeanPoo.Business
