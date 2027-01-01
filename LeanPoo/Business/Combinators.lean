import LeanPoo.Business.Interface
import LeanPoo.Verification.BackwardSearch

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
open LeanPoo.Verification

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

/-- Enforce any `ObservationLaw` as a non-bypassable `SealedGuard`. -/
@[instance_reducible] def withObservation {State Effect Obs Ref : Type}
    (law : ObservationLaw State Effect Obs Ref) : BusinessMixin State Effect :=
  withSealedGuard
    { name := law.name
      admits := law.admits
      reason := s!"observation admissibility guard: {law.name}" }

/-- Enforce a negative (complement) `forbid` predicate as a non-bypassable
`SealedGuard` (`¬ forbid s e`), downward-closed under arbitrary refinement. -/
@[instance_reducible] def withForbid {State Effect : Type}
    (name : String) (forbid : State → Effect → Prop) (reason : String := "") :
    BusinessMixin State Effect :=
  withSealedGuard
    { name := name
      admits := fun s e => ¬ forbid s e
      reason := reason }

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

/-- Attach a `LifecycleLaw` restricting every transition to declared legal edges
and making terminal phases (`law.isTerminal = true`) strictly irreversible. -/
@[instance_reducible] def withLifecycle {State Effect Phase : Type}
    (law : LifecycleLaw State Phase) : BusinessMixin State Effect :=
  fun _ inherited =>
    { inherited with
      protocol := Protocol.applyMixin
        (Protocol.strengthenInvMixin
          (fun _ => True)
          (fun s _ s' => law.stepValid s s')
          (fun _ _ _ _ _ => trivial))
        inherited.protocol }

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

/-- **General Observation Admissibility Rejection**: any effect whose
projected observation `obs` violates `law.admissible obs (law.reference s)` is
provably unauthorized under `withObservation law`. -/
theorem withObservation_rejects_inadmissible {State Effect Obs Ref : Type}
    (base : BusinessSpec State Effect)
    (law : ObservationLaw State Effect Obs Ref)
    (s : State) (e : Effect) (obs : Obs)
    (hObs : law.observe e = some obs)
    (hReject : ¬ law.admissible obs (law.reference s)) :
    ¬ (applyBusinessMixin (withObservation law) base).protocol.authorized s e := by
  intro hAuth
  have hAdmits : law.admits s e := hAuth.2
  unfold ObservationLaw.admits at hAdmits
  rw [hObs] at hAdmits
  exact hReject hAdmits

/-- Corollary for `ObservationLaw.agreement`: any mismatched observation
(context mismatch, stale version snapshot, etc.) is provably rejected. -/
theorem withObservation_agreement_rejects_mismatch {State Effect V : Type}
    (base : BusinessSpec State Effect)
    (name : String) (observe : Effect → Option V) (reference : State → V)
    (s : State) (e : Effect) (v : V)
    (hObs : observe e = some v) (hNe : v ≠ reference s) :
    ¬ (applyBusinessMixin
        (withObservation (ObservationLaw.agreement name observe reference)) base).protocol.authorized s e :=
  withObservation_rejects_inadmissible base _ s e v hObs hNe

/-- Corollary for `ObservationLaw.boundedDiff`: any observation whose absolute
deviation from `reference s` exceeds `maxDiff` is provably rejected. -/
theorem withObservation_boundedDiff_rejects_excess {State Effect : Type}
    (base : BusinessSpec State Effect)
    (name : String) (observe : Effect → Option Int) (reference : State → Int)
    (maxDiff : Nat) (s : State) (e : Effect) (obs : Int)
    (hObs : observe e = some obs) (hExcess : maxDiff < Int.natAbs (obs - reference s)) :
    ¬ (applyBusinessMixin
        (withObservation (ObservationLaw.boundedDiff name observe reference maxDiff)) base).protocol.authorized s e :=
  withObservation_rejects_inadmissible base _ s e obs hObs (by dsimp [ObservationLaw.boundedDiff]; omega)

/-- **Negative Guard Enforcement**: any `(s, e)` satisfying `forbid s e` is
provably unauthorized after applying `withForbid`. -/
theorem withForbid_blocks_forbidden {State Effect : Type}
    (base : BusinessSpec State Effect)
    (name : String) (forbid : State → Effect → Prop) (reason : String)
    (s : State) (e : Effect) (hForbid : forbid s e) :
    ¬ (applyBusinessMixin (withForbid name forbid reason) base).protocol.authorized s e := by
  intro hAuth
  exact hAuth.2 hForbid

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

/-- **Lifecycle Terminal Irreversibility**: once a state enters a terminal phase
(`law.isTerminal (law.phaseOf s0) = true`), EVERY state reachable along ANY
finite `AuthorizedTrace` under `withLifecycle law` stays locked in `law.phaseOf s0`. -/
theorem withLifecycle_terminal_irreversible {State Effect Phase : Type}
    (base : BusinessSpec State Effect) (law : LifecycleLaw State Phase) :
    ∀ {s0 s1 : State} {tr : List Effect},
      law.isTerminal (law.phaseOf s0) = true →
      AuthorizedTrace (applyBusinessMixin (withLifecycle law) base).protocol.toEffectSystem
        s0 tr s1 →
      law.phaseOf s1 = law.phaseOf s0
  | _, _, _, _, .nil _ => rfl
  | s0, _, _, hTerm, .step (middle := sm) _ hTrans hRest => by
      have hPhaseEq : law.phaseOf sm = law.phaseOf s0 := hTrans.2.2 hTerm
      have hTermNext : law.isTerminal (law.phaseOf sm) = true := by
        rw [hPhaseEq]; exact hTerm
      exact (withLifecycle_terminal_irreversible base law hTermNext hRest).trans hPhaseEq

/-! ## 3. Kernel-Verified Nonlinear Accounting Primitives (Zero SMT / Zero Matching Loops) -/

/-- Exact basis-point split `(net, fee)` with `fee = (amount * bps) / denom` and
`net = amount - fee`. Never loses or mints a single unit when `bps ≤ denom`. -/
def exactBasisPointSplit (amount bps denom : Nat) : Nat × Nat :=
  let fee := (amount * bps) / denom
  (amount - fee, fee)

/-- **Exact Conservation of Basis-Point Splits**: for any `amount`, `bps ≤ denom`,
and `0 < denom`, `net + fee = amount` holds universally inside Lean's kernel. -/
theorem exactBasisPointSplit_conserved (amount bps denom : Nat)
    (hPos : 0 < denom) (hLe : bps ≤ denom) :
    (exactBasisPointSplit amount bps denom).1 + (exactBasisPointSplit amount bps denom).2 = amount := by
  unfold exactBasisPointSplit
  dsimp only
  have hMul : amount * bps ≤ amount * denom := Nat.mul_le_mul_left amount hLe
  have hFeeLe : (amount * bps) / denom ≤ amount := by
    calc (amount * bps) / denom
        ≤ (amount * denom) / denom := Nat.div_le_div_right hMul
      _ = amount := Nat.mul_div_cancel amount hPos
  exact Nat.sub_add_cancel hFeeLe

/-- Ceiling integer division `⌈num / denom⌉` for anti-arbitrage fee schedules. -/
def ceilDiv (num denom : Nat) : Nat :=
  (num + denom - 1) / denom

/-- **Universal Subadditivity of Ceiling Division (Split-Order Fee Non-Arbitrage)**:
for ALL `a b : Nat` and `0 < d`, `⌈(a + b) / d⌉ ≤ ⌈a / d⌉ + ⌈b / d⌉`.
Guarantees that splitting an order into two smaller orders can NEVER reduce
the total ceiling-rounded fee—eliminating flash-split rounding arbitrage
universally across all natural numbers with zero SMT. -/
theorem ceilDiv_subadditive (a b d : Nat) (hd : 0 < d) :
    ceilDiv (a + b) d ≤ ceilDiv a d + ceilDiv b d := by
  unfold ceilDiv
  have ha : a ≤ ((a + d - 1) / d) * d := by
    have h1 := Nat.div_add_mod (a + d - 1) d
    have h2 : (a + d - 1) % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)
    have h3 : d * ((a + d - 1) / d) = ((a + d - 1) / d) * d := Nat.mul_comm _ _
    omega
  have hb : b ≤ ((b + d - 1) / d) * d := by
    have h1 := Nat.div_add_mod (b + d - 1) d
    have h2 : (b + d - 1) % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)
    have h3 : d * ((b + d - 1) / d) = ((b + d - 1) / d) * d := Nat.mul_comm _ _
    omega
  have hSum : a + b + d - 1 < ((a + d - 1) / d + (b + d - 1) / d + 1) * d := by
    have hDistrib : ((a + d - 1) / d + (b + d - 1) / d + 1) * d =
        ((a + d - 1) / d) * d + ((b + d - 1) / d) * d + d := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hDiv : (a + b + d - 1) / d < (a + d - 1) / d + (b + d - 1) / d + 1 :=
    (Nat.div_lt_iff_lt_mul hd).mpr hSum
  omega

/-- Auxiliary pro-rata payout accumulator carrying original `origPool`,
`remaining` pool balance, and `totalWeight` so every creditor receives
`min remaining ((origPool * w) / totalWeight)` and residual truncation dust is
explicitly returned. -/
def proRataSweep (origPool remaining totalWeight : Nat) : List Nat → List Nat × Nat
  | [] => ([], remaining)
  | w :: ws =>
      let payout := if totalWeight = 0 then 0 else min remaining ((origPool * w) / totalWeight)
      let (rest, dust) := proRataSweep origPool (remaining - payout) totalWeight ws
      (payout :: rest, dust)

theorem proRataSweep_conserved (origPool remaining totalWeight : Nat) (ws : List Nat) :
    (proRataSweep origPool remaining totalWeight ws).1.sum +
      (proRataSweep origPool remaining totalWeight ws).2 = remaining := by
  induction ws generalizing remaining with
  | nil =>
      simp [proRataSweep]
  | cons w ws ih =>
      simp only [proRataSweep, List.sum_cons]
      have hLe : (if totalWeight = 0 then 0 else min remaining ((origPool * w) / totalWeight)) ≤ remaining := by
        split
        · exact Nat.zero_le remaining
        · exact Nat.min_le_left _ _
      have hRest := ih (remaining - if totalWeight = 0 then 0 else min remaining ((origPool * w) / totalWeight))
      omega

/-- Exact multi-creditor pro-rata liquidation distribution `(payouts, dust)`
computed from `pool` and creditor `weights`, with explicit residual `dust`. -/
def proRataDustDistribution (pool : Nat) (weights : List Nat) : List Nat × Nat :=
  proRataSweep pool pool weights.sum weights

/-- **Universal Multi-Creditor Pro-Rata Conservation**: for ANY pool balance and
ANY list of creditor weights, `payouts.sum + dust = pool` with zero rounding
loss or phantom minting (resolving Dafny nonlinear loop/matching-loop issues). -/
theorem proRataDustDistribution_conserved (pool : Nat) (weights : List Nat) :
    (proRataDustDistribution pool weights).1.sum +
      (proRataDustDistribution pool weights).2 = pool :=
  proRataSweep_conserved pool pool weights.sum weights

/-! ## Threat-Driven Backward State-Space Refutation & Assume-Guarantee Closure -/

/-- Synthesize a shortest concrete `AttackTrace` from `sys.isInit` into any
state triggering one of `spec.threats` using `LeanPoo.Verification.backwardSearch`. -/
def refuteBusinessThreats {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A)
    (sys : BackwardSystem S A)
    (states : List S)
    (maxDepth : Nat)
    (maxExpanded : Nat := 256) : BackwardRefuteResult S A :=
  let badStates := states.filter spec.anyThreatActive
  backwardSearch sys badStates maxDepth maxExpanded

/-- Every `AttackTrace` returned by `refuteBusinessThreats` starts in an initial
state, obeys `sys.stepRel` at every step, and ends in a state where at least
one inherited `ThreatGoal` is active. -/
theorem refuteBusinessThreats_sound {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A)
    (sys : BackwardSystem S A)
    (states : List S)
    (maxDepth maxExpanded : Nat)
    (tr : AttackTrace S A)
    (hRes : refuteBusinessThreats spec sys states maxDepth maxExpanded = .refuted tr) :
    sys.isInit tr.initial = true ∧
      tr.valid sys.stepRel ∧
      spec.anyThreatActive tr.finalState = true := by
  unfold refuteBusinessThreats at hRes
  have ⟨hInit, hValid, hMem⟩ := backwardSearch_sound sys (states.filter spec.anyThreatActive)
    maxDepth maxExpanded _ tr hRes
  have hThreat := (List.mem_filter.mp hMem).2
  exact ⟨hInit, hValid, hThreat⟩

/-- **Constructive Business Threat Refutation**: if `refuteBusinessThreats`
returns `.refuted tr`, then safety (`∀ s, Reachable → anyThreatActive s = false`)
is provably FALSE inside Lean's kernel. -/
theorem refuteBusinessThreats_disproves_safety {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A)
    (sys : BackwardSystem S A)
    (states : List S)
    (maxDepth maxExpanded : Nat)
    (tr : AttackTrace S A)
    (hRes : refuteBusinessThreats spec sys states maxDepth maxExpanded = .refuted tr) :
    ¬ (∀ s, Reachable sys.isInit sys.stepRel s → spec.anyThreatActive s = false) := by
  unfold refuteBusinessThreats at hRes
  apply backwardSearch_refutes_invariant sys (states.filter spec.anyThreatActive)
    (fun s => spec.anyThreatActive s = false) maxDepth maxExpanded _ tr _ hRes
  intro s hs hFalse
  have hTrue := (List.mem_filter.mp hs).2
  rw [hFalse] at hTrue
  cases hTrue

/-- Check Assume-Guarantee closure across a ranked list of service contract nodes
against a set of verified passing blocking premises. -/
def checkBusinessClosure (nodes : List ContractNodeSpec)
    (dischargedPremises : List String) : List (String × String) :=
  checkAssumeGuaranteeNodes nodes dischargedPremises

/-- All premises guaranteed by at least one node in `nodes`. -/
def allGuaranteedPremises (nodes : List ContractNodeSpec) : List String :=
  nodes.flatMap fun n => n.guarantees

/-- Open assume-guarantee boundary frontier (`Assumes \ Guarantees`): returns
every `(node.id, assumption)` required by a contract node that is not
discharged by any node's `guarantees` in `nodes`. Every returned pair represents
an external environment obligation lying outside the composed proof scope. -/
def openAssumptions (nodes : List ContractNodeSpec) : List (String × String) :=
  let backed := allGuaranteedPremises nodes
  nodes.flatMap fun n =>
    (n.assumes.filter fun a => !(backed.contains a)).map fun a => (n.id, a)

/-- Exact completeness of `openAssumptions`: the open frontier is empty if and
only if every assumption of every contract node is discharged by some node's
`guarantees`. -/
theorem openAssumptions_empty_iff (nodes : List ContractNodeSpec) :
    openAssumptions nodes = [] ↔
      ∀ n ∈ nodes, ∀ a ∈ n.assumes, ∃ m ∈ nodes, a ∈ m.guarantees := by
  unfold openAssumptions allGuaranteedPremises
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro hEmpty n hn a ha
    cases hC : (nodes.flatMap fun m => m.guarantees).contains a
    · exfalso
      apply hEmpty (n.id, a)
      dsimp only
      rw [List.mem_flatMap]
      refine ⟨n, hn, ?_⟩
      rw [List.mem_map]
      refine ⟨a, ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨ha, ?_⟩
      rw [hC]; rfl
    · have hMem : a ∈ nodes.flatMap fun m => m.guarantees := by
        simpa [List.contains_iff_mem] using hC
      exact List.mem_flatMap.mp hMem
  · intro hAll pair hMem
    dsimp only at hMem
    rw [List.mem_flatMap] at hMem
    rcases hMem with ⟨n, hn, hMap⟩
    rw [List.mem_map] at hMap
    rcases hMap with ⟨a, hFilt, _⟩
    rw [List.mem_filter] at hFilt
    rcases hFilt with ⟨ha, hNotBacked⟩
    have hMemBacked : a ∈ nodes.flatMap fun m => m.guarantees :=
      List.mem_flatMap.mpr (hAll n hn a ha)
    have hContains : (nodes.flatMap fun m => m.guarantees).contains a = true :=
      List.contains_iff_mem.mpr hMemBacked
    rw [hContains] at hNotBacked
    cases hNotBacked

end LeanPoo.Business
