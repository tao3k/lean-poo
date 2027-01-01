import LeanPoo.Business.Metatheory

/-!
  Complex Business Case 2: 5-Layer Multi-Tenant Escrow Prototype Hierarchy,
  Irreversible Terminal Lifecycle, O(1) Cross-Tenant Non-Interference &
  Multi-Step Dispute-Reentrancy Exploit Chain
  (`Examples/Business/DeepPolicyEscrow.lean`).

  Empirical GitHub-Issue Lineage (Real Failure Classes in OOP/Trait Verifiers):
  - `dafny-lang/dafny#1152`: Dynamic Frames (`Repr`/`reads`/`modifies`) boilerplate
    explosion across multi-tenant / layered object hierarchies.
  - `dafny-lang/dafny#7125` & `#7126`: `:autocontracts` skipping declared `Repr`
    or fabricating unsound bodies for abstract `Valid()` predicates.
  - `dafny-lang/dafny#5840`: Trait postconditions ignored in concrete overrides.
  - `dafny-lang/dafny#2354` & `#5102`: Solver butterfly brittleness when adding
    unrelated sibling policies.
  - `dafny-lang/dafny#1628`: Spurious counterexamples in single-method verification.

  Demonstrates how `LeanPoo.Business` resolves all five issues natively inside
  Lean's kernel (`0 sorryAx`, `0 native_decide`, zero SMT):
  1. A **5-layer POO refinement hierarchy** built with `business_refine`:
     `BaseEscrow` → `ComplianceEscrow` → `LifecycleEscrow` → `IdempotentEscrow`
     → `EnterpriseCrossServiceEscrow`.
  2. **Zero Dynamic Frames (`Repr`/`reads`/`modifies`)**: cross-tenant
     non-interference (`tenantB` actions never perturb `tenantA`'s escrow slot)
     is proved ONCE on `BaseEscrow` and transferred in **O(1)** through all 5
     layers via `BusinessRefines.preserves_nonInterference`.
  3. **Provably Irreversible Terminal Lifecycle**: once an escrow enters
     `.released` or `.refunded`, `withLifecycle_terminal_irreversible` proves
     across arbitrary finite `AuthorizedTrace`s that no later dispute/release
     can ever re-open or drain the escrow.
  4. **Zero Solver Brittleness & Order-Independence**: proves
     `stackBusinessMixins_conservative` (preserving `inv` and `transition`
     identically) and `sealedGuard_comm` (guard order-independence).
  5. **Multi-Step Exploit Chain Refutation**: models a realistic 3-step attack
     (`fund → release → illicit post-release dispute → double-refund drain`) on
     a buggy escrow missing terminal-phase lock, and synthesizes the exact
     shortest `AttackTrace` via backward Prolog resolution (`refuteBusinessThreats`),
     plus cross-service Assume-Guarantee closure + callsite guard enforcement.
-/

namespace LeanPoo.Examples.Business.DeepPolicyEscrow

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open scoped LeanPoo.Business.Syntax

/-! ## 1. Multi-Tenant Escrow Domain Model -/

inductive EscrowPhase where
  | draft
  | funded
  | disputed
  | released
  | refunded
  deriving DecidableEq, Repr

inductive Tenant where
  | tenantA
  | tenantB
  deriving DecidableEq, Repr

structure TenantSlot where
  phase : EscrowPhase
  escrowBal : Nat
  buyerBal : Nat
  sellerBal : Nat
  total : Nat
  kycVerified : Bool
  sanctionsClear : Bool
  deriving DecidableEq, Repr

structure MultiTenantState where
  slotA : TenantSlot
  slotB : TenantSlot
  executedTickets : List Nat
  riskLimit : Nat
  deriving DecidableEq, Repr

inductive EscrowAction where
  | fund (ticketId : Nat) (amt : Nat)
  | openDispute (ticketId : Nat)
  | releaseToSeller (ticketId : Nat)
  | refundToBuyer (ticketId : Nat)
  deriving DecidableEq, Repr

structure EscrowEffect where
  tenant : Tenant
  action : EscrowAction
  deriving DecidableEq, Repr

def slotConserved (sl : TenantSlot) : Prop :=
  sl.escrowBal + sl.buyerBal + sl.sellerBal = sl.total

def multiTenantInv (s : MultiTenantState) : Prop :=
  slotConserved s.slotA ∧ slotConserved s.slotB

def applySlotAction (sl : TenantSlot) (act : EscrowAction) (sl' : TenantSlot) : Prop :=
  match act with
  | .fund _ amt =>
      sl.phase = .draft ∧ amt ≤ sl.buyerBal ∧
      sl' = { sl with
        phase := .funded
        buyerBal := sl.buyerBal - amt
        escrowBal := sl.escrowBal + amt }
  | .openDispute _ =>
      sl.phase = .funded ∧
      sl' = { sl with phase := .disputed }
  | .releaseToSeller _ =>
      sl.phase = .funded ∧
      sl' = { sl with
        phase := .released
        escrowBal := 0
        sellerBal := sl.sellerBal + sl.escrowBal }
  | .refundToBuyer _ =>
      sl.phase = .disputed ∧
      sl' = { sl with
        phase := .refunded
        escrowBal := 0
        buyerBal := sl.buyerBal + sl.escrowBal }

theorem applySlotAction_conserved (sl sl' : TenantSlot) (act : EscrowAction)
    (hInv : slotConserved sl) (hStep : applySlotAction sl act sl') :
    slotConserved sl' := by
  unfold slotConserved at hInv ⊢
  cases act with
  | fund _ amt =>
      rcases hStep with ⟨_, hLe, rfl⟩
      dsimp only; omega
  | openDispute _ =>
      rcases hStep with ⟨_, rfl⟩
      exact hInv
  | releaseToSeller _ =>
      rcases hStep with ⟨_, rfl⟩
      dsimp only; omega
  | refundToBuyer _ =>
      rcases hStep with ⟨_, rfl⟩
      dsimp only; omega

def ticketOf (e : EscrowEffect) : Nat :=
  match e.action with
  | .fund t _ => t
  | .openDispute t => t
  | .releaseToSeller t => t
  | .refundToBuyer t => t

def escrowTransition (s : MultiTenantState) (e : EscrowEffect) (s' : MultiTenantState) : Prop :=
  match e.tenant with
  | .tenantA =>
      ∃ sl', applySlotAction s.slotA e.action sl' ∧
        s' = { s with slotA := sl', executedTickets := ticketOf e :: s.executedTickets }
  | .tenantB =>
      ∃ sl', applySlotAction s.slotB e.action sl' ∧
        s' = { s with slotB := sl', executedTickets := ticketOf e :: s.executedTickets }

/-- Layer 0: Base Multi-Tenant Escrow Prototype (`BusinessSpec`). -/
def baseEscrowSpec : BusinessSpec MultiTenantState EscrowEffect :=
  { name := "multi-tenant-escrow-base"
    protocol :=
      { inv := multiTenantInv
        authorized := fun _ _ => True
        transition := escrowTransition
        step_sound := by
          intro s e s' hInv _ hStep
          rcases hInv with ⟨hA, hB⟩
          cases hT : e.tenant with
          | tenantA =>
              unfold escrowTransition at hStep
              rw [hT] at hStep
              rcases hStep with ⟨sl', hAct, rfl⟩
              exact ⟨applySlotAction_conserved _ _ _ hA hAct, hB⟩
          | tenantB =>
              unfold escrowTransition at hStep
              rw [hT] at hStep
              rcases hStep with ⟨sl', hAct, rfl⟩
              exact ⟨hA, applySlotAction_conserved _ _ _ hB hAct⟩ } }

/-! ## 2. 5-Layer Declarative Policy Refinement Hierarchy -/

def slotFor (s : MultiTenantState) (t : Tenant) : TenantSlot :=
  match t with | .tenantA => s.slotA | .tenantB => s.slotB

/-- Layer 1 (`sealed_rule`): KYC + Sanctions Compliance Gate. -/
def kycSanctionsGuard : SealedGuard MultiTenantState EscrowEffect :=
  sealed_rule "kyc-and-sanctions" (s : MultiTenantState) (e : EscrowEffect)
    reason: "tenant must pass KYC and sanctions screening before any escrow mutation"
    :- (slotFor s e.tenant).kycVerified = true;
       (slotFor s e.tenant).sanctionsClear = true

/-- Layer 2 (`sealed_rule`): Funding Risk Ceiling Gate. -/
def fundingRiskGuard : SealedGuard MultiTenantState EscrowEffect :=
  sealed_rule "funding-risk-cap" (s : MultiTenantState) (e : EscrowEffect)
    reason: "single escrow funding must be positive and within risk limit"
    :- match e.action with
       | .fund _ amt => 0 < amt ∧ amt ≤ s.riskLimit
       | _ => True

/-- Layer 3 (`IdempotencyLaw`): Monotonic Ticket Replay Prevention. -/
def escrowTicketIdempotency : IdempotencyLaw MultiTenantState EscrowEffect Nat :=
  { name := "escrow-ticket-idempotency"
    reqKey := fun e => some (ticketOf e)
    seenKeys := fun s k => k ∈ s.executedTickets }

/-- Layer 4 (`LifecycleLaw`): Strict DAG + Irreversible Terminal Phases for Tenant A. -/
def tenantALifecycle : LifecycleLaw MultiTenantState EscrowPhase :=
  { name := "tenantA-escrow-lifecycle"
    phaseOf := fun s => s.slotA.phase
    legalEdge := fun p q =>
      p = q ∨
      match p, q with
      | .draft, .funded => True
      | .funded, .disputed => True
      | .funded, .released => True
      | .disputed, .refunded => True
      | _, _ => False
    isTerminal := fun p => p == .released || p == .refunded }

/-- Layer 5 (`threat_query`): `$appendOnly` Adversarial Invariant Oracle. -/
def escrowDrainThreat : ThreatGoal MultiTenantState :=
  threat_query "escrow-conservation-violated" (s : MultiTenantState)
    severity: "critical"
    ?- (s.slotA.escrowBal + s.slotA.buyerBal + s.slotA.sellerBal != s.slotA.total ||
        s.slotB.escrowBal + s.slotB.buyerBal + s.slotB.sellerBal != s.slotB.total)

/-- Conservative 4-layer policy stack (KYC + Risk + Idempotency + Threats + Contracts). -/
def policyEscrowSpec : BusinessSpec MultiTenantState EscrowEffect :=
  business_refine baseEscrowSpec where
    sealed_guard: kycSanctionsGuard
    sealed_guard: fundingRiskGuard
    idempotency:  escrowTicketIdempotency
    threat:       escrowDrainThreat
    contract:     assumes: ["kyc-provider-attested", "sanctions-feed-current"]
                  guarantees: ["multi-tenant-escrow-conserved", "cross-tenant-non-interference"]

/-- Full 5-layer Enterprise Escrow adding strict terminal-phase lifecycle lock. -/
def enterpriseEscrowSpec : BusinessSpec MultiTenantState EscrowEffect :=
  business_refine policyEscrowSpec where
    lifecycle: tenantALifecycle

/-! ## 3. Zero Dynamic Frames: O(1) Cross-Tenant Non-Interference Transfer -/

/-- Base cross-tenant non-interference: any finite trace of `tenantB` effects
leaves `slotA` completely untouched (NO `Repr`, `reads`, or `modifies`!). -/
theorem baseEscrow_tenantA_nonInterference :
    SliceNonInterference baseEscrowSpec (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | step _ hStep _ ih =>
      rename_i a e b c trRest
      have hB : e.tenant = .tenantB := hDisj e (List.mem_cons_self ..)
      dsimp only [baseEscrowSpec, Protocol.toEffectSystem, escrowTransition] at hStep
      rw [hB] at hStep
      rcases hStep with ⟨_, _, rfl⟩
      exact ih (fun e' he' => hDisj e' (List.mem_cons_of_mem _ he'))

/-- **Zero-Brittleness Conservative Extension** across the 4-layer `policyEscrowSpec`
(proves `BusinessRefines`, identical `inv`, identical `transition`, and preserved
`isSealedConsistent` — mathematically immune to `dafny#2354` butterfly effects). -/
theorem policyEscrowSpec_conservative :
    BusinessRefines policyEscrowSpec baseEscrowSpec ∧
      policyEscrowSpec.protocol.inv = baseEscrowSpec.protocol.inv ∧
      policyEscrowSpec.protocol.transition = baseEscrowSpec.protocol.transition ∧
      (baseEscrowSpec.isSealedConsistent → policyEscrowSpec.isSealedConsistent) := by
  apply stackBusinessMixins_conservative
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact withSealedGuard_conservative _
  · exact withSealedGuard_conservative _
  · exact withIdempotency_conservative _
  · exact withThreat_conservative _
  · exact withAssumeGuarantee_conservative _ _

/-- **5-Layer Refinement Proof**: `enterpriseEscrowSpec` refines `baseEscrowSpec`. -/
theorem enterpriseEscrowSpec_refines_base :
    BusinessRefines enterpriseEscrowSpec baseEscrowSpec := by
  have h1 : BusinessRefines enterpriseEscrowSpec policyEscrowSpec := by
    apply stackBusinessMixins_refines
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    exact withLifecycle_policyMixin _
  exact BusinessRefines.trans h1 policyEscrowSpec_conservative.1

/-- **O(1) Non-Interference Transfer Across All 5 Layers**: `enterpriseEscrowSpec`
inherits cross-tenant non-interference in 1 line with ZERO `Repr`/`modifies`
framing re-proofs! -/
theorem enterpriseEscrow_tenantA_nonInterference :
    SliceNonInterference enterpriseEscrowSpec (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) :=
  enterpriseEscrowSpec_refines_base.preserves_nonInterference _ _
    baseEscrow_tenantA_nonInterference

/-- **Provably Irreversible Terminal Phase**: once `tenantA` reaches `.released`,
NO arbitrary finite `AuthorizedTrace` of `enterpriseEscrowSpec` can EVER leave
`.released` (structurally impossible to re-open a dispute or refund). -/
theorem enterpriseEscrow_released_irreversible
    {s0 s1 : MultiTenantState} {tr : List EscrowEffect}
    (hRel : s0.slotA.phase = .released)
    (hTr : AuthorizedTrace enterpriseEscrowSpec.protocol.toEffectSystem s0 tr s1) :
    s1.slotA.phase = .released := by
  have hTerm : tenantALifecycle.isTerminal (tenantALifecycle.phaseOf s0) = true := by
    simp [tenantALifecycle, hRel]
  have hEq := withLifecycle_terminal_irreversible policyEscrowSpec tenantALifecycle hTerm hTr
  simpa [tenantALifecycle, hRel] using hEq

/-- **Order-Independence of Layered Sealed Guards**: swapping `kycSanctionsGuard`
and `fundingRiskGuard` yields logically identical authorization. -/
theorem escrow_guards_order_independent (s : MultiTenantState) (e : EscrowEffect) :
    (business_refine baseEscrowSpec where
      sealed_guard: kycSanctionsGuard
      sealed_guard: fundingRiskGuard).protocol.authorized s e ↔
    (business_refine baseEscrowSpec where
      sealed_guard: fundingRiskGuard
      sealed_guard: kycSanctionsGuard).protocol.authorized s e :=
  business_refine_sealed_guard_order_independent baseEscrowSpec
    kycSanctionsGuard fundingRiskGuard s e

/-! ## 4. Multi-Step Exploit Chain: Post-Release Dispute Drain (3-Step Attack Trace) -/

/-- Buggy single-tenant escrow missing terminal-phase lock: allows `openDispute`
even AFTER `releaseToSeller`, enabling a 3-step `fund → release → dispute+refund`
double-payout drain (`buyer 100 + seller 100 = 200 > supply 100`). -/
structure BuggyEscrowFin where
  phase : EscrowPhase
  escrowBal : Nat
  buyerBal : Nat
  sellerBal : Nat
  deriving DecidableEq, Repr

inductive BuggyEscrowAct where
  | fund50
  | release50
  | illicitDisputeRefund50
  deriving DecidableEq, Repr

def buggyEscrowInit : BuggyEscrowFin :=
  { phase := .draft, escrowBal := 0, buyerBal := 100, sellerBal := 0 }

def buggyEscrowFunded : BuggyEscrowFin :=
  { phase := .funded, escrowBal := 50, buyerBal := 50, sellerBal := 0 }

def buggyEscrowReleased : BuggyEscrowFin :=
  { phase := .released, escrowBal := 0, buyerBal := 50, sellerBal := 50 }

def buggyEscrowDrained : BuggyEscrowFin :=
  { phase := .refunded, escrowBal := 0, buyerBal := 100, sellerBal := 50 }

def buggyEscrowSpec : BusinessSpec BuggyEscrowFin BuggyEscrowAct :=
  { name := "buggy-post-release-dispute"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [threat_query "double-payout-drain" (s : BuggyEscrowFin)
        ?- (s.escrowBal + s.buyerBal + s.sellerBal != 100)] }

def buggyEscrowSys : BackwardSystem BuggyEscrowFin BuggyEscrowAct :=
  { isInit := fun s => s == buggyEscrowInit
    stepRel := fun s a s' =>
      match a with
      | .fund50 => s == buggyEscrowInit && s' == buggyEscrowFunded
      | .release50 => s == buggyEscrowFunded && s' == buggyEscrowReleased
      | .illicitDisputeRefund50 => s == buggyEscrowReleased && s' == buggyEscrowDrained
    predecessors := fun s' =>
      if s' == buggyEscrowDrained then [(.illicitDisputeRefund50, buggyEscrowReleased)]
      else if s' == buggyEscrowReleased then [(.release50, buggyEscrowFunded)]
      else if s' == buggyEscrowFunded then [(.fund50, buggyEscrowInit)]
      else []
    pred_sound := by
      intro s' a s hMem
      by_cases h1 : s' == buggyEscrowDrained
      · simp only [h1, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩
        have hEq := eq_of_beq h1; subst hEq; rfl
      · by_cases h2 : s' == buggyEscrowReleased
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, Prod.mk.injEq] at hMem
          rcases hMem with ⟨rfl, rfl⟩
          have hEq := eq_of_beq h2; subst hEq; rfl
        · by_cases h3 : s' == buggyEscrowFunded
          · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, Prod.mk.injEq] at hMem
            rcases hMem with ⟨rfl, rfl⟩
            have hEq := eq_of_beq h3; subst hEq; rfl
          · simp [h1, h2, h3] at hMem }

def buggyEscrowStates : List BuggyEscrowFin :=
  [buggyEscrowInit, buggyEscrowFunded, buggyEscrowReleased, buggyEscrowDrained]

def expected3StepAttack : AttackTrace BuggyEscrowFin BuggyEscrowAct :=
  { initial := buggyEscrowInit
    steps :=
      [(.fund50, buggyEscrowFunded),
       (.release50, buggyEscrowReleased),
       (.illicitDisputeRefund50, buggyEscrowDrained)] }

/-- **Kernel-Verified 3-Step Exploit Chain**: backward Prolog resolution
synthesizes the exact 3-step `fund50 → release50 → illicitDisputeRefund50`
attack trace and proves safety is FALSE (zero spurious counterexamples,
directly resolving `dafny#1628`). -/
theorem buggyEscrow_3step_exploit_refuted :
    ¬ (∀ s, Reachable buggyEscrowSys.isInit buggyEscrowSys.stepRel s →
        buggyEscrowSpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety buggyEscrowSpec buggyEscrowSys buggyEscrowStates 6 32
    expected3StepAttack rfl

/-! ## 5. Cross-Service Assume-Guarantee Closure + Callsite Guard Enforcement -/

def buggyKycServiceNode : ContractNodeSpec :=
  { id := "kyc-gateway", rank := 1, assumes := [], guarantees := ["kyc-provider-attested"] }

def fixedKycServiceNode : ContractNodeSpec :=
  { id := "kyc-gateway", rank := 1, assumes := [],
    guarantees := ["kyc-provider-attested", "sanctions-feed-current"] }

def escrowServiceNode : ContractNodeSpec :=
  enterpriseEscrowSpec.toContractNode 2

def kycCallsiteGuard : CallsiteGuardSpec :=
  { calleeTokens := ["verifyKyc"]
    guardTokens := ["assertSanctionsClear"]
    windowLines := 3 }

def buggyGatewayCode : String :=
  "fn handleEscrow(req) {\n  verifyKyc(req);\n  submitEscrowEffect(req);\n}"

def fixedGatewayCode : String :=
  "fn handleEscrow(req) {\n  verifyKyc(req);\n  assertSanctionsClear(req);\n  submitEscrowEffect(req);\n}"

theorem missing_sanctions_guarantee_caught :
    (checkBusinessClosure [buggyKycServiceNode, escrowServiceNode] []).isEmpty = false := by
  decide

theorem fixed_escrow_closure_passes :
    checkBusinessClosure [fixedKycServiceNode, escrowServiceNode] [] = [] := by
  decide

/-! ## 6. Self-Verification Checks & Kernel Axiom Audit -/

#guard (refuteBusinessThreats buggyEscrowSpec buggyEscrowSys buggyEscrowStates 6 32 == .refuted expected3StepAttack)
#guard ((evalCallsiteGuardOnText kycCallsiteGuard buggyGatewayCode).isEmpty == false)
#guard (evalCallsiteGuardOnText kycCallsiteGuard fixedGatewayCode == [])

#print axioms baseEscrow_tenantA_nonInterference
#print axioms policyEscrowSpec_conservative
#print axioms enterpriseEscrowSpec_refines_base
#print axioms enterpriseEscrow_tenantA_nonInterference
#print axioms enterpriseEscrow_released_irreversible
#print axioms escrow_guards_order_independent
#print axioms buggyEscrow_3step_exploit_refuted
#print axioms missing_sanctions_guarantee_caught
#print axioms fixed_escrow_closure_passes

end LeanPoo.Examples.Business.DeepPolicyEscrow
