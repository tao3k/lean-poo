import LeanPoo.Business.Relational

/-!
  Complex Business Case: Multi-Tenant Escrow Confidentiality, Stuttering
  Simulation Refinement, Constructive Settlement Liveness & Partial-Observation
  Audit Log Conformance (`Examples/Business/TenantIsolationAndLiveness.lean`).

  Decoupled from `LeanPoo` core `defaultTargets` and `Tests/`. Demonstrates:
  1. Heterogeneous stuttering simulation (`SimulationRefines`) from a rich
     multi-tenant concrete escrow service (with confidential rival-tenant
     balances, risk scores, monotonic logical epochs, and internal audit
     flushing) to a minimal abstract settlement ledger—transferring abstract
     conservation (`TracePotentialBound`) across arbitrary concrete traces.
  2. 2-trace relational non-interference (`StepNonInterference` →
     `step_to_trace_nonInterference`) and authorization-oracle
     indistinguishability (`AuthIndistinguishable`) ruling out cross-tenant
     data leaks and error-oracle existence leaks, transferred in O(1) across
     policy refinement (`business_refine`).
  3. Monotone epoch progression (`MonotoneProjection`) and constructive
     bounded-step deadlock freedom (`WellFoundedProgress.terminates`): every
     valid active escrow is guaranteed to reach settlement or refund in at most
     2 authorized steps.
  4. Certified executable `RuntimeMonitor` enforcing adversarial streams and
     validating partial-observation production logs (`validateObservedTrace`)
     that omit confidential fields.
-/

namespace Examples.Business.TenantIsolationAndLiveness

open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open scoped LeanPoo.Business.Syntax

/-! ## 1. Abstract Single-Tenant Settlement Ledger -/

inductive EscrowPhase where
  | openEscrow
  | settling
  | settled
  | refunded
  deriving DecidableEq, Repr

structure AbstractLedgerState where
  tenantBal : Nat
  escrow : Nat
  cap : Nat
  phase : EscrowPhase
  deriving DecidableEq, Repr

inductive AbstractLedgerEffect where
  | lock (amount : Nat)
  | beginSettle
  | finalizeSettle
  | refund
  deriving DecidableEq, Repr

def absLedgerStep (s : AbstractLedgerState) : AbstractLedgerEffect → AbstractLedgerState
  | .lock amt => { s with tenantBal := s.tenantBal - amt, escrow := s.escrow + amt }
  | .beginSettle => { s with phase := .settling }
  | .finalizeSettle => { s with escrow := 0, phase := .settled }
  | .refund => { s with tenantBal := s.tenantBal + s.escrow, escrow := 0, phase := .refunded }

def abstractLedgerSpec : BusinessSpec AbstractLedgerState AbstractLedgerEffect where
  name := "abstract-settlement-ledger"
  protocol :=
    { inv := fun s => s.tenantBal + s.escrow ≤ s.cap
      authorized := fun s e =>
        match e with
        | .lock amt => s.phase = .openEscrow ∧ amt ≤ s.tenantBal
        | .beginSettle => s.phase = .openEscrow
        | .finalizeSettle => s.phase = .settling
        | .refund => s.phase = .openEscrow ∨ s.phase = .settling
      transition := fun s e s' => s' = absLedgerStep s e
      step_sound := fun s e s' hInv hAuth hTrans => by
        subst hTrans
        cases e with
        | lock amt =>
            dsimp only [absLedgerStep]
            have hLe : amt ≤ s.tenantBal := hAuth.2
            omega
        | beginSettle => exact hInv
        | finalizeSettle =>
            dsimp only [absLedgerStep]
            omega
        | refund =>
            dsimp only [absLedgerStep]
            omega }

/-- Abstract non-increasing total-asset conservation bound (`tenantBal + escrow`),
derived directly via `monotoneProjection_trace` on the negated asset potential. -/
theorem abstractLedger_nonIncreasing :
    NonIncreasingPotential abstractLedgerSpec
      (fun s => Int.ofNat (s.tenantBal + s.escrow)) := by
  have hNegMono : MonotoneProjection abstractLedgerSpec
      (fun s => - Int.ofNat (s.tenantBal + s.escrow)) := by
    intro s e s' _ hAuth hTrans
    subst hTrans
    cases e with
    | lock amt =>
        have hLe : amt ≤ s.tenantBal := hAuth.2
        change - ((s.tenantBal + s.escrow : Nat) : Int) ≤
               - (((s.tenantBal - amt) + (s.escrow + amt) : Nat) : Int)
        omega
    | beginSettle =>
        change - ((s.tenantBal + s.escrow : Nat) : Int) ≤
               - ((s.tenantBal + s.escrow : Nat) : Int)
        omega
    | finalizeSettle =>
        change - ((s.tenantBal + s.escrow : Nat) : Int) ≤
               - ((s.tenantBal + 0 : Nat) : Int)
        omega
    | refund =>
        change - ((s.tenantBal + s.escrow : Nat) : Int) ≤
               - (((s.tenantBal + s.escrow) + 0 : Nat) : Int)
        omega
  intro s0 tr s1 hInv hTr
  have hLe := monotoneProjection_trace hNegMono hInv hTr
  change ((s1.tenantBal + s1.escrow : Nat) : Int) ≤
         ((s0.tenantBal + s0.escrow : Nat) : Int) + 0
  change - ((s0.tenantBal + s0.escrow : Nat) : Int) ≤
         - ((s1.tenantBal + s1.escrow : Nat) : Int) at hLe
  omega

/-! ## 2. Concrete Multi-Tenant Service With Confidential State & Stuttering Steps -/

structure ConcreteEscrowState where
  tenantBal : Nat
  escrow : Nat
  cap : Nat
  phase : EscrowPhase
  rivalBal : Nat
  rivalRiskScore : Nat
  epoch : Nat
  auditSequence : Nat
  deriving DecidableEq, Repr

inductive ConcreteEscrowEffect where
  | tenantLock (amount : Nat) (expectedEpoch : Nat)
  | tenantBeginSettle (expectedEpoch : Nat)
  | tenantFinalizeSettle (expectedEpoch : Nat)
  | tenantRefund (expectedEpoch : Nat)
  | rivalDeposit (amount : Nat)
  | rivalScoreUpdate (newScore : Nat)
  | flushAuditLog
  deriving DecidableEq, Repr

def concEscrowStep (s : ConcreteEscrowState) : ConcreteEscrowEffect → ConcreteEscrowState
  | .tenantLock amt _ =>
      { s with tenantBal := s.tenantBal - amt, escrow := s.escrow + amt, epoch := s.epoch + 1 }
  | .tenantBeginSettle _ =>
      { s with phase := .settling, epoch := s.epoch + 1 }
  | .tenantFinalizeSettle _ =>
      { s with escrow := 0, phase := .settled, epoch := s.epoch + 1 }
  | .tenantRefund _ =>
      { s with tenantBal := s.tenantBal + s.escrow, escrow := 0, phase := .refunded, epoch := s.epoch + 1 }
  | .rivalDeposit amt =>
      { s with rivalBal := s.rivalBal + amt }
  | .rivalScoreUpdate sc =>
      { s with rivalRiskScore := sc }
  | .flushAuditLog =>
      { s with auditSequence := s.auditSequence + 1 }

def concreteEscrowSpec : BusinessSpec ConcreteEscrowState ConcreteEscrowEffect where
  name := "concrete-multitenant-escrow"
  protocol :=
    { inv := fun s => s.tenantBal + s.escrow ≤ s.cap
      authorized := fun s e =>
        match e with
        | .tenantLock amt _ => s.phase = .openEscrow ∧ amt ≤ s.tenantBal
        | .tenantBeginSettle _ => s.phase = .openEscrow
        | .tenantFinalizeSettle _ => s.phase = .settling
        | .tenantRefund _ => s.phase = .openEscrow ∨ s.phase = .settling
        | .rivalDeposit _ => True
        | .rivalScoreUpdate _ => True
        | .flushAuditLog => True
      transition := fun s e s' => s' = concEscrowStep s e
      step_sound := fun s e s' hInv hAuth hTrans => by
        subst hTrans
        cases e with
        | tenantLock amt _ =>
            dsimp only [concEscrowStep]
            have hLe : amt ≤ s.tenantBal := hAuth.2
            omega
        | tenantBeginSettle _ => exact hInv
        | tenantFinalizeSettle _ =>
            dsimp only [concEscrowStep]
            omega
        | tenantRefund _ =>
            dsimp only [concEscrowStep]
            omega
        | rivalDeposit _ => exact hInv
        | rivalScoreUpdate _ => exact hInv
        | flushAuditLog => exact hInv }

def projectToAbstract (s : ConcreteEscrowState) : AbstractLedgerState :=
  { tenantBal := s.tenantBal, escrow := s.escrow, cap := s.cap, phase := s.phase }

def projectEffectToAbstract : ConcreteEscrowEffect → Option AbstractLedgerEffect
  | .tenantLock amt _ => some (.lock amt)
  | .tenantBeginSettle _ => some .beginSettle
  | .tenantFinalizeSettle _ => some .finalizeSettle
  | .tenantRefund _ => some .refund
  | .rivalDeposit _ => none
  | .rivalScoreUpdate _ => none
  | .flushAuditLog => none

/-! ## 3. Stuttering Simulation & Automatic Abstract Conservation Transfer -/

theorem concrete_simulates_abstract :
    SimulationRefines concreteEscrowSpec abstractLedgerSpec
      projectToAbstract projectEffectToAbstract where
  inv_maps _ h := h
  step_simulates s e s' _ hAuth hTrans := by
    subst hTrans
    cases e with
    | tenantLock amt _ => exact ⟨hAuth, rfl⟩
    | tenantBeginSettle _ => exact ⟨hAuth, rfl⟩
    | tenantFinalizeSettle _ => exact ⟨hAuth, rfl⟩
    | tenantRefund _ => exact ⟨hAuth, rfl⟩
    | rivalDeposit _ => rfl
    | rivalScoreUpdate _ => rfl
    | flushAuditLog => rfl

/-- Zero-reproof conservation transfer from `abstractLedgerSpec` down to
`concreteEscrowSpec` across arbitrary interleaved rival & audit steps. -/
theorem concrete_nonIncreasing_assets :
    NonIncreasingPotential concreteEscrowSpec
      (fun s => Int.ofNat (s.tenantBal + s.escrow)) :=
  concrete_simulates_abstract.transfers_tracePotentialBound
    (fun s => Int.ofNat (s.tenantBal + s.escrow)) 0 abstractLedger_nonIncreasing

/-! ## 4. 2-Trace Cross-Tenant Confidentiality & Hardened Policy Refinement -/

structure TenantView where
  tenantBal : Nat
  escrow : Nat
  cap : Nat
  phase : EscrowPhase
  epoch : Nat
  deriving DecidableEq, Repr

def tenantViewOf (s : ConcreteEscrowState) : TenantView :=
  { tenantBal := s.tenantBal
    escrow := s.escrow
    cap := s.cap
    phase := s.phase
    epoch := s.epoch }

def isTenantEffect : ConcreteEscrowEffect → Bool
  | .tenantLock _ _ => true
  | .tenantBeginSettle _ => true
  | .tenantFinalizeSettle _ => true
  | .tenantRefund _ => true
  | .rivalDeposit _ => false
  | .rivalScoreUpdate _ => false
  | .flushAuditLog => false

theorem concrete_step_confidentiality :
    StepNonInterference concreteEscrowSpec tenantViewOf isTenantEffect where
  private_preserves_obs s e s' _ hPriv _ hTrans := by
    subst hTrans
    cases e with
    | tenantLock _ _ => cases hPriv
    | tenantBeginSettle _ => cases hPriv
    | tenantFinalizeSettle _ => cases hPriv
    | tenantRefund _ => cases hPriv
    | rivalDeposit _ => rfl
    | rivalScoreUpdate _ => rfl
    | flushAuditLog => rfl
  public_step_respects_obs s1 s2 e s1' s2' _ _ hObs hPub _ hT1 _ hT2 := by
    subst hT1; subst hT2
    have hBal : s1.tenantBal = s2.tenantBal := congrArg TenantView.tenantBal hObs
    have hEsc : s1.escrow = s2.escrow := congrArg TenantView.escrow hObs
    have hCap : s1.cap = s2.cap := congrArg TenantView.cap hObs
    have hPh : s1.phase = s2.phase := congrArg TenantView.phase hObs
    have hEp : s1.epoch = s2.epoch := congrArg TenantView.epoch hObs
    cases e with
    | tenantLock amt _ =>
        change TenantView.mk (s1.tenantBal - amt) (s1.escrow + amt) s1.cap s1.phase (s1.epoch + 1) =
               TenantView.mk (s2.tenantBal - amt) (s2.escrow + amt) s2.cap s2.phase (s2.epoch + 1)
        rw [hBal, hEsc, hCap, hPh, hEp]
    | tenantBeginSettle _ =>
        change TenantView.mk s1.tenantBal s1.escrow s1.cap .settling (s1.epoch + 1) =
               TenantView.mk s2.tenantBal s2.escrow s2.cap .settling (s2.epoch + 1)
        rw [hBal, hEsc, hCap, hEp]
    | tenantFinalizeSettle _ =>
        change TenantView.mk s1.tenantBal 0 s1.cap .settled (s1.epoch + 1) =
               TenantView.mk s2.tenantBal 0 s2.cap .settled (s2.epoch + 1)
        rw [hBal, hCap, hEp]
    | tenantRefund _ =>
        change TenantView.mk (s1.tenantBal + s1.escrow) 0 s1.cap .refunded (s1.epoch + 1) =
               TenantView.mk (s2.tenantBal + s2.escrow) 0 s2.cap .refunded (s2.epoch + 1)
        rw [hBal, hEsc, hCap, hEp]
    | rivalDeposit _ => cases hPub
    | rivalScoreUpdate _ => cases hPub
    | flushAuditLog => cases hPub

theorem concrete_relational_confidentiality :
    RelationalNonInterference concreteEscrowSpec tenantViewOf isTenantEffect :=
  step_to_trace_nonInterference concrete_step_confidentiality

theorem concrete_auth_indistinguishable :
    AuthIndistinguishable concreteEscrowSpec tenantViewOf isTenantEffect := by
  intro s1 s2 e _ _ hObs hPub
  have hBal : s1.tenantBal = s2.tenantBal := congrArg TenantView.tenantBal hObs
  have hPh : s1.phase = s2.phase := congrArg TenantView.phase hObs
  cases e with
  | tenantLock amt _ =>
      change (s1.phase = .openEscrow ∧ amt ≤ s1.tenantBal) ↔
             (s2.phase = .openEscrow ∧ amt ≤ s2.tenantBal)
      rw [hBal, hPh]
  | tenantBeginSettle _ =>
      change (s1.phase = .openEscrow) ↔ (s2.phase = .openEscrow)
      rw [hPh]
  | tenantFinalizeSettle _ =>
      change (s1.phase = .settling) ↔ (s2.phase = .settling)
      rw [hPh]
  | tenantRefund _ =>
      change (s1.phase = .openEscrow ∨ s1.phase = .settling) ↔
             (s2.phase = .openEscrow ∨ s2.phase = .settling)
      rw [hPh]
  | rivalDeposit _ => cases hPub
  | rivalScoreUpdate _ => cases hPub
  | flushAuditLog => cases hPub

/-- Optimistic epoch fencing law for tenant operations. -/
def epochFenceLaw : ObservationLaw ConcreteEscrowState ConcreteEscrowEffect Nat Nat :=
  ObservationLaw.agreement "tenant-epoch-fence"
    (fun
      | .tenantLock _ ep => some ep
      | .tenantBeginSettle ep => some ep
      | .tenantFinalizeSettle ep => some ep
      | .tenantRefund ep => some ep
      | .rivalDeposit _ => none
      | .rivalScoreUpdate _ => none
      | .flushAuditLog => none)
    (fun s => s.epoch)

/-- Forbid zero-amount no-op lock spam while preserving settlement and refund paths. -/
def forbidZeroLock : SealedGuard ConcreteEscrowState ConcreteEscrowEffect :=
  forbid_rule "forbid-zero-lock" (_s : ConcreteEscrowState) (e : ConcreteEscrowEffect) :-
    (match e with | .tenantLock amt _ => amt = 0 | _ => False)

def hardenedEscrowSpec : BusinessSpec ConcreteEscrowState ConcreteEscrowEffect :=
  applyBusinessMixin (withSealedGuard forbidZeroLock)
    (applyBusinessMixin (withObservation epochFenceLaw) concreteEscrowSpec)

theorem hardened_refines_concrete :
    BusinessRefines hardenedEscrowSpec concreteEscrowSpec :=
  let mid := applyBusinessMixin (withObservation epochFenceLaw) concreteEscrowSpec
  BusinessRefines.trans
    ((withSealedGuard_conservative forbidZeroLock).refines mid mid)
    ((withObservation_conservative epochFenceLaw).refines concreteEscrowSpec concreteEscrowSpec)

/-- O(1) transfer of 2-trace cross-tenant confidentiality to `hardenedEscrowSpec`. -/
theorem hardened_relational_confidentiality :
    RelationalNonInterference hardenedEscrowSpec tenantViewOf isTenantEffect :=
  hardened_refines_concrete.preserves_relationalNonInterference
    tenantViewOf isTenantEffect concrete_relational_confidentiality

/-! ## 5. Monotone Epochs & Constructive 2-Step Settlement/Refund Liveness -/

theorem concrete_epoch_monotone :
    MonotoneProjection concreteEscrowSpec (fun s => Int.ofNat s.epoch) := by
  intro s e s' _ _ hTrans
  subst hTrans
  cases e <;> exact Int.ofNat_le.mpr (by dsimp only [concEscrowStep]; omega)

theorem hardened_epoch_monotone :
    MonotoneProjection hardenedEscrowSpec (fun s => Int.ofNat s.epoch) :=
  hardened_refines_concrete.preserves_monotoneProjection _ concrete_epoch_monotone

def isTerminalEscrow (s : ConcreteEscrowState) : Prop :=
  s.phase = .settled ∨ s.phase = .refunded

instance : DecidablePred isTerminalEscrow :=
  fun s => inferInstanceAs (Decidable (s.phase = .settled ∨ s.phase = .refunded))

def escrowRank (s : ConcreteEscrowState) : Nat :=
  match s.phase with
  | .openEscrow => 2
  | .settling => 1
  | .settled => 0
  | .refunded => 0

/-- Even after adding `epochFenceLaw` and `forbidZeroLock`, EVERY valid non-terminal
escrow state admits an authorized progress step strictly reducing `escrowRank` —
proving zero trapped funds / zero deadlock! -/
theorem hardened_wellFoundedProgress :
    WellFoundedProgress hardenedEscrowSpec isTerminalEscrow escrowRank where
  progress s _ hNotTerm := by
    cases hPh : s.phase with
    | settled => exact False.elim (hNotTerm (Or.inl hPh))
    | refunded => exact False.elim (hNotTerm (Or.inr hPh))
    | openEscrow =>
        refine ⟨.tenantBeginSettle s.epoch, concEscrowStep s (.tenantBeginSettle s.epoch), ?_, rfl, ?_⟩
        · exact ⟨⟨hPh, rfl⟩, fun hF => hF⟩
        · simp [escrowRank, concEscrowStep, hPh]
    | settling =>
        refine ⟨.tenantFinalizeSettle s.epoch, concEscrowStep s (.tenantFinalizeSettle s.epoch), ?_, rfl, ?_⟩
        · exact ⟨⟨hPh, rfl⟩, fun hF => hF⟩
        · simp [escrowRank, concEscrowStep, hPh]

theorem hardened_always_reaches_terminal_in_two_steps
    (s0 : ConcreteEscrowState) (hInit : hardenedEscrowSpec.protocol.inv s0) :
    ∃ tr sGoal,
      tr.length ≤ escrowRank s0 ∧
      AuthorizedTrace hardenedEscrowSpec.protocol.toEffectSystem s0 tr sGoal ∧
      isTerminalEscrow sGoal :=
  hardened_wellFoundedProgress.terminates s0 hInit

/-! ## 6. Certified RuntimeMonitor & Partial-Observation Audit Log Validation -/

def baseMonitor : RuntimeMonitor concreteEscrowSpec where
  decideAuth := fun s e =>
    match e with
    | .tenantLock amt _ => decide (s.phase = .openEscrow ∧ amt ≤ s.tenantBal)
    | .tenantBeginSettle _ => decide (s.phase = .openEscrow)
    | .tenantFinalizeSettle _ => decide (s.phase = .settling)
    | .tenantRefund _ => decide (s.phase = .openEscrow ∨ s.phase = .settling)
    | .rivalDeposit _ => true
    | .rivalScoreUpdate _ => true
    | .flushAuditLog => true
  applyStep := fun s e => some (concEscrowStep s e)
  sound_auth := fun s e h => by
    cases e with
    | tenantLock amt _ => exact of_decide_eq_true (p := s.phase = .openEscrow ∧ amt ≤ s.tenantBal) h
    | tenantBeginSettle _ => exact of_decide_eq_true (p := s.phase = .openEscrow) h
    | tenantFinalizeSettle _ => exact of_decide_eq_true (p := s.phase = .settling) h
    | tenantRefund _ => exact of_decide_eq_true (p := s.phase = .openEscrow ∨ s.phase = .settling) h
    | rivalDeposit _ => trivial
    | rivalScoreUpdate _ => trivial
    | flushAuditLog => trivial
  sound_step := fun _ _ _ _ h => (Option.some.inj h).symm

def hardenedMonitor : RuntimeMonitor hardenedEscrowSpec :=
  (baseMonitor.refineObservation epochFenceLaw (fun a b => a == b)
    (fun _ _ h => beq_iff_eq.mp h)).refineGuard forbidZeroLock
    (fun _ e => match e with | .tenantLock amt _ => !(amt == 0) | _ => true)
    (fun _ e h => by
      cases e with
      | tenantLock amt _ =>
          intro hZero
          subst hZero
          cases h
      | tenantBeginSettle _ => intro hF; exact hF
      | tenantFinalizeSettle _ => intro hF; exact hF
      | tenantRefund _ => intro hF; exact hF
      | rivalDeposit _ => intro hF; exact hF
      | rivalScoreUpdate _ => intro hF; exact hF
      | flushAuditLog => intro hF; exact hF)

def initEscrow : ConcreteEscrowState :=
  { tenantBal := 500
    escrow := 0
    cap := 500
    phase := .openEscrow
    rivalBal := 10000
    rivalRiskScore := 3
    epoch := 0
    auditSequence := 0 }

/-- Adversarial stream with zero-lock spam, stale epoch replay, and interleaved
rival updates; `enforceTrace` suppresses violations while allowing valid steps. -/
def adversarialStream : List ConcreteEscrowEffect :=
  [ .tenantLock 0 0           -- rejected: forbidZeroLock
  , .tenantLock 200 0         -- accepted: epoch 0 -> 1
  , .rivalDeposit 5000        -- accepted: confidential rival update
  , .tenantBeginSettle 0      -- rejected: stale epoch 0 != 1
  , .tenantBeginSettle 1      -- accepted: epoch 1 -> 2
  , .flushAuditLog            -- accepted: internal stuttering step
  , .tenantFinalizeSettle 2 ] -- accepted: epoch 2 -> 3

def enforcedEscrow := hardenedMonitor.enforceTrace initEscrow adversarialStream

#guard enforcedEscrow.finalState.tenantBal == 300
#guard enforcedEscrow.finalState.escrow == 0
#guard enforcedEscrow.finalState.phase == .settled
#guard enforcedEscrow.finalState.epoch == 3
#guard enforcedEscrow.rejected == [.tenantLock 0 0, .tenantBeginSettle 0]

/-- Production log exposing ONLY `(tenantBal, phase)` — never `rivalBal` or
`rivalRiskScore` — validated sound into a full kernel `AuthorizedTrace`. -/
def publicAuditLog : List (ConcreteEscrowEffect × (Nat × EscrowPhase)) :=
  [ (.tenantLock 200 0, (300, .openEscrow))
  , (.rivalScoreUpdate 99, (300, .openEscrow))
  , (.flushAuditLog, (300, .openEscrow))
  , (.tenantBeginSettle 1, (300, .settling))
  , (.tenantRefund 2, (500, .refunded)) ]

#guard hardenedMonitor.validateObservedTrace
  (fun s => (s.tenantBal, s.phase)) initEscrow publicAuditLog == true

#guard hardenedMonitor.validateObservedTrace
  (fun s => (s.tenantBal, s.phase)) initEscrow
  [(.tenantLock 200 0, (500, .openEscrow))] == false

theorem publicAuditLog_certifies_inv :
    ∃ sFinal,
      AuthorizedTrace hardenedEscrowSpec.protocol.toEffectSystem initEscrow
        (publicAuditLog.map Prod.fst) sFinal ∧
      hardenedEscrowSpec.protocol.inv sFinal ∧
      (∀ last, publicAuditLog.getLast? = some last → (sFinal.tenantBal, sFinal.phase) = last.2) :=
  hardenedMonitor.validateObservedTrace_preserves_inv
    (fun s => (s.tenantBal, s.phase)) initEscrow publicAuditLog
    (by change 500 + 0 ≤ 500; omega) rfl

#print axioms concrete_simulates_abstract
#print axioms concrete_nonIncreasing_assets
#print axioms concrete_relational_confidentiality
#print axioms hardened_relational_confidentiality
#print axioms hardened_epoch_monotone
#print axioms hardened_always_reaches_terminal_in_two_steps
#print axioms publicAuditLog_certifies_inv

end Examples.Business.TenantIsolationAndLiveness
