import LeanPoo.Business.Metatheory

/-!
  Multi-Party Settlement, Optimistic Concurrency & Bounded Valuation Example
  (`Examples/Business/CrossPartyCheckoutAndOracle.lean`).

  Demonstrates how a single general algebraic primitive (`ObservationLaw`) plus
  `forbid_rule`, `TracePotentialBound`, and `openAssumptions` uniformly express
  four distinct classes of multi-party and financial logic invariants without
  any domain-hardcoded DSL keywords:

  1. Exact contextual agreement (`ObservationLaw.agreement`) binding third-party
     payment receipts to the authoritative `(orderId, merchantId, expectedAmount)`.
  2. Optimistic concurrency snapshot fencing (`ObservationLaw.agreement`)
     rejecting stale-snapshot concurrent debits after version advancement.
  3. Bounded valuation envelope (`ObservationLaw.boundedDiff`) rejecting spot
     settlements outside an allowed deviation from the reference rate.
  4. Unconditional negative policy dominance (`forbid_rule`), monotonic trace
     potential transfer (`NonIncreasingPotential`), and explicit open-premise
     boundary enumeration (`openAssumptions`).

  All proofs are checked strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, zero SMT).
-/

namespace LeanPoo.Examples.Business.CrossPartyCheckoutAndOracle

open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open scoped LeanPoo.Business.Syntax

/-! ## 1. Domain Model -/

structure CheckoutContext where
  orderId : Nat
  merchantId : Nat
  expectedAmount : Nat
  deriving DecidableEq, Repr

structure CheckoutState where
  orderId : Nat
  merchantId : Nat
  expectedAmount : Nat
  paidAmount : Nat
  walletCredit : Nat
  settled : Bool
  blocked : Bool
  version : Nat
  referencePrice : Int
  seenReceipts : List Nat
  netExtraction : Int
  deriving DecidableEq, Repr

inductive CheckoutEffect where
  | settleWithReceipt
      (receiptId : Nat)
      (claimedCtx : CheckoutContext)
      (paidAmt : Nat)
      (snapshotVersion : Nat)
      (spotPrice : Int)
  | redeemCredit (reqId : Nat) (amt : Nat) (snapshotVersion : Nat)
  deriving DecidableEq, Repr

def checkoutTransition (s : CheckoutState) (e : CheckoutEffect) (s' : CheckoutState) : Prop :=
  match e with
  | .settleWithReceipt receiptId _ paidAmt _ _ =>
      s.settled = false ∧
      s' = { s with
        paidAmount := paidAmt
        settled := true
        version := s.version + 1
        seenReceipts := receiptId :: s.seenReceipts }
  | .redeemCredit reqId amt _ =>
      amt ≤ s.walletCredit ∧
      s' = { s with
        walletCredit := s.walletCredit - amt
        version := s.version + 1
        seenReceipts := reqId :: s.seenReceipts }

def baseCheckoutSpec : BusinessSpec CheckoutState CheckoutEffect :=
  { name := "checkout-service"
    protocol :=
      { inv := fun s =>
          (s.settled = true → s.paidAmount = s.expectedAmount) ∧
          s.netExtraction ≤ 0
        authorized := fun s e =>
          match e with
          | .settleWithReceipt _ claimed paidAmt _ _ =>
              s.settled = false ∧ paidAmt = claimed.expectedAmount ∧
              claimed.expectedAmount = s.expectedAmount
          | .redeemCredit _ amt _ => amt ≤ s.walletCredit
        transition := checkoutTransition
        step_sound := by
          intro s e s' hInv hAuth hStep
          cases e with
          | settleWithReceipt receiptId claimed paidAmt snapVer spot =>
              rcases hAuth with ⟨_, hPaidEq, hExpEq⟩
              rcases hStep with ⟨_, rfl⟩
              refine ⟨?_, hInv.2⟩
              intro _
              exact hPaidEq.trans hExpEq
          | redeemCredit reqId amt snapVer =>
              rcases hStep with ⟨_, rfl⟩
              exact hInv } }

/-! ## 2. Instantiating Orthogonal Algebraic Laws (Zero Domain-Specific DSL Clauses) -/

/-- Contextual receipt agreement instantiated from `ObservationLaw.agreement`. -/
def receiptContextAgreement : ObservationLaw CheckoutState CheckoutEffect CheckoutContext CheckoutContext :=
  ObservationLaw.agreement "receipt-context-agreement"
    (fun
      | .settleWithReceipt _ ctx _ _ _ => some ctx
      | .redeemCredit _ _ _ => none)
    (fun s =>
      { orderId := s.orderId, merchantId := s.merchantId, expectedAmount := s.expectedAmount })

/-- Optimistic snapshot version fencing instantiated from the same `ObservationLaw.agreement`. -/
def snapshotVersionAgreement : ObservationLaw CheckoutState CheckoutEffect Nat Nat :=
  ObservationLaw.agreement "snapshot-version-agreement"
    (fun
      | .settleWithReceipt _ _ _ snapVer _ => some snapVer
      | .redeemCredit _ _ snapVer => some snapVer)
    (fun s => s.version)

/-- Bounded price deviation envelope instantiated from `ObservationLaw.boundedDiff`. -/
def referencePriceEnvelope : ObservationLaw CheckoutState CheckoutEffect Int Int :=
  ObservationLaw.boundedDiff "reference-price-envelope-5"
    (fun
      | .settleWithReceipt _ _ _ _ spot => some spot
      | .redeemCredit _ _ _ => none)
    (fun s => s.referencePrice)
    5

def receiptIdempotency : IdempotencyLaw CheckoutState CheckoutEffect Nat :=
  { name := "receipt-idempotency"
    reqKey := fun
      | .settleWithReceipt rid _ _ _ _ => some rid
      | .redeemCredit rid _ _ => some rid
    seenKeys := fun s k => k ∈ s.seenReceipts }

def forbidBlockedAccount : SealedGuard CheckoutState CheckoutEffect :=
  forbid_rule "forbid-blocked-checkout" (s : CheckoutState) (_e : CheckoutEffect)
    reason: "blocked accounts are unconditionally forbidden"
    :- s.blocked = true

def underpaidSettlementThreat : ThreatGoal CheckoutState :=
  threat_query "underpaid-settlement" (s : CheckoutState)
    severity: "critical"
    ?- (s.settled && (s.paidAmount < s.expectedAmount))

/-- Hardened specification assembled strictly from orthogonal `business_refine` clauses. -/
def hardenedCheckoutSpec : BusinessSpec CheckoutState CheckoutEffect :=
  business_refine baseCheckoutSpec where
    sealed_guard: forbidBlockedAccount
    idempotency:  receiptIdempotency
    observation:  receiptContextAgreement
    observation:  snapshotVersionAgreement
    observation:  referencePriceEnvelope
    threat:       underpaidSettlementThreat
    contract:     assumes: ["cashier-hmac-valid", "reference-feed-fresh"]
                  guarantees: ["checkout-context-bound", "checkout-version-fenced"]

/-! ## 3. Kernel-Checked Invariants & Refinement Transfers -/

theorem hardenedCheckoutSpec_refines_base :
    BusinessRefines hardenedCheckoutSpec baseCheckoutSpec := by
  apply stackBusinessMixins_refines
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (withSealedGuard_conservative _).refines
  · exact (withIdempotency_conservative _).refines
  · exact (withObservation_conservative _).refines
  · exact (withObservation_conservative _).refines
  · exact (withObservation_conservative _).refines
  · exact (withThreat_conservative _).refines
  · exact (withAssumeGuarantee_conservative _ _).refines

/-- Cross-order receipt substitution rejected even for a fresh unseen receipt ID. -/
theorem receipt_context_mismatch_rejected :
    let orderB : CheckoutState :=
      { orderId := 2, merchantId := 7, expectedAmount := 100
        paidAmount := 0, walletCredit := 100, settled := false, blocked := false
        version := 0, referencePrice := 100, seenReceipts := [], netExtraction := 0 }
    let receiptForOrderA : CheckoutEffect :=
      .settleWithReceipt 9001 { orderId := 1, merchantId := 7, expectedAmount := 10 } 10 0 100
    ¬ hardenedCheckoutSpec.protocol.authorized orderB receiptForOrderA := by
  dsimp only
  intro hAuth
  have hCtx : ({ orderId := 1, merchantId := 7, expectedAmount := 10 } : CheckoutContext) =
      { orderId := 2, merchantId := 7, expectedAmount := 100 } := hAuth.1.1.2
  cases hCtx

/-- Stale-snapshot concurrent debit rejected once version advances from 0 to 1. -/
theorem stale_snapshot_debit_rejected :
    let afterFirstDebit : CheckoutState :=
      { orderId := 2, merchantId := 7, expectedAmount := 100
        paidAmount := 0, walletCredit := 20, settled := false, blocked := false
        version := 1, referencePrice := 100, seenReceipts := [41], netExtraction := 0 }
    let staleSecondDebit : CheckoutEffect := .redeemCredit 42 80 0
    ¬ hardenedCheckoutSpec.protocol.authorized afterFirstDebit staleSecondDebit := by
  dsimp only
  intro hAuth
  have hVer : (0 : Nat) = 1 := hAuth.1.1.1.2
  cases hVer

/-- Excessive spot-vs-reference deviation (`|135 - 100| = 35 > 5`) rejected. -/
theorem reference_price_excess_rejected :
    let st : CheckoutState :=
      { orderId := 2, merchantId := 7, expectedAmount := 100
        paidAmount := 0, walletCredit := 100, settled := false, blocked := false
        version := 0, referencePrice := 100, seenReceipts := [], netExtraction := 0 }
    let skewedSettlement : CheckoutEffect :=
      .settleWithReceipt 9002 { orderId := 2, merchantId := 7, expectedAmount := 100 } 100 0 135
    ¬ hardenedCheckoutSpec.protocol.authorized st skewedSettlement := by
  dsimp only
  intro hAuth
  have hDrift : Int.natAbs ((135 : Int) - 100) ≤ 5 := hAuth.1.1.1.1.2
  omega

/-- Negative guard blocks transitions unconditionally for blocked accounts. -/
theorem blocked_account_rejected (s : CheckoutState) (e : CheckoutEffect)
    (hBlocked : s.blocked = true) :
    ¬ hardenedCheckoutSpec.protocol.authorized s e := by
  intro hAuth
  exact hAuth.2 hBlocked

private theorem baseCheckoutSpec_netExtraction_const :
    ∀ {s0 s1 : CheckoutState} {tr : List CheckoutEffect},
      AuthorizedTrace baseCheckoutSpec.protocol.toEffectSystem s0 tr s1 →
      s1.netExtraction = s0.netExtraction
  | _, _, _, .nil _ => rfl
  | _, _, _, .step (effect := e) _ hStep hRest => by
      have ih := baseCheckoutSpec_netExtraction_const hRest
      cases e with
      | settleWithReceipt _ _ _ _ _ =>
          rcases hStep with ⟨_, rfl⟩
          exact ih
      | redeemCredit _ _ _ =>
          rcases hStep with ⟨_, rfl⟩
          exact ih

theorem baseCheckoutSpec_nonIncreasingPotential :
    NonIncreasingPotential baseCheckoutSpec (fun s => s.netExtraction) := by
  intro s0 tr s1 _ hTr
  dsimp only
  have hEq := baseCheckoutSpec_netExtraction_const hTr
  omega

/-- O(1) transfer of `NonIncreasingPotential` to the hardened refinement stack. -/
theorem hardenedCheckoutSpec_nonIncreasingPotential :
    NonIncreasingPotential hardenedCheckoutSpec (fun s => s.netExtraction) :=
  hardenedCheckoutSpec_refines_base.preserves_tracePotentialBound
    (fun s => s.netExtraction) 0 baseCheckoutSpec_nonIncreasingPotential

/-! ## 4. Constructive Backward Refutation of Unbound Receipt Acceptance -/

structure UnboundReceiptState where
  orderBPaid : Bool
  orderBAmountPaid : Nat
  deriving DecidableEq, Repr

inductive UnboundReceiptAction where
  | substituteCheapReceipt
  deriving DecidableEq, Repr

def unboundReceiptSys : BackwardSystem UnboundReceiptState UnboundReceiptAction where
  isInit s := s.orderBPaid == false && s.orderBAmountPaid == 0
  stepRel s a s' :=
    match a with
    | .substituteCheapReceipt =>
        s.orderBPaid = false ∧ s' = { orderBPaid := true, orderBAmountPaid := 10 }
  predecessors s :=
    if s.orderBPaid == true && s.orderBAmountPaid == 10 then
      [(.substituteCheapReceipt, { orderBPaid := false, orderBAmountPaid := 0 })]
    else []
  pred_sound := by
    intro s a prev hMem
    cases a
    split at hMem
    · next hCond =>
        simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hMem
        rcases hMem with rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨hPaid, hAmt⟩
        refine ⟨rfl, ?_⟩
        cases s
        simp only at hPaid hAmt
        subst hPaid; subst hAmt; rfl
    · simp at hMem

def unboundReceiptSpec : BusinessSpec UnboundReceiptState UnboundReceiptAction :=
  { name := "unbound-receipt-checkout"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [threat_query "underpaid-order" (s : UnboundReceiptState)
        ?- (s.orderBPaid && s.orderBAmountPaid < 100)] }

def unboundReceiptStates : List UnboundReceiptState :=
  [{ orderBPaid := false, orderBAmountPaid := 0 },
   { orderBPaid := true, orderBAmountPaid := 10 }]

#guard (match refuteBusinessThreats unboundReceiptSpec unboundReceiptSys unboundReceiptStates 4 32 with
  | .refuted tr => tr.steps.length == 1
  | _ => false)

-- Open assume-guarantee boundary frontier enumerated explicitly before external discharge.
#guard openAssumptions [hardenedCheckoutSpec.toContractNode 1] ==
  [("checkout-service", "cashier-hmac-valid"),
   ("checkout-service", "reference-feed-fresh")]

-- Complete kernel axiom audit (`0 sorryAx`, `0 native_decide`).
#print axioms hardenedCheckoutSpec_refines_base
#print axioms receipt_context_mismatch_rejected
#print axioms stale_snapshot_debit_rejected
#print axioms reference_price_excess_rejected
#print axioms blocked_account_rejected
#print axioms hardenedCheckoutSpec_nonIncreasingPotential

end LeanPoo.Examples.Business.CrossPartyCheckoutAndOracle
