import LeanPoo.Business.Projection
import LeanPoo.Verification.AlgorithmicRefutation

/-!
  Order Settlement Vertical Slice Benchmark with Five Seeded Business-Logic
  Vulnerability Injections (`Examples.Business.OrderSettlement`).

  Demonstrates `LeanPoo.Business` end-to-end on a realistic financial domain
  (Order Settlement + Conservation + Risk Ceiling + VIP/Promo + Idempotent
  Refund + Cross-Service Gateway Auth) under a strictly non-SMT pipeline
  (`strictNonSmtQuintProfile.includeApalache = false`, Lean 4 kernel proofs +
  `BackwardSearch` + `AlgorithmicRefutation` + `ContractClosureModel` + `QntSpec`):

  1. **Vuln 1 — VIP Policy Override / Risk-Ceiling Bypass**:
     Buggy OOP-style child weakening `requires` refuted via `BackwardSearch`;
     prevented structurally by `withSealedGuard` (`contract-and`).
  2. **Vuln 2 — Duplicate Refund Replay / Idempotency Bypass**:
     Buggy omission of request-key tracking refuted via 3-step `AttackTrace`;
     blocked structurally by `withIdempotency`.
  3. **Vuln 3 — Conservation / Rounding-Fee Drain**:
     Buggy floor-truncated fee split refuted via `BackwardSearch` &
     `refuteOptimization`; fixed at root cause by exact remainder accounting.
  4. **Vuln 4 — Split-Order Subadditivity & Promo Non-Commutativity Arbitrage**:
     2-trace economic hyperproperties refuted via `refuteEconomicLaw` &
     `refuteCommutativity` with `leanpoo.counterexample.v1` JSON export;
     fixed at root cause by proportional superadditive pricing.
  5. **Vuln 5 — Cross-Service Gateway → Settlement Missing Auth Assumption**:
     Caught fail-closed by `checkBusinessClosure` (`assumeGuaranteeClosure`)
     and `evalCallsiteGuardOnText` (`callsiteMustGuard`); fixed at root cause.

  Every proof and refutation runs strictly inside the Lean 4 kernel
  (`0 sorryAx`, `0 native_decide`).
-/

namespace LeanPoo.Examples.Business.OrderSettlement

open LeanPoo.Business
open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Quint

/-! ## 1. Unbounded Order Settlement Domain & Kernel-Safe `BusinessSpec` -/

inductive OrderPhase where
  | created
  | paid
  | shipped
  | refunded
  deriving DecidableEq, Repr

structure OrderState where
  phase : OrderPhase
  userBal : Nat
  merchantBal : Nat
  feeBal : Nat
  totalSupply : Nat
  refundedKeys : List Nat
  riskCeiling : Nat
  authVerified : Bool
  deriving DecidableEq, Repr

inductive OrderEffect where
  | pay (amount : Nat)
  | ship
  | refund (reqId amount : Nat) (isVip : Bool)
  deriving DecidableEq, Repr

/-- Exact remainder-preserving fee split (root-cause fix for Vuln 3):
fee takes `amount / 10`, merchant takes `amount - fee`, so zero cents vanish. -/
def exactSplit (amount : Nat) : Nat × Nat :=
  let fee := amount / 10
  (amount - fee, fee)

theorem exactSplit_conserves (amount : Nat) :
    (exactSplit amount).1 + (exactSplit amount).2 = amount := by
  unfold exactSplit
  dsimp only
  omega

/-- Conservation invariant for unbounded balances. -/
def orderConservationInv (s : OrderState) : Prop :=
  s.userBal + s.merchantBal + s.feeBal = s.totalSupply

/-- Base authorization rules for legal order transitions. -/
def baseOrderAuthorized (s : OrderState) (e : OrderEffect) : Prop :=
  match e with
  | .pay amount => s.phase = .created ∧ amount > 0 ∧ amount ≤ s.userBal
  | .ship => s.phase = .paid
  | .refund _ amount _ =>
      (s.phase = .paid ∨ s.phase = .shipped) ∧ amount > 0 ∧ amount ≤ s.merchantBal

/-- Base deterministic transition relation with automatic framing of untouched fields. -/
def baseOrderTransition (s : OrderState) (e : OrderEffect) (s' : OrderState) : Prop :=
  match e with
  | .pay amount =>
      let (mShare, fShare) := exactSplit amount
      s' = { s with
        phase := .paid
        userBal := s.userBal - amount
        merchantBal := s.merchantBal + mShare
        feeBal := s.feeBal + fShare }
  | .ship =>
      s' = { s with phase := .shipped }
  | .refund reqId amount _ =>
      s' = { s with
        phase := .refunded
        userBal := s.userBal + amount
        merchantBal := s.merchantBal - amount
        refundedKeys := reqId :: s.refundedKeys }

/-- Kernel-checked base `Protocol` preserving exact balance conservation across
arbitrary unbounded `Nat` balances and amounts. -/
@[instance_reducible] def baseOrderProtocol : Protocol OrderState OrderEffect where
  inv := orderConservationInv
  authorized := baseOrderAuthorized
  transition := baseOrderTransition
  step_sound := by
    intro s e s' hInv hAuth hTr
    unfold orderConservationInv at hInv ⊢
    cases e with
    | pay amount =>
        simp only [baseOrderAuthorized, baseOrderTransition] at hAuth hTr
        subst hTr
        have hSplit := exactSplit_conserves amount
        dsimp only
        omega
    | ship =>
        simp only [baseOrderTransition] at hTr
        subst hTr
        exact hInv
    | refund reqId amount isVip =>
        simp only [baseOrderAuthorized, baseOrderTransition] at hAuth hTr
        subst hTr
        dsimp only
        omega

/-- Base `BusinessSpec` prototype before stacking compliance/security mixins. -/
def baseOrderSpec : BusinessSpec OrderState OrderEffect :=
  { name := "order-settlement"
    protocol := baseOrderProtocol
    conservation :=
      [{ name := "balance-conservation"
         total := fun s => Int.ofNat (s.userBal + s.merchantBal + s.feeBal) }]
    threats :=
      [{ name := "conservation-broken"
         isAttack := fun s => s.userBal + s.merchantBal + s.feeBal != s.totalSupply }] }

/-- Sealed compliance guard (Vuln 1 fix): no refund may exceed `s.riskCeiling`,
regardless of `isVip`. -/
def riskCeilingGuard : SealedGuard OrderState OrderEffect :=
  { name := "risk-ceiling"
    admits := fun s e =>
      match e with
      | .refund _ amount _ => amount ≤ s.riskCeiling
      | _ => True
    reason := "refund amount must not exceed compliance risk ceiling" }

/-- Replay-prevention law (Vuln 2 fix): each refund `reqId` executes at most once. -/
def refundIdempotencyLaw : IdempotencyLaw OrderState OrderEffect Nat :=
  { name := "refund-idempotency"
    reqKey := fun e =>
      match e with
      | .refund reqId _ _ => some reqId
      | _ => none
    seenKeys := fun s k => k ∈ s.refundedKeys }

/-- Cross-service gateway auth guard (Vuln 5 fix). -/
def gatewayAuthGuard : SealedGuard OrderState OrderEffect :=
  { name := "gateway-auth"
    admits := fun s _ => s.authVerified = true
    reason := "gateway must authenticate request before settlement" }

/-- Full production `BusinessSpec` built purely by stacking POO mixins. -/
def safeOrderSpec : BusinessSpec OrderState OrderEffect :=
  stackBusinessMixins
    [ withSealedGuard riskCeilingGuard
    , withIdempotency refundIdempotencyLaw
    , withSealedGuard gatewayAuthGuard
    , withAssumeGuarantee
        ["gateway-auth-verified"]
        ["order-conservation", "idempotent-refund", "risk-ceiling-enforced"]
    ] baseOrderSpec

/-- Kernel soundness of the composed `safeOrderSpec` across arbitrary finite traces. -/
theorem safeOrderSpec_trace_sound
    {s0 s1 : OrderState} {tr : List OrderEffect}
    (hInit : orderConservationInv s0)
    (hTr : AuthorizedTrace safeOrderSpec.protocol.toEffectSystem s0 tr s1) :
    orderConservationInv s1 :=
  safeOrderSpec.trace_sound hInit hTr

/-- Incremental proof reuse demo: adding a brand-new child policy mixin
(`vipAuditCapGuard`) transfers `orderConservationInv` across all traces in
one line without re-proving any base settlement step. -/
def vipAuditCapGuard : SealedGuard OrderState OrderEffect :=
  { name := "vip-audit-cap"
    admits := fun _ e =>
      match e with
      | .refund _ amount true => amount ≤ 500
      | _ => True
    reason := "VIP fast-track refund audit cap" }

def vipAuditedOrderSpec : BusinessSpec OrderState OrderEffect :=
  applyBusinessMixin (withSealedGuard vipAuditCapGuard) safeOrderSpec

theorem vipAuditedOrderSpec_reuses_proof
    {s0 s1 : OrderState} {tr : List OrderEffect}
    (hInit : orderConservationInv s0)
    (hTr : AuthorizedTrace vipAuditedOrderSpec.protocol.toEffectSystem s0 tr s1) :
    orderConservationInv s1 :=
  withSealedGuard_trace_sound safeOrderSpec vipAuditCapGuard hInit hTr

/-- **Structural Non-Bypassability (Vuln 1 Prevention)**: even with an arbitrary
child `SealedGuard`, `safeOrderSpec` NEVER admits a VIP refund exceeding `s.riskCeiling`. -/
theorem vuln1_sealed_guard_prevents_vip_bypass
    (childGuard : SealedGuard OrderState OrderEffect)
    (s : OrderState) (reqId amount : Nat) (hOver : s.riskCeiling < amount) :
    ¬ (applyBusinessMixin (withSealedGuard childGuard) safeOrderSpec).protocol.authorized
        s (.refund reqId amount true) := by
  intro hAuth
  have hSafe : safeOrderSpec.protocol.authorized s (.refund reqId amount true) := hAuth.1
  have hCeiling : amount ≤ s.riskCeiling := hSafe.2
  omega

/-- **Structural Replay Prevention (Vuln 2 Prevention)**: once `reqId` is in
`s.refundedKeys`, `safeOrderSpec` provably rejects replaying that refund. -/
theorem vuln2_idempotency_blocks_replay
    (s : OrderState) (reqId amount : Nat) (isVip : Bool)
    (hSeen : reqId ∈ s.refundedKeys) :
    ¬ safeOrderSpec.protocol.authorized s (.refund reqId amount isVip) := by
  intro hAuth
  have hIdem : refundIdempotencyLaw.admits s (.refund reqId amount isVip) := hAuth.1.2
  exact hIdem hSeen

/-! ## 2. Finite Adversarial Model for Seeded Vulnerability Injections 1, 2, 3 -/

/-- Compact finite state for bounded `BackwardSearch` refutation of injected bugs
1 (VIP override), 2 (double-refund replay), and 3 (rounding-fee drain). -/
structure FinState where
  stepTag : Nat       -- 0 = created, 1 = paid, 2 = refundedOnce, 3 = refundedTwice
  userBal : Nat
  merchantBal : Nat
  feeBal : Nat
  riskViolated : Bool
  doubleRefunded : Bool
  deriving DecidableEq, Repr

inductive FinAction where
  | payExact (amt : Nat)
  | payBuggyRound (amt : Nat)
  | refundNormal (amt : Nat)
  | refundVipBypass (amt : Nat)
  | refundReplay (amt : Nat)
  deriving DecidableEq, Repr

def finInit : FinState :=
  { stepTag := 0, userBal := 100, merchantBal := 0, feeBal := 0,
    riskViolated := false, doubleRefunded := false }

def finIsInit (s : FinState) : Bool := s == finInit

def encodeFinState (s : FinState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("stepTag", Lean.Json.num s.stepTag)
    , ("userBal", Lean.Json.num s.userBal)
    , ("merchantBal", Lean.Json.num s.merchantBal)
    , ("feeBal", Lean.Json.num s.feeBal)
    , ("riskViolated", .bool s.riskViolated)
    , ("doubleRefunded", .bool s.doubleRefunded) ]

def encodeFinAction : FinAction → Lean.Json
  | .payExact amt => Lean.Json.mkObj [("op", .str "payExact"), ("amount", Lean.Json.num amt)]
  | .payBuggyRound amt => Lean.Json.mkObj [("op", .str "payBuggyRound"), ("amount", Lean.Json.num amt)]
  | .refundNormal amt => Lean.Json.mkObj [("op", .str "refundNormal"), ("amount", Lean.Json.num amt)]
  | .refundVipBypass amt => Lean.Json.mkObj [("op", .str "refundVipBypass"), ("amount", Lean.Json.num amt)]
  | .refundReplay amt => Lean.Json.mkObj [("op", .str "refundReplay"), ("amount", Lean.Json.num amt)]

/-- Dummy base protocol for attaching `ThreatGoal`s onto finite mutant models. -/
private def finSpecWithThreats (name : String) (threats : List (ThreatGoal FinState)) :
    BusinessSpec FinState FinAction :=
  { name := name
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := threats }

private def mkFinBackwardSystem (states : List FinState)
    (stepFn : FinState → List (FinAction × FinState)) :
    BackwardSystem FinState FinAction where
  isInit := finIsInit
  stepRel := fun s a s' => (a, s') ∈ stepFn s
  predecessors := forwardPredecessors states stepFn
  pred_sound := fun s' a s hMem => forwardPredecessors_sound states stepFn s' a s hMem

/-! ### Injection 1: Buggy VIP Override Weakening Risk Ceiling (`riskCeiling = 50`) -/

def vuln1StepFn (s : FinState) : List (FinAction × FinState) :=
  if s.stepTag == 0 then
    [(.payExact 100, { s with stepTag := 1, userBal := 0, merchantBal := 90, feeBal := 10 })]
  else if s.stepTag == 1 then
    [ (.refundNormal 40, { s with stepTag := 2, userBal := 40, merchantBal := 50 })
    , (.refundVipBypass 80,
        { s with stepTag := 2, userBal := 80, merchantBal := 10, riskViolated := true }) ]
  else []

def vuln1States : List FinState :=
  [ finInit
  , { finInit with stepTag := 1, userBal := 0, merchantBal := 90, feeBal := 10 }
  , { finInit with stepTag := 2, userBal := 40, merchantBal := 50, feeBal := 10 }
  , { finInit with stepTag := 2, userBal := 80, merchantBal := 10, feeBal := 10, riskViolated := true } ]

def vuln1Spec : BusinessSpec FinState FinAction :=
  finSpecWithThreats "vuln1-vip-override"
    [{ name := "risk-ceiling-bypassed", isAttack := fun s => s.riskViolated }]

def vuln1Sys : BackwardSystem FinState FinAction :=
  mkFinBackwardSystem vuln1States vuln1StepFn

def vuln1ExpectedTrace : AttackTrace FinState FinAction :=
  { initial := finInit
    steps :=
      [ (.payExact 100, { finInit with stepTag := 1, userBal := 0, merchantBal := 90, feeBal := 10 })
      , (.refundVipBypass 80,
          { finInit with stepTag := 2, userBal := 80, merchantBal := 10, feeBal := 10, riskViolated := true }) ] }

theorem vuln1_backward_finds_vip_bypass :
    refuteBusinessThreats vuln1Spec vuln1Sys vuln1States 4 32 = .refuted vuln1ExpectedTrace := by
  rfl

theorem vuln1_vip_override_refuted :
    ¬ (∀ s, Reachable vuln1Sys.isInit vuln1Sys.stepRel s → vuln1Spec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety vuln1Spec vuln1Sys vuln1States 4 32 vuln1ExpectedTrace
    vuln1_backward_finds_vip_bypass

/-! ### Injection 2: Buggy Duplicate Refund Replay (Missing Idempotency Guard) -/

def vuln2StepFn (s : FinState) : List (FinAction × FinState) :=
  if s.stepTag == 0 then
    [(.payExact 100, { s with stepTag := 1, userBal := 0, merchantBal := 90, feeBal := 10 })]
  else if s.stepTag == 1 then
    [(.refundNormal 40, { s with stepTag := 2, userBal := 40, merchantBal := 50 })]
  else if s.stepTag == 2 then
    -- Bug: omits reqId ∈ refundedKeys guard, allowing identical reqId refund replay
    [(.refundReplay 40, { s with stepTag := 3, userBal := 80, merchantBal := 10, doubleRefunded := true })]
  else []

def vuln2States : List FinState :=
  [ finInit
  , { finInit with stepTag := 1, userBal := 0, merchantBal := 90, feeBal := 10 }
  , { finInit with stepTag := 2, userBal := 40, merchantBal := 50, feeBal := 10 }
  , { finInit with stepTag := 3, userBal := 80, merchantBal := 10, feeBal := 10, doubleRefunded := true } ]

def vuln2Spec : BusinessSpec FinState FinAction :=
  finSpecWithThreats "vuln2-double-refund"
    [{ name := "double-refund-replay", isAttack := fun s => s.doubleRefunded }]

def vuln2Sys : BackwardSystem FinState FinAction :=
  mkFinBackwardSystem vuln2States vuln2StepFn

def vuln2ExpectedTrace : AttackTrace FinState FinAction :=
  { initial := finInit
    steps :=
      [ (.payExact 100, { finInit with stepTag := 1, userBal := 0, merchantBal := 90, feeBal := 10 })
      , (.refundNormal 40, { finInit with stepTag := 2, userBal := 40, merchantBal := 50, feeBal := 10 })
      , (.refundReplay 40,
          { finInit with stepTag := 3, userBal := 80, merchantBal := 10, feeBal := 10, doubleRefunded := true }) ] }

theorem vuln2_backward_finds_double_refund :
    refuteBusinessThreats vuln2Spec vuln2Sys vuln2States 4 32 = .refuted vuln2ExpectedTrace := by
  rfl

theorem vuln2_double_refund_refuted :
    ¬ (∀ s, Reachable vuln2Sys.isInit vuln2Sys.stepRel s → vuln2Spec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety vuln2Spec vuln2Sys vuln2States 4 32 vuln2ExpectedTrace
    vuln2_backward_finds_double_refund

/-! ### Injection 3: Conservation / Rounding-Fee Drain -/

/-- Buggy independent floor-truncation split: loses 1 cent on any amount not divisible by 10. -/
def buggyRoundingSplit (amount : Nat) : Nat × Nat :=
  (amount * 9 / 10, amount / 10)

def vuln3StepFn (s : FinState) : List (FinAction × FinState) :=
  if s.stepTag == 0 then
    let (mShare, fShare) := buggyRoundingSplit 15
    [(.payBuggyRound 15, { s with stepTag := 1, userBal := 85, merchantBal := mShare, feeBal := fShare })]
  else []

def vuln3States : List FinState :=
  [ finInit
  , { finInit with stepTag := 1, userBal := 85, merchantBal := 13, feeBal := 1 } ]

def vuln3Spec : BusinessSpec FinState FinAction :=
  finSpecWithThreats "vuln3-rounding-drain"
    [{ name := "conservation-broken"
       isAttack := fun s => s.userBal + s.merchantBal + s.feeBal != 100 }]

def vuln3Sys : BackwardSystem FinState FinAction :=
  mkFinBackwardSystem vuln3States vuln3StepFn

def vuln3ExpectedTrace : AttackTrace FinState FinAction :=
  { initial := finInit
    steps :=
      [(.payBuggyRound 15, { finInit with stepTag := 1, userBal := 85, merchantBal := 13, feeBal := 1 })] }

theorem vuln3_backward_finds_rounding_drain :
    refuteBusinessThreats vuln3Spec vuln3Sys vuln3States 4 32 = .refuted vuln3ExpectedTrace := by
  rfl

theorem vuln3_rounding_drain_refuted :
    ¬ (∀ s, Reachable vuln3Sys.isInit vuln3Sys.stepRel s → vuln3Spec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety vuln3Spec vuln3Sys vuln3States 4 32 vuln3ExpectedTrace
    vuln3_backward_finds_rounding_drain

/-- Also refuted algebraically via `AlgorithmicRefutation.refuteOptimization`
against `exactSplit` on witness `amount = 15`. -/
theorem vuln3_split_optimization_refuted :
    refuteOptimization [10, 15, 20] exactSplit buggyRoundingSplit
      (fun _ a b => a == b) = some 15 := rfl

theorem vuln3_split_equivalence_disproved :
    ¬ (∀ amt : Nat, (exactSplit amt == buggyRoundingSplit amt) = true) :=
  refuteOptimization_disproves [10, 15, 20] exactSplit buggyRoundingSplit
    (fun _ a b => a == b) 15 vuln3_split_optimization_refuted

def vuln3CounterexampleWitness : CounterexampleWitness :=
  exportOptimizationCounterexample "order-fee-split-conservation" 15 exactSplit buggyRoundingSplit
    (fun n => Lean.Json.mkObj [("amount", Lean.Json.num n)])
    (fun p => Lean.Json.mkObj [("merchant", Lean.Json.num p.1), ("fee", Lean.Json.num p.2)])
    "buggy independent floor truncation drains 1 cent on amount=15"

/-! ### Injection 4: Split-Order Subadditivity & Promo Non-Commutativity Arbitrage -/

/-- Buggy threshold flat-coupon pricing: `$20` off every order `>= 100`.
Splitting a `200` order into `(100, 100)` yields `80 + 80 = 160 < 180`! -/
def buggyFlatCouponPrice (subtotal : Nat) : Nat :=
  if subtotal ≥ 100 then subtotal - 20 else subtotal

def splitOrderNoArbitrageLaw : EconomicLaw (Nat × Nat) :=
  { name := "split-order-no-arbitrage"
    witnesses := [(50, 50), (100, 100), (120, 120)]
    holds := fun p => decide (buggyFlatCouponPrice (p.1 + p.2) ≤
      buggyFlatCouponPrice p.1 + buggyFlatCouponPrice p.2) }

theorem vuln4_finds_split_order_witness :
    refuteEconomicLaw splitOrderNoArbitrageLaw = some (100, 100) := rfl

theorem vuln4_split_order_arbitrage_refuted :
    ¬ (∀ p : Nat × Nat, splitOrderNoArbitrageLaw.holds p = true) :=
  refuteEconomicLaw_disproves splitOrderNoArbitrageLaw (100, 100)
    vuln4_finds_split_order_witness

def vuln4CounterexampleWitness : CounterexampleWitness :=
  exportEconomicCounterexample splitOrderNoArbitrageLaw (100, 100)
    (fun p => Lean.Json.mkObj [("orderA", Lean.Json.num p.1), ("orderB", Lean.Json.num p.2)])
    (Lean.Json.mkObj [("maxCombinedPrice", Lean.Json.num (buggyFlatCouponPrice 100 + buggyFlatCouponPrice 100))])
    (Lean.Json.mkObj [("observedCombinedPrice", Lean.Json.num (buggyFlatCouponPrice 200))])
    "splitting a 200 order into 100+100 saves 20 via threshold-cliff coupon arbitrage"

/-- Promo stacking non-commutativity: applying flat `-20` then `-10%` gives `72`,
whereas `-10%` then flat `-20` gives `70` on a `100` cart. -/
inductive PromoKind where
  | flat20
  | pct10
  deriving DecidableEq, Repr

def applyPromo (p : PromoKind) (price : Nat) : Nat :=
  match p with
  | .flat20 => price - 20
  | .pct10 => price - price / 10

def composePromoPrice (cart : Nat) (p1 p2 : PromoKind) : Nat :=
  applyPromo p2 (applyPromo p1 cart)

theorem vuln4_promo_noncommutativity_refuted :
    ¬ (∀ p1 p2 : PromoKind,
        (composePromoPrice 100 p1 p2 == composePromoPrice 100 p2 p1) = true) :=
  refuteBinaryLaw_disproves [(.flat20, .pct10)]
    (fun p1 p2 => composePromoPrice 100 p1 p2 == composePromoPrice 100 p2 p1)
    (.flat20, .pct10) rfl

/-- Root-cause fix for Vuln 4: proportional 10% discount has zero threshold cliff,
making split-order arbitrage mathematically impossible for ALL `(a, b : Nat)`. -/
def fixedProportionalPrice (subtotal : Nat) : Nat :=
  subtotal - subtotal / 10

theorem vuln4_fixed_price_no_split_arbitrage (a b : Nat) :
    fixedProportionalPrice (a + b) ≤ fixedProportionalPrice a + fixedProportionalPrice b := by
  unfold fixedProportionalPrice
  omega

/-! ### Injection 5: Cross-Service Gateway → Settlement Missing Auth Assumption -/

def buggyGatewayNode : ContractNodeSpec :=
  { id := "api-gateway", rank := 1, assumes := [], guarantees := [] }

def fixedGatewayNode : ContractNodeSpec :=
  { id := "api-gateway"
    rank := 1
    assumes := ["gateway-auth-callsite-guarded"]
    guarantees := ["gateway-auth-verified"] }

def settlementNode : ContractNodeSpec :=
  safeOrderSpec.toContractNode 2

/-- Buggy cross-service graph: `order-settlement` assumes `"gateway-auth-verified"`,
but `api-gateway` fails to guarantee it — caught fail-closed! -/
theorem vuln5_missing_gateway_assumption_caught :
    (checkBusinessClosure [buggyGatewayNode, settlementNode] []).isEmpty = false := rfl

/-- Callsite guard check catches an unguarded Scheme gateway session borrow
whose return value is passed to settlement without checking `auth-verified?`. -/
def settlementCallsiteGuard : CallsiteGuardSpec :=
  { calleeTokens := ["(gateway-session-ref"]
    guardTokens := ["auth-verified?"]
    windowLines := 3 }

def buggyGatewaySnippet : String :=
  "(def (handle-checkout req)\n  (def sess (gateway-session-ref req))\n  (settle-order! sess))"

def fixedGatewaySnippet : String :=
  "(def (handle-checkout req)\n  (def sess (gateway-session-ref req))\n  (unless (auth-verified? sess) (error \"unauthenticated\"))\n  (settle-order! sess))"

/-- Root-cause fix: `api-gateway` (rank 1) discharges `"gateway-auth-verified"`
backed by passing blocking premise `"gateway-auth-callsite-guarded"`. -/
theorem vuln5_fixed_closure_passes :
    checkBusinessClosure [fixedGatewayNode, settlementNode] ["gateway-auth-callsite-guarded"] = [] := rfl

/-! ## 3. Single-Source `QntSpec` Projection (Non-SMT Policy Locked) -/

/-- Minimal `QntSpec` projection of the safe Order Settlement state machine
with automatic frame conditions and projected negated threat invariants. -/
def orderSettlementQntSpec : QntSpec :=
  QntSpec.stack
    [ projectThreatInvariants
        [ ("conservation_broken",
            QntExpr.ne
              (QntExpr.add (QntExpr.add (.var "userBal") (.var "merchantBal")) (.var "feeBal"))
              (.var "totalSupply"))
        , ("double_refund",
            QntExpr.gt (.var "refundCount") (.int 1)) ]
    , QntSpec.addActions
        [ { name := "pay"
            guards :=
              [ QntExpr.eq (.var "phase") (.int 0)
              , QntExpr.eq (.var "authVerified") (.bool true) ]
            updates :=
              [ ("phase", .int 1)
              , ("userBal", .int 0)
              , ("merchantBal", .int 90)
              , ("feeBal", .int 10) ] }
        , { name := "refund"
            guards :=
              [ QntExpr.eq (.var "phase") (.int 1)
              , QntExpr.eq (.var "authVerified") (.bool true)
              , QntExpr.eq (.var "refundCount") (.int 0) ]
            updates :=
              [ ("phase", .int 2)
              , ("userBal", .int 40)
              , ("merchantBal", .int 50)
              , ("refundCount", .int 1) ] } ]
    , QntSpec.addVars
        [ { name := "phase", ty := .int, init := .int 0 }
        , { name := "userBal", ty := .int, init := .int 100 }
        , { name := "merchantBal", ty := .int, init := .int 0 }
        , { name := "feeBal", ty := .int, init := .int 0 }
        , { name := "totalSupply", ty := .int, init := .int 100 }
        , { name := "refundCount", ty := .int, init := .int 0 }
        , { name := "authVerified", ty := .bool, init := .bool true } ]
    ] (QntSpec.empty "order_settlement")

theorem orderSettlementQntSpec_frames_untouched_slots :
    ∀ act ∈ orderSettlementQntSpec.actions, ∀ v ∈ orderSettlementQntSpec.vars,
      v.name ∈ act.updatedVars ∨ v.name ∈ orderSettlementQntSpec.frameVars act := by
  intro act _ v hv
  exact frameVars_cover_all_vars orderSettlementQntSpec act v hv


/-! ## 8. Self-Verification Checks & Kernel Axiom Audit -/

#guard strictNonSmtQuintProfile.includeApalache == false
#guard (refuteBusinessThreats vuln1Spec vuln1Sys vuln1States 4 32 == .refuted vuln1ExpectedTrace)
#guard (refuteBusinessThreats vuln2Spec vuln2Sys vuln2States 4 32 == .refuted vuln2ExpectedTrace)
#guard (refuteBusinessThreats vuln3Spec vuln3Sys vuln3States 4 32 == .refuted vuln3ExpectedTrace)
#guard (refuteEconomicLaw splitOrderNoArbitrageLaw == some (100, 100))
#guard ((checkBusinessClosure [buggyGatewayNode, settlementNode] []).isEmpty == false)
#guard ((evalCallsiteGuardOnText settlementCallsiteGuard buggyGatewaySnippet).isEmpty == false)
#guard (exactSplit 15 == (14, 1))
#guard (evalCallsiteGuardOnText settlementCallsiteGuard fixedGatewaySnippet == [])
#guard (checkBusinessClosure [fixedGatewayNode, settlementNode] ["gateway-auth-callsite-guarded"] == [])
#guard ((CounterexampleWitness.fromJson? vuln3CounterexampleWitness.toJson).isSome)
#guard ((CounterexampleWitness.fromJson? vuln4CounterexampleWitness.toJson).isSome)
#guard ((orderSettlementQntSpec.emitModule.splitOn "module order_settlement").length > 1)
#guard ((orderSettlementQntSpec.emitModule.splitOn "no_conservation_broken").length > 1)

#print axioms safeOrderSpec_trace_sound
#print axioms vipAuditedOrderSpec_reuses_proof
#print axioms vuln1_vip_override_refuted
#print axioms vuln1_sealed_guard_prevents_vip_bypass
#print axioms vuln2_double_refund_refuted
#print axioms vuln2_idempotency_blocks_replay
#print axioms vuln3_rounding_drain_refuted
#print axioms vuln3_split_equivalence_disproved
#print axioms vuln4_split_order_arbitrage_refuted
#print axioms vuln4_promo_noncommutativity_refuted
#print axioms vuln4_fixed_price_no_split_arbitrage
#print axioms vuln5_missing_gateway_assumption_caught
#print axioms vuln5_fixed_closure_passes
#print axioms orderSettlementQntSpec_frames_untouched_slots

end LeanPoo.Examples.Business.OrderSettlement
