import LeanPoo.Business.Syntax
import Examples.BusinessOrderSettlement

/-!
  Tests for the Declarative Lean-Prolog-Style Business Rule & Query DSL
  (`Tests/BusinessSyntax.lean`).
-/

namespace LeanPoo.Tests.BusinessSyntax

open LeanPoo.Business
open scoped LeanPoo.Business.Syntax
open LeanPoo.Examples.BusinessOrderSettlement
open LeanPoo.Functional.Transformation

/-- Horn-clause `sealed_rule` combining two premises via `:- p1; p2`. -/
def declarativeVipGuard : SealedGuard OrderState OrderEffect :=
  sealed_rule "vip-risk-and-auth" (s : OrderState) (e : OrderEffect)
    reason: "authenticated refund must obey risk ceiling"
    :- s.authVerified = true;
       match e with
       | .refund _ amt _ => amt ≤ s.riskCeiling
       | _ => True

/-- Prolog-style threat query (`?-`). -/
def declarativeConservationThreat : ThreatGoal OrderState :=
  threat_query "conservation-broken" (s : OrderState)
    severity: "critical"
    ?- (s.userBal + s.merchantBal + s.feeBal != s.totalSupply)

/-- Declarative relational economic hyperproperty (`economic_law`). -/
def declarativeSplitLaw : EconomicLaw (Nat × Nat) :=
  economic_law "split-order-no-arbitrage" (p : Nat × Nat)
    witnesses: [(50, 50), (100, 100)]
    ?- decide (buggyFlatCouponPrice (p.1 + p.2) ≤
        buggyFlatCouponPrice p.1 + buggyFlatCouponPrice p.2)

/-- Full declarative `business_refine` prototype assembly. -/
def declarativeOrderSpec : BusinessSpec OrderState OrderEffect :=
  business_refine baseOrderSpec where
    sealed_guard: declarativeVipGuard
    idempotency:  refundIdempotencyLaw
    threat:       declarativeConservationThreat
    contract:     assumes: ["gateway-auth-verified"] guarantees: ["order-conservation"]

/-- Kernel trace soundness transfers automatically through `business_refine`! -/
theorem declarativeOrderSpec_trace_sound
    {s0 s1 : OrderState} {tr : List OrderEffect}
    (hInit : orderConservationInv s0)
    (hTr : AuthorizedTrace declarativeOrderSpec.protocol.toEffectSystem s0 tr s1) :
    orderConservationInv s1 :=
  declarativeOrderSpec.trace_sound hInit hTr

/-- Any effect authorized by `declarativeOrderSpec` obeys BOTH Horn premises. -/
theorem declarativeOrderSpec_enforces_horn_premises
    (s : OrderState) (reqId amt : Nat) (isVip : Bool)
    (hAuth : declarativeOrderSpec.protocol.authorized s (.refund reqId amt isVip)) :
    s.authVerified = true ∧ amt ≤ s.riskCeiling :=
  hAuth.2

-- Refutation through declarative `economic_law` catches `(100, 100)`.
#guard (refuteEconomicLaw declarativeSplitLaw == some (100, 100))

-- Threat query triggers on broken conservation state.
#guard declarativeOrderSpec.anyThreatActive
  { phase := .paid, userBal := 85, merchantBal := 13, feeBal := 1,
    totalSupply := 100, refundedKeys := [], riskCeiling := 50, authVerified := true } == true

-- Cross-service contract projection preserves `assumes` & `guarantees`.
#guard (declarativeOrderSpec.toContractNode 2).assumes == ["gateway-auth-verified"]
#guard (declarativeOrderSpec.toContractNode 2).guarantees == ["order-conservation"]

#print axioms declarativeOrderSpec_trace_sound
#print axioms declarativeOrderSpec_enforces_horn_premises

end LeanPoo.Tests.BusinessSyntax
