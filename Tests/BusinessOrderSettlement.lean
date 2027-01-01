import Examples.BusinessOrderSettlement
import LeanPoo.Quint.Emit

/-!
  Executable & Kernel Axiom Verification Tests for `LeanPoo.Business` and the
  5-Seeded-Vulnerability Order Settlement Example (`Examples.BusinessOrderSettlement`).
-/

open LeanPoo.Business
open LeanPoo.Examples.BusinessOrderSettlement
open LeanPoo.Verification
open LeanPoo.Quint

-- 1. Non-SMT policy locked (`includeApalache = false`)
#guard strictNonSmtQuintProfile.includeApalache == false
#guard strictNonSmtQuintProfile.includeSim == true
#guard strictNonSmtQuintProfile.includeTlc == true

-- 2. All 5 seeded vulnerability injections caught with concrete witnesses
#guard (refuteBusinessThreats vuln1Spec vuln1Sys vuln1States 4 32 == .refuted vuln1ExpectedTrace)
#guard (refuteBusinessThreats vuln2Spec vuln2Sys vuln2States 4 32 == .refuted vuln2ExpectedTrace)
#guard (refuteBusinessThreats vuln3Spec vuln3Sys vuln3States 4 32 == .refuted vuln3ExpectedTrace)
#guard (refuteEconomicLaw splitOrderNoArbitrageLaw == some (100, 100))
#guard ((checkBusinessClosure [buggyGatewayNode, settlementNode] []).isEmpty == false)
#guard ((evalCallsiteGuardOnText settlementCallsiteGuard buggyGatewaySnippet).isEmpty == false)

-- 3. Root-cause fixes verified
#guard (exactSplit 15 == (14, 1))
#guard (fixedProportionalPrice (100 + 100) ≤ fixedProportionalPrice 100 + fixedProportionalPrice 100)
#guard (evalCallsiteGuardOnText settlementCallsiteGuard fixedGatewaySnippet == [])
#guard (checkBusinessClosure [fixedGatewayNode, settlementNode] ["gateway-auth-callsite-guarded"] == [])

-- 4. Counterexample JSON wire round-trip (`leanpoo.counterexample.v1` + `AttackTrace.toJson`)
#guard ((CounterexampleWitness.fromJson? vuln3CounterexampleWitness.toJson).isSome)
#guard ((CounterexampleWitness.fromJson? vuln4CounterexampleWitness.toJson).isSome)
#guard (!(vuln2ExpectedTrace.toJsonString encodeFinState encodeFinAction).isEmpty)

-- 5. Single-source QntSpec emission produces valid module & invariants
#guard ((orderSettlementQntSpec.emitModule.splitOn "module order_settlement").length > 1)
#guard ((orderSettlementQntSpec.emitModule.splitOn "no_conservation_broken").length > 1)
#guard ((orderSettlementQntSpec.emitModule.splitOn "no_double_refund").length > 1)

-- 6. Kernel axiom audits (`0 sorryAx`, `0 native_decide`)
#print axioms withSealedGuard_cannot_bypass
#print axioms withSealedGuard_trace_sound
#print axioms withIdempotency_rejects_replay
#print axioms refuteBusinessThreats_disproves_safety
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
