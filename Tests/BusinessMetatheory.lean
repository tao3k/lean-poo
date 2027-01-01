import LeanPoo.Business.Metatheory
import Examples.BusinessOrderSettlement

/-!
  Metatheory Verification & Axiom Audit (`Tests/BusinessMetatheory.lean`).

  Audits every scientific metatheorem of the POO-based Lean-Prolog DSL
  (`LeanPoo.Business.Metatheory`), confirming:
  - Behavioral refinement preorder & trace simulation (`BusinessRefines`)
  - Meet-semilattice commutativity / associativity / idempotence of `sealed_rule`
  - Zero-brittleness conservative extension of `business_refine`
  - Forward-proof ↔ backward-resolution Prolog duality (zero spurious counterexamples)
  - Non-vacuity witness & strict kernel-only axioms (`0 sorryAx`, `0 native_decide`).
-/

namespace LeanPoo.Tests.BusinessMetatheory

open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Examples.BusinessOrderSettlement
open LeanPoo.Functional.Transformation
open scoped LeanPoo.Business.Syntax

/-- Apply `stackBusinessMixins_conservative` directly to the Order Settlement
policy stack, obtaining refinement, identical `inv`, identical `transition`,
and preserved `isSealedConsistent` in one step. -/
theorem orderPolicyStack_conservative :
    let refined := business_refine baseOrderSpec where
      sealed_guard: riskCeilingGuard
      idempotency:  refundIdempotencyLaw
      threat:       (threat_query "conservation-broken" (s : OrderState)
        ?- (s.userBal + s.merchantBal + s.feeBal != s.totalSupply))
      contract:     assumes: ["gateway-auth-verified"] guarantees: ["order-conservation"]
    BusinessRefines refined baseOrderSpec ∧
      refined.protocol.inv = baseOrderSpec.protocol.inv ∧
      refined.protocol.transition = baseOrderSpec.protocol.transition ∧
      (baseOrderSpec.isSealedConsistent → refined.isSealedConsistent) := by
  apply stackBusinessMixins_conservative
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact withSealedGuard_conservative _
  · exact withIdempotency_conservative _
  · exact withThreat_conservative _
  · exact withAssumeGuarantee_conservative _ _

/-- Order-independence check on concrete Order Settlement guards:
stacking `[riskCeilingGuard, gatewayAuthGuard]` vs `[gatewayAuthGuard, riskCeilingGuard]`
admits the exact same transitions. -/
theorem orderGuards_commute (s : OrderState) (e : OrderEffect) :
    let specRG := business_refine baseOrderSpec where
      sealed_guard: riskCeilingGuard
      sealed_guard: gatewayAuthGuard
    let specGR := business_refine baseOrderSpec where
      sealed_guard: gatewayAuthGuard
      sealed_guard: riskCeilingGuard
    specRG.protocol.authorized s e ↔ specGR.protocol.authorized s e :=
  business_refine_sealed_guard_order_independent baseOrderSpec
    riskCeilingGuard gatewayAuthGuard s e

-- Axiom audit: every metatheorem must rely strictly on Lean core axioms
-- (`0 sorryAx`, `0 native_decide`).
#print axioms BusinessRefines.trace_inclusion
#print axioms BusinessRefines.transfers_trace_property
#print axioms BusinessRefines.cannot_bypass_parent_sealedGuards
#print axioms stackBusinessMixins_refines
#print axioms stackBusinessMixins_conservative
#print axioms sealedGuard_comm
#print axioms sealedGuard_assoc
#print axioms sealedGuard_idem
#print axioms sealedGuard_top_identity
#print axioms sealedGuard_bottom_absorbs
#print axioms sealed_rule_horn_conjunction_eq
#print axioms business_refine_sealed_guard_order_independent
#print axioms prolog_duality_proof_precludes_refutation
#print axioms prolog_duality_refutation_precludes_inductive_inv
#print axioms prolog_duality_refinement_preserves_nonrefutability
#print axioms dsl_non_vacuity_witness
#print axioms orderPolicyStack_conservative
#print axioms orderGuards_commute

end LeanPoo.Tests.BusinessMetatheory
