import LeanPoo.Business.Metatheory

/-!
  Self-Contained Metatheory Verification & Axiom Audit (`Tests/BusinessMetatheory.lean`).

  Strictly decoupled from `Examples/`: audits every scientific metatheorem of
  `LeanPoo.Business.Metatheory` and `LeanPoo.Business.Combinators` strictly
  inside the Lean 4 kernel (`0 sorryAx`, `0 native_decide`, zero SMT in TCB).
-/

namespace LeanPoo.Tests.BusinessMetatheory

open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open scoped LeanPoo.Business.Syntax

structure TwoTenantState where
  balA : Nat
  balB : Nat
  seen : List Nat
  deriving DecidableEq, Repr

inductive TwoTenantEffect where
  | touchA (reqId : Nat) (delta : Nat)
  | touchB (reqId : Nat) (delta : Nat)
  deriving DecidableEq, Repr

def baseTwoTenantSpec : BusinessSpec TwoTenantState TwoTenantEffect :=
  { name := "two-tenant-base"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s e s' =>
          match e with
          | .touchA reqId d => s' = { s with balA := s.balA + d, seen := reqId :: s.seen }
          | .touchB reqId d => s' = { s with balB := s.balB + d, seen := reqId :: s.seen }
        step_sound := fun _ _ _ _ _ _ => trivial } }

def guardMaxDelta : SealedGuard TwoTenantState TwoTenantEffect :=
  sealed_rule "max-delta" (_s : TwoTenantState) (e : TwoTenantEffect)
    :- match e with | .touchA _ d => d ≤ 100 | .touchB _ d => d ≤ 100

def guardPositiveDelta : SealedGuard TwoTenantState TwoTenantEffect :=
  sealed_rule "pos-delta" (_s : TwoTenantState) (e : TwoTenantEffect)
    :- match e with | .touchA _ d => 0 < d | .touchB _ d => 0 < d

def reqIdempotency : IdempotencyLaw TwoTenantState TwoTenantEffect Nat :=
  { name := "req-idempotency"
    reqKey := fun | .touchA r _ => some r | .touchB r _ => some r
    seenKeys := fun s k => k ∈ s.seen }

/-- Conservative extension theorem applied to a 4-clause `business_refine` stack. -/
theorem twoTenantStack_conservative :
    let refined := business_refine baseTwoTenantSpec where
      sealed_guard: guardMaxDelta
      idempotency:  reqIdempotency
      threat:       (threat_query "bal-overflow" (s : TwoTenantState) ?- (s.balA > 10000))
      contract:     assumes: ["tenant-auth"] guarantees: ["tenant-isolation"]
    BusinessRefines refined baseTwoTenantSpec ∧
      refined.protocol.inv = baseTwoTenantSpec.protocol.inv ∧
      refined.protocol.transition = baseTwoTenantSpec.protocol.transition ∧
      (baseTwoTenantSpec.isSealedConsistent → refined.isSealedConsistent) := by
  apply stackBusinessMixins_conservative
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact withSealedGuard_conservative _
  · exact withIdempotency_conservative _
  · exact withThreat_conservative _
  · exact withAssumeGuarantee_conservative _ _

/-- Order-independence of declarative `sealed_guard:` clauses. -/
theorem twoTenantGuards_commute (s : TwoTenantState) (e : TwoTenantEffect) :
    let specAB := business_refine baseTwoTenantSpec where
      sealed_guard: guardMaxDelta
      sealed_guard: guardPositiveDelta
    let specBA := business_refine baseTwoTenantSpec where
      sealed_guard: guardPositiveDelta
      sealed_guard: guardMaxDelta
    specAB.protocol.authorized s e ↔ specBA.protocol.authorized s e :=
  business_refine_sealed_guard_order_independent baseTwoTenantSpec
    guardMaxDelta guardPositiveDelta s e

/-- Base cross-tenant non-interference: tenant B actions never mutate `balA`. -/
theorem base_tenantA_nonInterference :
    SliceNonInterference baseTwoTenantSpec (fun s => s.balA)
      (fun e => match e with | .touchB _ _ => True | .touchA _ _ => False) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | step _ hStep _ ih =>
      rename_i a e b c trRest
      have hE := hDisj e (List.mem_cons_self ..)
      cases e with
      | touchA _ _ => exact False.elim hE
      | touchB _ _ =>
          rcases hStep with rfl
          exact ih (fun e' he' => hDisj e' (List.mem_cons_of_mem _ he'))

/-- O(1) transfer of cross-tenant non-interference through `business_refine`. -/
theorem refined_tenantA_nonInterference :
    let refined := business_refine baseTwoTenantSpec where
      sealed_guard: guardMaxDelta
      sealed_guard: guardPositiveDelta
      idempotency:  reqIdempotency
    SliceNonInterference refined (fun s => s.balA)
      (fun e => match e with | .touchB _ _ => True | .touchA _ _ => False) := by
  have hRef : BusinessRefines
      (business_refine baseTwoTenantSpec where
        sealed_guard: guardMaxDelta
        sealed_guard: guardPositiveDelta
        idempotency:  reqIdempotency)
      baseTwoTenantSpec := by
    apply stackBusinessMixins_refines
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact (withSealedGuard_conservative _).refines
    · exact (withSealedGuard_conservative _).refines
    · exact (withIdempotency_conservative _).refines
  exact hRef.preserves_nonInterference _ _ base_tenantA_nonInterference

/-- Trace-potential bound transfer across arbitrary POO refinements. -/
theorem refined_nonIncreasingPotential :
    let refined := business_refine baseTwoTenantSpec where
      sealed_guard: guardMaxDelta
      idempotency:  reqIdempotency
    NonIncreasingPotential refined (fun _ => 0) := by
  have hRef : BusinessRefines
      (business_refine baseTwoTenantSpec where
        sealed_guard: guardMaxDelta
        idempotency:  reqIdempotency)
      baseTwoTenantSpec := by
    apply stackBusinessMixins_refines
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (withSealedGuard_conservative _).refines
    · exact (withIdempotency_conservative _).refines
  exact hRef.preserves_tracePotentialBound (fun _ => 0) 0 (fun _ _ _ _ _ => by dsimp only; omega)

/-- Downward-closed forbid dominance across a multi-layer refinement stack. -/
theorem refined_forbid_dominates (s : TwoTenantState) :
    let baseForbidden := applyBusinessMixin
      (withForbid "no-zero-delta"
        (fun _ e => match e with | .touchA _ d => d = 0 | .touchB _ d => d = 0)
        "zero delta forbidden")
      baseTwoTenantSpec
    let refined := business_refine baseForbidden where
      sealed_guard: guardMaxDelta
      idempotency:  reqIdempotency
    ¬ refined.protocol.authorized s (.touchA 7 0) := by
  apply forbid_dominates_any_refinement_stack baseTwoTenantSpec
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (withSealedGuard_conservative _).refines
    · exact (withIdempotency_conservative _).refines
  · rfl

-- Complete kernel axiom audit (`0 sorryAx`, `0 native_decide`).
#print axioms BusinessRefines.trace_inclusion
#print axioms BusinessRefines.transfers_trace_property
#print axioms BusinessRefines.transfers_twoTrace_property
#print axioms BusinessRefines.preserves_nonInterference
#print axioms BusinessRefines.preserves_tracePotentialBound
#print axioms BusinessRefines.cannot_bypass_parent_sealedGuards
#print axioms stackBusinessMixins_refines
#print axioms stackBusinessMixins_conservative
#print axioms withObservation_conservative
#print axioms withForbid_conservative
#print axioms forbid_dominates_any_refinement_stack
#print axioms withLifecycle_policyMixin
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
#print axioms twoTenantStack_conservative
#print axioms twoTenantGuards_commute
#print axioms refined_tenantA_nonInterference
#print axioms refined_nonIncreasingPotential
#print axioms refined_forbid_dominates

end LeanPoo.Tests.BusinessMetatheory
