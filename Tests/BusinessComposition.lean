import LeanPoo.Business.Monitor

/-!
  Self-Contained Composition, Commutativity & Runtime Monitor Audit
  (`Tests/BusinessComposition.lean`).

  Strictly decoupled from `Examples/`: exercises `BusinessSpec.product`,
  `BusinessRefines.product`, `ObservationalCommutes`, `DiamondCommutes`,
  `diamondCommutes_trace_swap`, `RuntimeMonitor.enforceTrace`,
  `RuntimeMonitor.validateTrace`, and monitor lifting combinators with a full
  kernel `#print axioms` audit (`0 sorryAx`, `0 native_decide`).
-/

namespace LeanPoo.Tests.BusinessComposition

open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open scoped LeanPoo.Business.Syntax

structure CounterA where
  val : Nat
  deriving DecidableEq, Repr

structure CounterB where
  val : Nat
  deriving DecidableEq, Repr

def specA : BusinessSpec CounterA Nat where
  name := "counter-a"
  protocol :=
    { inv := fun s => s.val ≤ 100
      authorized := fun s e => s.val + e ≤ 100
      transition := fun s e s' => s' = { val := s.val + e }
      step_sound := fun _ _ _ _ hAuth hTrans => by subst hTrans; exact hAuth }

def specB : BusinessSpec CounterB Nat where
  name := "counter-b"
  protocol :=
    { inv := fun s => s.val ≤ 50
      authorized := fun s e => s.val + e ≤ 50
      transition := fun s e s' => s' = { val := s.val + e }
      step_sound := fun _ _ _ _ hAuth hTrans => by subst hTrans; exact hAuth }

def guardMaxStepA : SealedGuard CounterA Nat :=
  sealed_rule "a-max-10" (_s : CounterA) (e : Nat) :- e ≤ 10

def guardMaxStepB : SealedGuard CounterB Nat :=
  sealed_rule "b-max-5" (_s : CounterB) (e : Nat) :- e ≤ 5

def refinedA : BusinessSpec CounterA Nat :=
  applyBusinessMixin (withSealedGuard guardMaxStepA) specA

def refinedB : BusinessSpec CounterB Nat :=
  applyBusinessMixin (withSealedGuard guardMaxStepB) specB

theorem refinedProduct_refines_baseProduct :
    BusinessRefines (refinedA.product refinedB) (specA.product specB) :=
  BusinessRefines.product
    ((withSealedGuard_conservative guardMaxStepA).refines specA specA)
    ((withSealedGuard_conservative guardMaxStepB).refines specB specB)

theorem product_commutes_disjoint (e1 e2 : Nat) :
    StateCommutes (specA.product specB) (.inl e1) (.inr e2) :=
  BusinessSpec.product_disjoint_commutes specA specB
    (fun _ _ _ _ h1 h2 => h1.trans h2.symm)
    (fun _ _ _ _ h1 h2 => h1.trans h2.symm)
    e1 e2

theorem refinedProduct_commutes_disjoint (e1 e2 : Nat) :
    StateCommutes (refinedA.product refinedB) (.inl e1) (.inr e2) :=
  refinedProduct_refines_baseProduct.preserves_observationalCommutes
    id (.inl e1) (.inr e2) (product_commutes_disjoint e1 e2)

def monitorA : RuntimeMonitor specA where
  decideAuth := fun s e => decide (s.val + e ≤ 100)
  applyStep := fun s e => some { val := s.val + e }
  sound_auth := fun _ _ h => of_decide_eq_true (p := _ ≤ 100) h
  sound_step := fun _ _ _ _ h => (Option.some.inj h).symm

def monitorB : RuntimeMonitor specB where
  decideAuth := fun s e => decide (s.val + e ≤ 50)
  applyStep := fun s e => some { val := s.val + e }
  sound_auth := fun _ _ h => of_decide_eq_true (p := _ ≤ 50) h
  sound_step := fun _ _ _ _ h => (Option.some.inj h).symm

def refinedMonitorA : RuntimeMonitor refinedA :=
  monitorA.refineGuard guardMaxStepA (fun _ e => decide (e ≤ 10))
    (fun _ _ h => of_decide_eq_true (p := _ ≤ 10) h)

def refinedMonitorB : RuntimeMonitor refinedB :=
  monitorB.refineGuard guardMaxStepB (fun _ e => decide (e ≤ 5))
    (fun _ _ h => of_decide_eq_true (p := _ ≤ 5) h)

def prodMonitor : RuntimeMonitor (refinedA.product refinedB) :=
  refinedMonitorA.product refinedMonitorB

def enforcedSample : MonitorTraceResult (CounterA × CounterB) (Nat ⊕ Nat) :=
  prodMonitor.enforceTrace ({ val := 0 }, { val := 0 })
    [.inl 7, .inl 25, .inr 4, .inr 9, .inl 3]

#guard enforcedSample.finalState == ({ val := 10 }, { val := 4 })
#guard enforcedSample.accepted == [.inl 7, .inr 4, .inl 3]
#guard enforcedSample.rejected == [.inl 25, .inr 9]

#guard prodMonitor.validateTrace ({ val := 0 }, { val := 0 })
  [(.inl 7, ({ val := 7 }, { val := 0 })),
   (.inr 4, ({ val := 7 }, { val := 4 })),
   (.inl 3, ({ val := 10 }, { val := 4 }))] == true

#guard prodMonitor.validateTrace ({ val := 0 }, { val := 0 })
  [(.inl 25, ({ val := 25 }, { val := 0 }))] == false

theorem enforcedSample_inv_holds :
    (refinedA.product refinedB).protocol.inv enforcedSample.finalState :=
  prodMonitor.enforceTrace_preserves_inv
    ({ val := 0 }, { val := 0 })
    [.inl 7, .inl 25, .inr 4, .inr 9, .inl 3]
    ⟨by change 0 ≤ 100; omega, by change 0 ≤ 50; omega⟩

-- Complete kernel axiom audit (`0 sorryAx`, `0 native_decide`).
#print axioms BusinessSpec.product_anyThreatActive
#print axioms BusinessSpec.product_trace_sound
#print axioms BusinessSpec.product_nonInterference_left
#print axioms BusinessSpec.product_nonInterference_right
#print axioms BusinessSpec.product_trace_project_left
#print axioms BusinessSpec.product_trace_project_right
#print axioms BusinessRefines.product
#print axioms BusinessRefines.preserves_observationalCommutes
#print axioms BusinessSpec.product_disjoint_diamond
#print axioms BusinessSpec.product_disjoint_commutes
#print axioms diamondCommutes_trace_swap
#print axioms RuntimeMonitor.step_sound
#print axioms RuntimeMonitor.enforceTrace_sound_trace
#print axioms RuntimeMonitor.enforceTrace_preserves_inv
#print axioms RuntimeMonitor.enforceTrace_preserves_tracePotentialBound
#print axioms RuntimeMonitor.enforceTrace_preserves_nonInterference
#print axioms RuntimeMonitor.validateTrace_sound
#print axioms RuntimeMonitor.validateTrace_preserves_inv
#print axioms refinedProduct_refines_baseProduct
#print axioms refinedProduct_commutes_disjoint
#print axioms enforcedSample_inv_holds

end LeanPoo.Tests.BusinessComposition
