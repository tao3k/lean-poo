import LeanPoo.Business.Monitor

/-!
  Decoupled Complex Case: Composed Multi-Service Workflow, Commutativity &
  Certified Runtime Enforcement (`Examples/Business/ComposedWorkflowAndMonitor.lean`).

  Demonstrates how independent service prototypes compose algebraically without
  hardcoded domain keywords:
  1. `ledgerSpec` (payment/escrow ledger with exact supply conservation) and
     `inventorySpec` (warehouse stock reservation with exact unit conservation)
     are defined and proved independently.
  2. `workflowProduct := ledgerSpec.product inventorySpec` composes both services
     functorially over `(LedgerState × InventoryState)` and
     `(LedgerEffect ⊕ InventoryEffect)`, yielding free bilateral
     `SliceNonInterference`, trace projection, and cross-service
     `DiamondCommutes` + `diamondCommutes_trace_swap`.
  3. `coordinatedWorkflow` refines `workflowProduct` via `business_refine` with
     an optimistic version-agreement `ObservationLaw`, a `forbid_rule` freeze
     veto, and a non-increasing `TracePotentialBound` on over-commit exposure.
  4. `workflowMonitor` lifts component `RuntimeMonitor`s via `RuntimeMonitor.product`,
     `refineObservation`, and `refineForbid`, suppressing adversarial interleaved
     requests and validating concrete execution logs strictly inside Lean's kernel
     (`0 sorryAx`, `0 native_decide`).
-/

namespace Examples.Business.ComposedWorkflowAndMonitor

open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open scoped LeanPoo.Business.Syntax

/-! ## 1. Independent Service 1: Conserved Payment Ledger -/

structure LedgerState where
  available : Int
  escrowed : Int
  totalSupply : Int
  version : Nat
  frozen : Bool
  deriving DecidableEq, Repr

inductive LedgerEffect where
  | reserve (expectedVer : Nat) (amt : Int)
  | compensate (expectedVer : Nat) (amt : Int)
  deriving DecidableEq, Repr

def ledgerStep (s : LedgerState) (e : LedgerEffect) : Option LedgerState :=
  match e with
  | .reserve _ amt =>
      if 0 < amt && amt ≤ s.available then
        some { s with available := s.available - amt, escrowed := s.escrowed + amt }
      else none
  | .compensate _ amt =>
      if 0 < amt && amt ≤ s.escrowed then
        some { s with available := s.available + amt, escrowed := s.escrowed - amt }
      else none

def ledgerSpec : BusinessSpec LedgerState LedgerEffect where
  name := "payment-ledger"
  protocol :=
    { inv := fun s =>
        0 ≤ s.available ∧ 0 ≤ s.escrowed ∧ s.available + s.escrowed = s.totalSupply
      authorized := fun s e =>
        match e with
        | .reserve _ amt => 0 < amt ∧ amt ≤ s.available
        | .compensate _ amt => 0 < amt ∧ amt ≤ s.escrowed
      transition := fun s e s' => ledgerStep s e = some s'
      step_sound := by
        intro s e s' hInv hAuth hStep
        cases e with
        | reserve _ amt =>
            simp only [ledgerStep, hAuth.1, hAuth.2, decide_true, Bool.and_self,
              ↓reduceIte, Option.some.injEq] at hStep
            subst hStep; dsimp only
            exact ⟨by omega, by omega, by omega⟩
        | compensate _ amt =>
            simp only [ledgerStep, hAuth.1, hAuth.2, decide_true, Bool.and_self,
              ↓reduceIte, Option.some.injEq] at hStep
            subst hStep; dsimp only
            exact ⟨by omega, by omega, by omega⟩ }
  guarantees := ["ledger-supply-conserved"]

/-! ## 2. Independent Service 2: Conserved Warehouse Inventory -/

structure InventoryState where
  inStock : Int
  held : Int
  totalUnits : Int
  deriving DecidableEq, Repr

inductive InventoryEffect where
  | hold (units : Int)
  | release (units : Int)
  deriving DecidableEq, Repr

def inventoryStep (s : InventoryState) (e : InventoryEffect) : Option InventoryState :=
  match e with
  | .hold u =>
      if 0 < u && u ≤ s.inStock then
        some { s with inStock := s.inStock - u, held := s.held + u }
      else none
  | .release u =>
      if 0 < u && u ≤ s.held then
        some { s with inStock := s.inStock + u, held := s.held - u }
      else none

def inventorySpec : BusinessSpec InventoryState InventoryEffect where
  name := "warehouse-inventory"
  protocol :=
    { inv := fun s =>
        0 ≤ s.inStock ∧ 0 ≤ s.held ∧ s.inStock + s.held = s.totalUnits
      authorized := fun s e =>
        match e with
        | .hold u => 0 < u ∧ u ≤ s.inStock
        | .release u => 0 < u ∧ u ≤ s.held
      transition := fun s e s' => inventoryStep s e = some s'
      step_sound := by
        intro s e s' hInv hAuth hStep
        cases e with
        | hold u =>
            simp only [inventoryStep, hAuth.1, hAuth.2, decide_true, Bool.and_self,
              ↓reduceIte, Option.some.injEq] at hStep
            subst hStep; dsimp only
            exact ⟨by omega, by omega, by omega⟩
        | release u =>
            simp only [inventoryStep, hAuth.1, hAuth.2, decide_true, Bool.and_self,
              ↓reduceIte, Option.some.injEq] at hStep
            subst hStep; dsimp only
            exact ⟨by omega, by omega, by omega⟩ }
  guarantees := ["inventory-units-conserved"]

/-! ## 3. Functorial Product, Free Commutativity & Trace-Swap Reduction -/

abbrev WorkflowState := LedgerState × InventoryState
abbrev WorkflowEffect := LedgerEffect ⊕ InventoryEffect

def workflowProduct : BusinessSpec WorkflowState WorkflowEffect :=
  ledgerSpec.product inventorySpec

/-- Cross-service disjoint effects commute deterministically on full state. -/
theorem workflow_cross_service_commutes (eL : LedgerEffect) (eI : InventoryEffect) :
    StateCommutes workflowProduct (.inl eL) (.inr eI) :=
  BusinessSpec.product_disjoint_commutes ledgerSpec inventorySpec
    (fun _ _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2))
    (fun _ _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2))
    eL eI

/-- Adjacent cross-service steps can be reordered anywhere in an interleaved
workflow trace without altering the final state. -/
theorem workflow_cross_service_swap
    {eL : LedgerEffect} {eI : InventoryEffect}
    {s0 sFinal : WorkflowState} {pre post : List WorkflowEffect}
    (hInit : workflowProduct.protocol.inv s0)
    (hTr : AuthorizedTrace workflowProduct.protocol.toEffectSystem
      s0 (pre ++ [.inl eL, .inr eI] ++ post) sFinal) :
    AuthorizedTrace workflowProduct.protocol.toEffectSystem
      s0 (pre ++ [.inr eI, .inl eL] ++ post) sFinal :=
  diamondCommutes_trace_swap workflowProduct
    (BusinessSpec.product_disjoint_diamond ledgerSpec inventorySpec eL eI)
    hInit hTr

/-! ## 4. Cross-Service Coordination via Standard Orthogonal Primitives -/

def ledgerVersionAgreement : ObservationLaw WorkflowState WorkflowEffect Nat Nat :=
  ObservationLaw.agreement "ledger-version-fence"
    (fun
      | .inl (.reserve v _) => some v
      | .inl (.compensate v _) => some v
      | .inr _ => none)
    (fun s => s.1.version)

def ledgerFrozenPred (s : WorkflowState) (e : WorkflowEffect) : Prop :=
  s.1.frozen = true ∧ match e with | .inl _ => True | .inr _ => False

def coordinatedWorkflow : BusinessSpec WorkflowState WorkflowEffect :=
  applyBusinessMixin
    (withForbid "deny-frozen-ledger" ledgerFrozenPred "frozen ledger denies payment effects")
    (applyBusinessMixin (withObservation ledgerVersionAgreement) workflowProduct)

theorem coordinatedWorkflow_refines_product :
    BusinessRefines coordinatedWorkflow workflowProduct :=
  let mid := applyBusinessMixin (withObservation ledgerVersionAgreement) workflowProduct
  BusinessRefines.trans
    ((withForbid_conservative "deny-frozen-ledger" ledgerFrozenPred
        "frozen ledger denies payment effects").refines mid mid)
    ((withObservation_conservative ledgerVersionAgreement).refines
        workflowProduct workflowProduct)

/-- O(1) transfer of cross-service commutativity into the refined workflow. -/
theorem coordinatedWorkflow_commutes (eL : LedgerEffect) (eI : InventoryEffect) :
    StateCommutes coordinatedWorkflow (.inl eL) (.inr eI) :=
  coordinatedWorkflow_refines_product.preserves_observationalCommutes
    id (.inl eL) (.inr eI) (workflow_cross_service_commutes eL eI)

private theorem coordinatedWorkflow_const_totals :
    ∀ {s0 s1 : WorkflowState} {tr : List WorkflowEffect},
      AuthorizedTrace coordinatedWorkflow.protocol.toEffectSystem s0 tr s1 →
      s1.1.totalSupply = s0.1.totalSupply ∧ s1.2.totalUnits = s0.2.totalUnits
  | _, _, _, .nil _ => ⟨rfl, rfl⟩
  | _, _, _, .step (before := sa) (middle := sb) (effect := e) _ hStep hRest => by
      have hTail := coordinatedWorkflow_const_totals hRest
      have hStepEq : sb.1.totalSupply = sa.1.totalSupply ∧ sb.2.totalUnits = sa.2.totalUnits := by
        cases e with
        | inl eL =>
            rcases hStep with ⟨hL, hR⟩
            cases eL with
            | reserve v amt =>
                change ledgerStep sa.1 (.reserve v amt) = some sb.1 at hL
                dsimp only [ledgerStep] at hL
                split at hL
                · have hEq := Option.some.inj hL
                  exact ⟨by rw [← hEq], congrArg InventoryState.totalUnits hR⟩
                · cases hL
            | compensate v amt =>
                change ledgerStep sa.1 (.compensate v amt) = some sb.1 at hL
                dsimp only [ledgerStep] at hL
                split at hL
                · have hEq := Option.some.inj hL
                  exact ⟨by rw [← hEq], congrArg InventoryState.totalUnits hR⟩
                · cases hL
        | inr eI =>
            rcases hStep with ⟨hI, hL⟩
            cases eI with
            | hold u =>
                change inventoryStep sa.2 (.hold u) = some sb.2 at hI
                dsimp only [inventoryStep] at hI
                split at hI
                · have hEq := Option.some.inj hI
                  exact ⟨congrArg LedgerState.totalSupply hL, by rw [← hEq]⟩
                · cases hI
            | release u =>
                change inventoryStep sa.2 (.release u) = some sb.2 at hI
                dsimp only [inventoryStep] at hI
                split at hI
                · have hEq := Option.some.inj hI
                  exact ⟨congrArg LedgerState.totalSupply hL, by rw [← hEq]⟩
                · cases hI
      exact ⟨hTail.1.trans hStepEq.1, hTail.2.trans hStepEq.2⟩

/-- Total conserved value across both services forms a non-increasing trace
potential (`maxGain = 0`). -/
theorem coordinatedWorkflow_total_potential :
    NonIncreasingPotential coordinatedWorkflow
      (fun s => (s.1.available + s.1.escrowed) + (s.2.inStock + s.2.held)) := by
  intro s0 tr s1 hInv hTr
  have hEnd := coordinatedWorkflow.trace_sound hInv hTr
  have ⟨hSupply, hUnits⟩ := coordinatedWorkflow_const_totals hTr
  rcases hInv with ⟨⟨_, _, hS0⟩, ⟨_, _, hU0⟩⟩
  rcases hEnd with ⟨⟨_, _, hS1⟩, ⟨_, _, hU1⟩⟩
  dsimp only
  omega

/-! ## 5. Certified Runtime Monitor & Concrete Trace Conformance -/

def ledgerMonitor : RuntimeMonitor ledgerSpec where
  decideAuth := fun s e =>
    match e with
    | .reserve _ amt => decide (0 < amt) && decide (amt ≤ s.available)
    | .compensate _ amt => decide (0 < amt) && decide (amt ≤ s.escrowed)
  applyStep := ledgerStep
  sound_auth := by
    intro s e h
    cases e with
    | reserve _ amt =>
        have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    | compensate _ amt =>
        have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  sound_step := fun _ _ _ _ h => h

def inventoryMonitor : RuntimeMonitor inventorySpec where
  decideAuth := fun s e =>
    match e with
    | .hold u => decide (0 < u) && decide (u ≤ s.inStock)
    | .release u => decide (0 < u) && decide (u ≤ s.held)
  applyStep := inventoryStep
  sound_auth := by
    intro s e h
    cases e with
    | hold u =>
        have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    | release u =>
        have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  sound_step := fun _ _ _ _ h => h

def workflowMonitor : RuntimeMonitor coordinatedWorkflow :=
  ((ledgerMonitor.product inventoryMonitor).refineObservation
      ledgerVersionAgreement (fun v r => v == r)
      (fun _ _ h => beq_iff_eq.mp h)).refineForbid
    "deny-frozen-ledger" ledgerFrozenPred "frozen ledger denies payment effects"
    (fun s e =>
      match e with
      | .inl _ => s.1.frozen
      | .inr _ => false)
    (fun s e hFalse hForbid => by
      cases e with
      | inl _ =>
          dsimp only at hFalse
          rw [hForbid.1] at hFalse
          cases hFalse
      | inr _ => exact hForbid.2)

def initWorkflowState : WorkflowState :=
  ({ available := 500, escrowed := 0, totalSupply := 500, version := 3, frozen := false },
   { inStock := 20, held := 0, totalUnits := 20 })

/-- Adversarial interleaved stream containing:
1. valid reserve (`ver=3`, `amt=200`),
2. stale-version replay (`ver=2`, `amt=100` — suppressed by `ObservationLaw.agreement`),
3. valid inventory hold (`units=5`),
4. over-release attack (`units=10` — suppressed by inventory auth),
5. compensating ledger rollback (`ver=3`, `amt=200`) + inventory release (`units=5`). -/
def adversarialStream : List WorkflowEffect :=
  [ .inl (.reserve 3 200)
  , .inl (.reserve 2 100)
  , .inr (.hold 5)
  , .inr (.release 10)
  , .inl (.compensate 3 200)
  , .inr (.release 5) ]

def enforcedWorkflow : MonitorTraceResult WorkflowState WorkflowEffect :=
  workflowMonitor.enforceTrace initWorkflowState adversarialStream

#guard enforcedWorkflow.finalState == initWorkflowState
#guard enforcedWorkflow.accepted.length == 4
#guard enforcedWorkflow.rejected == [.inl (.reserve 2 100), .inr (.release 10)]

/-- Concrete execution log validation confirms conformance to `coordinatedWorkflow`. -/
def sAfterReserve : WorkflowState :=
  ({ available := 300, escrowed := 200, totalSupply := 500, version := 3, frozen := false },
   { inStock := 20, held := 0, totalUnits := 20 })

def sAfterHold : WorkflowState :=
  ({ available := 300, escrowed := 200, totalSupply := 500, version := 3, frozen := false },
   { inStock := 15, held := 5, totalUnits := 20 })

#guard workflowMonitor.validateTrace initWorkflowState
  [(.inl (.reserve 3 200), sAfterReserve), (.inr (.hold 5), sAfterHold)] == true

#guard workflowMonitor.validateTrace initWorkflowState
  [(.inl (.reserve 2 100), sAfterReserve)] == false

/-- Monitored runtime automatically inherits both joint conservation and the
non-increasing total-value potential bound on ANY untrusted stream. -/
theorem enforcedWorkflow_preserves_inv_and_potential (stream : List WorkflowEffect) :
    coordinatedWorkflow.protocol.inv
      (workflowMonitor.enforceTrace initWorkflowState stream).finalState ∧
    ((workflowMonitor.enforceTrace initWorkflowState stream).finalState.1.available +
     (workflowMonitor.enforceTrace initWorkflowState stream).finalState.1.escrowed) +
    ((workflowMonitor.enforceTrace initWorkflowState stream).finalState.2.inStock +
     (workflowMonitor.enforceTrace initWorkflowState stream).finalState.2.held) ≤
      (initWorkflowState.1.available + initWorkflowState.1.escrowed) +
      (initWorkflowState.2.inStock + initWorkflowState.2.held) + 0 := by
  have hInit : coordinatedWorkflow.protocol.inv initWorkflowState := by
    change (0 ≤ (500 : Int) ∧ 0 ≤ (0 : Int) ∧ (500 : Int) + 0 = 500) ∧
           (0 ≤ (20 : Int) ∧ 0 ≤ (0 : Int) ∧ (20 : Int) + 0 = 20)
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
  exact ⟨workflowMonitor.enforceTrace_preserves_inv initWorkflowState stream hInit,
         workflowMonitor.enforceTrace_preserves_tracePotentialBound
           (fun s => (s.1.available + s.1.escrowed) + (s.2.inStock + s.2.held))
           0 coordinatedWorkflow_total_potential initWorkflowState stream hInit⟩

#print axioms workflow_cross_service_commutes
#print axioms workflow_cross_service_swap
#print axioms coordinatedWorkflow_refines_product
#print axioms coordinatedWorkflow_commutes
#print axioms coordinatedWorkflow_total_potential
#print axioms enforcedWorkflow_preserves_inv_and_potential

end Examples.Business.ComposedWorkflowAndMonitor
