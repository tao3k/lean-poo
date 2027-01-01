import LeanPoo.Business.Relational

/-!
  Self-Contained Simulation Refinement, Relational Non-Interference,
  Monotone Progression, Well-Founded Progress & Partial-Observation Validation
  Audit (`Tests/BusinessRelational.lean`).

  Strictly decoupled from `Examples/`: exercises `SimulationRefines`,
  `StepNonInterference` / `step_to_trace_nonInterference`,
  `AuthIndistinguishable`, `MonotoneProjection`, `WellFoundedProgress`,
  `WellFoundedProgress.terminates`, and `RuntimeMonitor.validateObservedTrace`
  with a complete kernel `#print axioms` audit (`0 sorryAx`, `0 native_decide`).
-/

namespace LeanPoo.Tests.BusinessRelational

open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open scoped LeanPoo.Business.Syntax

/-! ## 1. Abstract & Concrete Specifications With Stuttering, Secrets & Progress -/

structure AbsState where
  pubVal : Nat
  done : Bool
  deriving DecidableEq, Repr

inductive AbsEffect where
  | advance (delta : Nat)
  | finish
  deriving DecidableEq, Repr

def absStep (s : AbsState) : AbsEffect → AbsState
  | .advance d => { s with pubVal := s.pubVal + d }
  | .finish => { s with done := true }

def absSpec : BusinessSpec AbsState AbsEffect where
  name := "abs-counter"
  protocol :=
    { inv := fun s => s.pubVal ≤ 100
      authorized := fun s e =>
        match e with
        | .advance d => s.done = false ∧ s.pubVal + d ≤ 100
        | .finish => s.done = false
      transition := fun s e s' => s' = absStep s e
      step_sound := fun s e s' hInv hAuth hTrans => by
        subst hTrans
        cases e with
        | advance d => exact hAuth.2
        | finish => exact hInv }

structure ConcState where
  pubVal : Nat
  secretVal : Nat
  epoch : Nat
  done : Bool
  deriving DecidableEq, Repr

inductive ConcEffect where
  | pubAdvance (delta : Nat)
  | pubFinish
  | secretUpdate (delta : Nat)
  | auditBump
  deriving DecidableEq, Repr

def concStep (s : ConcState) : ConcEffect → ConcState
  | .pubAdvance d => { s with pubVal := s.pubVal + d, epoch := s.epoch + 1 }
  | .pubFinish => { s with done := true, epoch := s.epoch + 1 }
  | .secretUpdate d => { s with secretVal := s.secretVal + d, epoch := s.epoch + 1 }
  | .auditBump => { s with epoch := s.epoch + 1 }

def concSpec : BusinessSpec ConcState ConcEffect where
  name := "conc-counter"
  protocol :=
    { inv := fun s => s.pubVal ≤ 100
      authorized := fun s e =>
        match e with
        | .pubAdvance d => s.done = false ∧ s.pubVal + d ≤ 100
        | .pubFinish => s.done = false
        | .secretUpdate _ => True
        | .auditBump => True
      transition := fun s e s' => s' = concStep s e
      step_sound := fun s e s' hInv hAuth hTrans => by
        subst hTrans
        cases e with
        | pubAdvance d => exact hAuth.2
        | pubFinish => exact hInv
        | secretUpdate _ => exact hInv
        | auditBump => exact hInv }

def absStateOf (s : ConcState) : AbsState :=
  { pubVal := s.pubVal, done := s.done }

def absEffectOf : ConcEffect → Option AbsEffect
  | .pubAdvance d => some (.advance d)
  | .pubFinish => some .finish
  | .secretUpdate _ => none
  | .auditBump => none

def isPublicConc : ConcEffect → Bool
  | .pubAdvance _ => true
  | .pubFinish => true
  | .secretUpdate _ => false
  | .auditBump => false

/-! ## 2. Heterogeneous Stuttering Simulation Proofs -/

theorem conc_simulates_abs :
    SimulationRefines concSpec absSpec absStateOf absEffectOf where
  inv_maps _ h := h
  step_simulates s e s' _ hAuth hTrans := by
    subst hTrans
    cases e with
    | pubAdvance d => exact ⟨hAuth, rfl⟩
    | pubFinish => exact ⟨hAuth, rfl⟩
    | secretUpdate _ => rfl
    | auditBump => rfl

theorem abs_potential_bound :
    TracePotentialBound absSpec (fun s => Int.ofNat s.pubVal) 100 := by
  intro s0 tr s1 hInv hTr
  have hInv1 : s1.pubVal ≤ 100 := absSpec.trace_sound hInv hTr
  change (s1.pubVal : Int) ≤ (s0.pubVal : Int) + 100
  omega

theorem conc_potential_bound_transferred :
    TracePotentialBound concSpec (fun s => Int.ofNat (absStateOf s).pubVal) 100 :=
  conc_simulates_abs.transfers_tracePotentialBound
    (fun s => Int.ofNat s.pubVal) 100 abs_potential_bound

/-! ## 3. 2-Trace Relational Non-Interference & Auth Indistinguishability -/

theorem conc_step_ni :
    StepNonInterference concSpec absStateOf isPublicConc where
  private_preserves_obs s e s' _ hPriv _ hTrans := by
    subst hTrans
    cases e with
    | pubAdvance _ => cases hPriv
    | pubFinish => cases hPriv
    | secretUpdate _ => rfl
    | auditBump => rfl
  public_step_respects_obs s1 s2 e s1' s2' _ _ hObs hPub _ hT1 _ hT2 := by
    subst hT1; subst hT2
    have hVal : s1.pubVal = s2.pubVal := congrArg AbsState.pubVal hObs
    have hDone : s1.done = s2.done := congrArg AbsState.done hObs
    cases e with
    | pubAdvance d =>
        change AbsState.mk (s1.pubVal + d) s1.done = AbsState.mk (s2.pubVal + d) s2.done
        rw [hVal, hDone]
    | pubFinish =>
        change AbsState.mk s1.pubVal true = AbsState.mk s2.pubVal true
        rw [hVal]
    | secretUpdate _ => cases hPub
    | auditBump => cases hPub

theorem conc_relational_ni :
    RelationalNonInterference concSpec absStateOf isPublicConc :=
  step_to_trace_nonInterference conc_step_ni

theorem conc_auth_indistinguishable :
    AuthIndistinguishable concSpec absStateOf isPublicConc := by
  intro s1 s2 e _ _ hObs hPub
  have hVal : s1.pubVal = s2.pubVal := congrArg AbsState.pubVal hObs
  have hDone : s1.done = s2.done := congrArg AbsState.done hObs
  cases e with
  | pubAdvance d =>
      change (s1.done = false ∧ s1.pubVal + d ≤ 100) ↔ (s2.done = false ∧ s2.pubVal + d ≤ 100)
      rw [hVal, hDone]
  | pubFinish =>
      change (s1.done = false) ↔ (s2.done = false)
      rw [hDone]
  | secretUpdate _ => cases hPub
  | auditBump => cases hPub

/-! ## 4. Monotone Progression & Constructive Well-Founded Progress -/

theorem conc_epoch_monotone :
    MonotoneProjection concSpec (fun s => Int.ofNat s.epoch) := by
  intro s e s' _ _ hTrans
  subst hTrans
  cases e <;> exact Int.ofNat_le.mpr (by dsimp only [concStep]; omega)

def concGoal (s : ConcState) : Prop := s.done = true

instance : DecidablePred concGoal := fun s => inferInstanceAs (Decidable (s.done = true))

def concRank (s : ConcState) : Nat := if s.done then 0 else 1

theorem conc_wellFoundedProgress :
    WellFoundedProgress concSpec concGoal concRank where
  progress s _ hNotGoal := by
    have hFalse : s.done = false := by
      cases hD : s.done with
      | false => rfl
      | true => exact False.elim (hNotGoal hD)
    refine ⟨.pubFinish, concStep s .pubFinish, hFalse, rfl, ?_⟩
    simp [concRank, concStep, hFalse]

theorem conc_always_terminates (s0 : ConcState) (hInit : concSpec.protocol.inv s0) :
    ∃ tr sGoal,
      tr.length ≤ concRank s0 ∧
      AuthorizedTrace concSpec.protocol.toEffectSystem s0 tr sGoal ∧
      concGoal sGoal :=
  conc_wellFoundedProgress.terminates s0 hInit

/-! ## 5. Certified Monitor & Partial-Observation Log Validation -/

def concMonitor : RuntimeMonitor concSpec where
  decideAuth := fun s e =>
    match e with
    | .pubAdvance d => decide (s.done = false ∧ s.pubVal + d ≤ 100)
    | .pubFinish => decide (s.done = false)
    | .secretUpdate _ => true
    | .auditBump => true
  applyStep := fun s e => some (concStep s e)
  sound_auth := fun s e h => by
    cases e with
    | pubAdvance d => exact of_decide_eq_true (p := s.done = false ∧ s.pubVal + d ≤ 100) h
    | pubFinish => exact of_decide_eq_true (p := s.done = false) h
    | secretUpdate _ => trivial
    | auditBump => trivial
  sound_step := fun _ _ _ _ h => (Option.some.inj h).symm

def initConc : ConcState := { pubVal := 0, secretVal := 42, epoch := 0, done := false }

def partialLog : List (ConcEffect × AbsState) :=
  [ (.pubAdvance 10, { pubVal := 10, done := false })
  , (.secretUpdate 999, { pubVal := 10, done := false })
  , (.auditBump, { pubVal := 10, done := false })
  , (.pubFinish, { pubVal := 10, done := true }) ]

#guard concMonitor.validateObservedTrace absStateOf initConc partialLog == true
#guard concMonitor.validateObservedTrace absStateOf initConc
  [(.pubAdvance 10, { pubVal := 99, done := false })] == false
#guard concMonitor.validateObservedTrace absStateOf initConc
  [(.pubAdvance 150, { pubVal := 150, done := false })] == false

theorem partialLog_certifies_inv :
    ∃ sFinal,
      AuthorizedTrace concSpec.protocol.toEffectSystem initConc
        (partialLog.map Prod.fst) sFinal ∧
      concSpec.protocol.inv sFinal ∧
      (∀ last, partialLog.getLast? = some last → absStateOf sFinal = last.2) :=
  concMonitor.validateObservedTrace_preserves_inv absStateOf initConc partialLog
    (by change 0 ≤ 100; omega) rfl

-- Complete kernel axiom audit (`0 sorryAx`, `0 native_decide`).
#print axioms SimulationRefines.refl
#print axioms SimulationRefines.trans
#print axioms SimulationRefines.ofBusinessRefines
#print axioms SimulationRefines.trace_simulation
#print axioms SimulationRefines.transfers_inv
#print axioms SimulationRefines.transfers_tracePotentialBound
#print axioms SimulationRefines.transfers_twoTrace_property
#print axioms step_to_trace_nonInterference
#print axioms BusinessRefines.preserves_relationalNonInterference
#print axioms RuntimeMonitor.enforceTrace_preserves_relationalNonInterference
#print axioms monotoneProjection_trace
#print axioms BusinessRefines.preserves_monotoneProjection
#print axioms RuntimeMonitor.enforceTrace_preserves_monotoneProjection
#print axioms WellFoundedProgress.terminates
#print axioms RuntimeMonitor.validateObservedTrace_sound
#print axioms RuntimeMonitor.validateObservedTrace_preserves_inv
#print axioms conc_simulates_abs
#print axioms conc_potential_bound_transferred
#print axioms conc_relational_ni
#print axioms conc_auth_indistinguishable
#print axioms conc_epoch_monotone
#print axioms conc_always_terminates
#print axioms partialLog_certifies_inv

end LeanPoo.Tests.BusinessRelational
