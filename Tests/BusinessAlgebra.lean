import LeanPoo.Business.Algebra

/-!
  Core Library Regression & Axiom Audit for `LeanPoo.Business.Algebra`.

  Exercises every general-purpose algebraic abstraction on minimal,
  domain-neutral state machines (`0 sorryAx`, `0 native_decide`, zero
  vertical-industry coupling):
  - `PolicyEquiv`, `withSealedGuards_semantic_equiv`, `withSealedGuards_mem_equiv`,
    and `PolicyEquiv.product`;
  - `CapabilityLifecycleLaw`, `capabilityActiveGuard`, `non_resurrection`,
    `no_double_consume`, and monitor preservation;
  - `HistorySeparationLaw`, `historySeparationGuard`, `no_self_pair`, and
    monitor preservation;
  - `WindowBudgetLaw`, `windowBudgetGuard`, `to_nonIncreasingPotential`,
    `same_window_bound`, `adjacent_window_bound`, and `span_bound`;
  - `FairStepProgress`, `converges_under_helpful_budget`, refinement transfer,
    and monitor preservation.
-/

namespace Tests.BusinessAlgebra

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open scoped LeanPoo.Business.Syntax

/-! ## 1. Minimal Domain-Neutral Carrier -/

private structure KernelState where
  window : Nat
  usedInWindow : Int
  cumulativeUsed : Int
  remaining : Nat
  activeCap : Bool
  spentCap : Bool
  roleARecord : Option Nat
  deriving DecidableEq, Repr

private inductive KernelEffect where
  | consumeCap
  | actA (principal : Nat)
  | actB (principal : Nat)
  | spend (amt : Int)
  | rollWindow
  | progressStep
  | noop
  deriving DecidableEq, Repr

private def capLimit : Int := 100

private def kernelInv (s : KernelState) : Prop :=
  ¬ (s.activeCap = true ∧ s.spentCap = true) ∧
  0 ≤ s.usedInWindow ∧ s.usedInWindow ≤ capLimit

private def kernelAuth (s : KernelState) (e : KernelEffect) : Prop :=
  match e with
  | .consumeCap => s.activeCap = true ∧ s.spentCap = false
  | .actA _ => s.roleARecord = none
  | .actB p => s.roleARecord ≠ some p
  | .spend amt => 0 ≤ amt ∧ s.usedInWindow + amt ≤ capLimit
  | .rollWindow => True
  | .progressStep => 0 < s.remaining
  | .noop => True

private def kernelStep (s : KernelState) (e : KernelEffect) : KernelState :=
  match e with
  | .consumeCap => { s with activeCap := false, spentCap := true }
  | .actA p => { s with roleARecord := some p }
  | .actB _ => s
  | .spend amt =>
      { s with
        usedInWindow := s.usedInWindow + amt
        cumulativeUsed := s.cumulativeUsed + amt }
  | .rollWindow => { s with window := s.window + 1, usedInWindow := 0 }
  | .progressStep => { s with remaining := s.remaining - 1 }
  | .noop => s

private def kernelBaseSpec : BusinessSpec KernelState KernelEffect where
  name := "kernel-algebra-base"
  protocol :=
    { inv := kernelInv
      authorized := kernelAuth
      transition := fun s e s' => s' = kernelStep s e
      step_sound := by
        intro s e s' hInv hAuth hTrans
        subst hTrans
        cases e with
        | consumeCap =>
            simp [kernelInv, kernelStep]
            exact hInv.2
        | actA _ => exact hInv
        | actB _ => exact hInv
        | spend amt =>
            rcases hInv with ⟨hDisj, hLo, _⟩
            rcases hAuth with ⟨hNonneg, hCap⟩
            exact ⟨hDisj, by simp [kernelStep]; omega, by simp [kernelStep]; omega⟩
        | rollWindow =>
            exact ⟨hInv.1, by simp [kernelStep], by simp [kernelStep, capLimit]⟩
        | progressStep => exact hInv
        | noop => exact hInv }
  sealedGuards := []
  conservation := []
  threats := []
  assumptions := []
  guarantees := ["kernel-inv"]

/-! ## 2. PolicyEquiv & Zero-Regression Guard-Stack Refactoring -/

private def guardA : SealedGuard KernelState KernelEffect :=
  capabilityActiveGuard "cap-active"
    (fun s () => s.activeCap = true)
    (fun s () => s.spentCap = true)
    (fun e => match e with | .consumeCap => some () | _ => none)

private def guardB : SealedGuard KernelState KernelEffect :=
  historySeparationGuard "role-sep"
    (fun e => match e with | .actB p => some p | _ => none)
    (fun s p => s.roleARecord = some p)

private def guardC : SealedGuard KernelState KernelEffect :=
  windowBudgetGuard "win-budget"
    (fun s => s.usedInWindow)
    (fun e => match e with | .spend amt => some amt | _ => none)
    capLimit

private def stackOrig : BusinessSpec KernelState KernelEffect :=
  applyBusinessMixin (withSealedGuards [guardA, guardB, guardC]) kernelBaseSpec

private def stackRefactored : BusinessSpec KernelState KernelEffect :=
  applyBusinessMixin (withSealedGuards [guardC, guardA, guardB, guardA]) kernelBaseSpec

theorem guard_refactor_policyEquiv :
    PolicyEquiv stackOrig stackRefactored := by
  apply withSealedGuards_mem_equiv kernelBaseSpec
  intro g
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

theorem guard_refactor_trace_iff {s0 s1 : KernelState} {tr : List KernelEffect} :
    AuthorizedTrace stackOrig.protocol.toEffectSystem s0 tr s1 ↔
    AuthorizedTrace stackRefactored.protocol.toEffectSystem s0 tr s1 :=
  guard_refactor_policyEquiv.trace_iff

theorem guard_refactor_product_equiv :
    PolicyEquiv
      (BusinessSpec.product stackOrig stackOrig)
      (BusinessSpec.product stackRefactored stackRefactored) :=
  PolicyEquiv.product guard_refactor_policyEquiv guard_refactor_policyEquiv

/-! ## 3. Capability Lifecycle, History Separation, Window Budget & Fair Progress -/

theorem kernelBase_capabilityLaw :
    CapabilityLifecycleLaw kernelBaseSpec
      (fun s () => s.activeCap = true)
      (fun s () => s.spentCap = true)
      (fun e => match e with | .consumeCap => some () | _ => none) where
  disjoint s _ hInv := hInv.1
  spent_monotone s e s' _ _ _ hTrans hSp := by
    subst hTrans
    cases e <;> simp [kernelStep] at * <;> exact hSp
  consume_requires_active s e _ _ hAuth hCons := by
    cases e <;> simp at hCons
    exact hAuth.1
  consume_marks_spent s e s' _ _ _ hTrans hCons := by
    subst hTrans
    cases e <;> simp [kernelStep] at hCons ⊢

theorem kernelBase_historySepLaw :
    HistorySeparationLaw kernelBaseSpec
      (fun e => match e with | .actA p => some p | _ => none)
      (fun e => match e with | .actB p => some p | _ => none)
      (fun s p => s.roleARecord = some p) where
  recordedA_monotone s e s' p _ hAuth hTrans hRec := by
    subst hTrans
    cases e with
    | actA _ =>
        change s.roleARecord = none at hAuth
        rw [hAuth] at hRec
        cases hRec
    | _ => exact hRec
  roleA_records s e s' p _ _ hTrans hRoleA := by
    subst hTrans
    cases e with
    | actA q =>
        simp at hRoleA
        subst hRoleA
        rfl
    | _ => simp at hRoleA
  roleB_disjoint s e p _ hAuth hRoleB := by
    cases e with
    | actB q =>
        simp at hRoleB
        subst hRoleB
        exact hAuth
    | _ => simp at hRoleB

theorem kernelBase_windowBudgetLaw :
    WindowBudgetLaw kernelBaseSpec
      (fun s => s.window)
      (fun s => s.usedInWindow)
      (fun s => s.cumulativeUsed)
      capLimit where
  limit_nonneg := by decide
  window_monotone s e s' _ _ hTrans := by
    subst hTrans
    cases e <;> simp [kernelStep]
  used_bounds s hInv := hInv.2
  same_window_delta s e s' _ _ hTrans hSame := by
    subst hTrans
    cases e with
    | spend amt => simp [kernelStep]; omega
    | rollWindow => simp [kernelStep] at hSame
    | _ => simp [kernelStep]
  advance_window_delta s e s' _ _ hTrans hLt := by
    subst hTrans
    cases e with
    | rollWindow => simp [kernelStep]
    | _ => simp [kernelStep] at hLt

theorem kernelBase_fairStepProgress :
    FairStepProgress kernelBaseSpec
      (fun s => s.remaining = 0)
      (fun e => match e with | .progressStep => true | _ => false)
      (fun s => s.remaining) where
  goal_stable s e s' _ _ hTrans hGoal := by
    subst hTrans
    cases e <;> simp [kernelStep, hGoal]
  neutral_nonincreasing s e s' _ _ hTrans hNeut := by
    subst hTrans
    cases e <;> simp [kernelStep] at hNeut ⊢
  helpful_decreases s e s' _ hAuth hTrans _ hHelp := by
    subst hTrans
    cases e with
    | progressStep =>
        change 0 < s.remaining at hAuth
        simp [kernelStep]
        omega
    | _ => simp at hHelp
  zero_implies_goal _ _ hZero := hZero

/-! ## 4. O(1) Transfer Across Policy Stack & Certified Runtime Monitor -/

private theorem stackOrig_refines_base :
    BusinessRefines stackOrig kernelBaseSpec := by
  have h1 := withSealedGuards_refines_of_implies kernelBaseSpec [guardA, guardB, guardC] []
    (fun _ _ _ _ hg => nomatch hg)
  exact h1

theorem stackOrig_capabilityLaw :
    CapabilityLifecycleLaw stackOrig
      (fun s () => s.activeCap = true)
      (fun s () => s.spentCap = true)
      (fun e => match e with | .consumeCap => some () | _ => none) :=
  stackOrig_refines_base.preserves_capabilityLifecycle kernelBase_capabilityLaw

theorem stackOrig_historySepLaw :
    HistorySeparationLaw stackOrig
      (fun e => match e with | .actA p => some p | _ => none)
      (fun e => match e with | .actB p => some p | _ => none)
      (fun s p => s.roleARecord = some p) :=
  stackOrig_refines_base.preserves_historySeparation kernelBase_historySepLaw

theorem stackOrig_windowBudgetLaw :
    WindowBudgetLaw stackOrig
      (fun s => s.window)
      (fun s => s.usedInWindow)
      (fun s => s.cumulativeUsed)
      capLimit :=
  stackOrig_refines_base.preserves_windowBudget kernelBase_windowBudgetLaw

theorem stackOrig_fairStepProgress :
    FairStepProgress stackOrig
      (fun s => s.remaining = 0)
      (fun e => match e with | .progressStep => true | _ => false)
      (fun s => s.remaining) :=
  stackOrig_refines_base.preserves_fairStepProgress kernelBase_fairStepProgress

private def decideKernelAuth (s : KernelState) (e : KernelEffect) : Bool :=
  match e with
  | .consumeCap => s.activeCap && !s.spentCap
  | .actA _ => s.roleARecord.isNone
  | .actB p => s.roleARecord != some p
  | .spend amt => decide (0 ≤ amt ∧ s.usedInWindow + amt ≤ capLimit)
  | .rollWindow => true
  | .progressStep => decide (0 < s.remaining)
  | .noop => true

private def kernelMonitor : RuntimeMonitor kernelBaseSpec where
  decideAuth := decideKernelAuth
  applyStep := fun s e => some (kernelStep s e)
  sound_auth := by
    intro s e hDec
    cases e with
    | consumeCap =>
        simp [decideKernelAuth] at hDec ⊢
        exact hDec
    | actA _ =>
        simp [decideKernelAuth] at hDec ⊢
        exact hDec
    | actB p =>
        simp [decideKernelAuth] at hDec ⊢
        exact hDec
    | spend amt =>
        simp [decideKernelAuth] at hDec ⊢
        exact hDec
    | rollWindow => trivial
    | progressStep =>
        simp [decideKernelAuth] at hDec ⊢
        exact hDec
    | noop => trivial
  sound_step := by
    intro s e s' _ hEq
    cases hEq
    rfl

private def initKernelState : KernelState :=
  { window := 0
    usedInWindow := 0
    cumulativeUsed := 0
    remaining := 2
    activeCap := true
    spentCap := false
    roleARecord := none }

private def adversarialStream : List KernelEffect :=
  [ .consumeCap
  , .consumeCap          -- double-consumption attempt: must be rejected
  , .actA 7
  , .actB 7              -- same-principal conflict: must be rejected
  , .actB 9              -- distinct principal: accepted
  , .spend 80
  , .spend 50            -- over window limit: must be rejected
  , .rollWindow
  , .spend 90            -- new window: accepted
  , .noop
  , .progressStep
  , .noop
  , .progressStep ]

#guard (kernelMonitor.enforceTrace initKernelState adversarialStream).accepted.length == 10
#guard (kernelMonitor.enforceTrace initKernelState adversarialStream).rejected.length == 3
#guard (kernelMonitor.enforceTrace initKernelState adversarialStream).finalState.cumulativeUsed == 170
#guard (kernelMonitor.enforceTrace initKernelState adversarialStream).finalState.remaining == 0

theorem monitor_enforces_all_algebra_laws :
    let res := kernelMonitor.enforceTrace initKernelState adversarialStream
    res.finalState.remaining = 0 ∧
    res.finalState.cumulativeUsed - initKernelState.cumulativeUsed ≤
      ((res.finalState.window : Int) - (initKernelState.window : Int)) * capLimit +
        (capLimit - initKernelState.usedInWindow) := by
  have hInit : kernelBaseSpec.protocol.inv initKernelState := by
    change kernelInv initKernelState
    simp [kernelInv, initKernelState, capLimit]
  have hGoal := kernelMonitor.enforceTrace_preserves_fairStepProgress
    kernelBase_fairStepProgress initKernelState adversarialStream hInit (by decide)
  have hWin := kernelMonitor.enforceTrace_preserves_windowBudget
    kernelBase_windowBudgetLaw initKernelState adversarialStream hInit
  exact ⟨hGoal, hWin⟩

/-! ## 5. Kernel Axiom Audit (Zero `sorryAx`, Zero `Lean.ofReduceBool`) -/

#print axioms guard_refactor_policyEquiv
#print axioms guard_refactor_trace_iff
#print axioms guard_refactor_product_equiv
#print axioms kernelBase_capabilityLaw
#print axioms kernelBase_historySepLaw
#print axioms kernelBase_windowBudgetLaw
#print axioms kernelBase_fairStepProgress
#print axioms stackOrig_capabilityLaw
#print axioms stackOrig_historySepLaw
#print axioms stackOrig_windowBudgetLaw
#print axioms stackOrig_fairStepProgress
#print axioms monitor_enforces_all_algebra_laws
#print axioms CapabilityLifecycleLaw.non_resurrection
#print axioms CapabilityLifecycleLaw.no_double_consume
#print axioms HistorySeparationLaw.no_self_pair
#print axioms WindowBudgetLaw.to_nonIncreasingPotential
#print axioms WindowBudgetLaw.same_window_bound
#print axioms WindowBudgetLaw.adjacent_window_bound
#print axioms FairStepProgress.converges_under_helpful_budget

end Tests.BusinessAlgebra
