/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Constructive Counterexample Oracles & Zero-Trust External Replay
  (`LeanPoo.Challenge.Oracle`).

  Connects automated search engines into `LeanPoo.Challenge.Synthesis` without
  enlarging the Lean 4 trusted computing base (`0 sorryAx`, `0 native_decide`):

  1. **Hybrid Backward-Search Oracle (`fromBackwardSearch`,
     `fromBackwardSearch_sound`, `fromBackwardSearch_depth_zero_complete`)**:
     delegates exact multi-step path synthesis from a `BusinessSpec`'s
     `ThreatGoal` predicates to `LeanPoo.Verification.backwardSearch`, proving
     that every synthesized trace passes `verifyAttackTrace` constructively.
  2. **Zero-Trust External Model-Checker Replay (`fromItfTrace`, `verifyItf`,
     `verifyItf_disproves_safety`)**: decodes any `LeanPoo.Quint.Itf.ItfTrace`
     emitted by Zero-CLI `sim`, TLC, or Apalache (dispatched via
     `LeanPoo.Quint.Scheduler.DispatchM`) and re-verifies every transition step
     directly inside Lean's kernel.
-/

import LeanPoo.Challenge.Synthesis
import LeanPoo.Quint.Itf

namespace LeanPoo.Challenge.Oracle

open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint.Itf
open LeanPoo.Challenge

/-! ## 1. Hybrid Constructive Backward-Search Oracle -/

private theorem traceStepsValid_forward_check {S A : Type} [DecidableEq S] [DecidableEq A]
    (stepFn : S → List (A × S)) :
    ∀ (steps : List (A × S)) (cur : S),
      traceStepsValid (fun s a s' => (a, s') ∈ stepFn s) cur steps →
      checkTraceSteps (fun s a s' => (stepFn s).any fun p => p.1 == a && p.2 == s') cur steps = true
  | [], _, _ => rfl
  | (a, next) :: rest, cur, ⟨hStep, hRest⟩ => by
      simp only [checkTraceSteps, Bool.and_eq_true]
      refine ⟨?_, traceStepsValid_forward_check stepFn rest next hRest⟩
      exact List.any_eq_true.mpr ⟨(a, next), hStep, by simp⟩

/-- Detailed constructive backward-search oracle distinguishing clean
exhaustion, concrete refutation, budget exhaustion, and empty threat sets. -/
def fromBackwardSearchDetailed {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A)
    (isInit : S → Bool) (states : List S) (stepFn : S → List (A × S))
    (maxDepth : Nat) (maxExpanded : Nat := 256) : BackwardRefuteResult S A :=
  let bsys := BackwardSystem.ofForwardStep isInit states stepFn
  let badStates := states.filter spec.anyThreatActive
  backwardSearch bsys badStates maxDepth maxExpanded

/-- Constructive backward-search oracle pairing `spec`'s `ThreatGoal` predicates
with `LeanPoo.Verification.backwardSearch` over finite `states` and `stepFn`. -/
def fromBackwardSearch {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A)
    (isInit : S → Bool) (states : List S) (stepFn : S → List (A × S))
    (maxDepth : Nat) (maxExpanded : Nat := 256) : Option (AttackTrace S A) :=
  match fromBackwardSearchDetailed spec isInit states stepFn maxDepth maxExpanded with
  | .refuted tr => some tr
  | .exhausted _ => none
  | .budgetExceeded _ => none

/-- **Hybrid Oracle Soundness**: every trace synthesized by `fromBackwardSearch`
constructively passes `verifyAttackTrace` on `CheckedSystem.ofForwardStep` (and
thereby disproves mutant safety inside the Lean 4 kernel). -/
theorem fromBackwardSearch_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (spec : BusinessSpec S A) (name : String)
    (isInit : S → Bool) (states : List S) (stepFn : S → List (A × S))
    (maxDepth maxExpanded : Nat) (tr : AttackTrace S A)
    (hSome : fromBackwardSearch spec isInit states stepFn maxDepth maxExpanded = some tr) :
    verifyAttackTrace spec (CheckedSystem.ofForwardStep name isInit stepFn) tr = true := by
  unfold fromBackwardSearch fromBackwardSearchDetailed at hSome
  cases hRes : backwardSearch (BackwardSystem.ofForwardStep isInit states stepFn)
      (states.filter spec.anyThreatActive) maxDepth maxExpanded with
  | exhausted _ => rw [hRes] at hSome; cases hSome
  | budgetExceeded _ => rw [hRes] at hSome; cases hSome
  | refuted tr0 =>
      rw [hRes] at hSome
      injection hSome with hEq
      subst hEq
      have ⟨hInit, hValid, hBadMem⟩ :=
        backwardSearch_sound (BackwardSystem.ofForwardStep isInit states stepFn)
          (states.filter spec.anyThreatActive) maxDepth maxExpanded _ tr0 hRes
      have hThreat : spec.anyThreatActive tr0.finalState = true :=
        (List.mem_filter.mp hBadMem).2
      unfold verifyAttackTrace verifyTrace
      simp only [CheckedSystem.ofForwardStep, Bool.and_eq_true]
      exact ⟨⟨hInit, traceStepsValid_forward_check stepFn tr0.steps tr0.initial hValid⟩, hThreat⟩

/-- **Depth-0 Constructive Completeness**: whenever the leading threat state in
`states.filter spec.anyThreatActive` is already initial, `fromBackwardSearch` is
guaranteed to synthesize a valid 0-step counterexample passing `verifyAttackTrace`. -/
theorem fromBackwardSearch_depth_zero_complete {S A : Type} [DecidableEq S] [DecidableEq A]
    (spec : BusinessSpec S A) (name : String)
    (isInit : S → Bool) (states : List S) (stepFn : S → List (A × S))
    (maxDepth maxExpanded : Nat) (s : S) (rest : List S)
    (hFilt : states.filter spec.anyThreatActive = s :: rest)
    (hInit : isInit s = true) :
    ∃ tr,
      fromBackwardSearch spec isInit states stepFn maxDepth maxExpanded = some tr ∧
      verifyAttackTrace spec (CheckedSystem.ofForwardStep name isInit stepFn) tr = true := by
  have hRes := backwardSearch_depth_zero_finds_init_bad
    (BackwardSystem.ofForwardStep isInit states stepFn) s rest maxDepth maxExpanded hInit
  have hSome : fromBackwardSearch spec isInit states stepFn maxDepth maxExpanded =
      some { initial := s, steps := [] } := by
    unfold fromBackwardSearch fromBackwardSearchDetailed
    dsimp only
    rw [hFilt, hRes]
  exact ⟨{ initial := s, steps := [] }, hSome,
    fromBackwardSearch_sound spec name isInit states stepFn maxDepth maxExpanded _ hSome⟩

/-! ## 2. Zero-Trust External Quint / TLC / Apalache ITF Replay Oracle -/

private def decodeItfTail {S A : Type}
    (decodeState : ItfState → Option S)
    (decodeAction : Option String → Option A) :
    List ItfState → Option (List (A × S))
  | [] => some []
  | st :: rest => do
      let act ← decodeAction st.actionTaken?
      let s ← decodeState st
      let tail ← decodeItfTail decodeState decodeAction rest
      pure ((act, s) :: tail)

/-- Decode an external ITF trace emitted by Quint (`sim`, `tlc`, or `apalache`,
e.g. orchestrated via `LeanPoo.Quint.Scheduler.DispatchM`) into a typed Lean
`AttackTrace S A`. -/
def fromItfTrace {S A : Type}
    (decodeState : ItfState → Option S)
    (decodeAction : Option String → Option A)
    (itf : ItfTrace) : Option (AttackTrace S A) :=
  match itf.states with
  | [] => none
  | s0 :: rest => do
      let initState ← decodeState s0
      let steps ← decodeItfTail decodeState decodeAction rest
      pure { initial := initState, steps := steps }

/-- Audit an untrusted external ITF counterexample directly inside the Lean 4
kernel against `spec` and `sys`. -/
def verifyItf {S A : Type}
    (spec : BusinessSpec S A) (sys : CheckedSystem S A)
    (decodeState : ItfState → Option S)
    (decodeAction : Option String → Option A)
    (itf : ItfTrace) : Bool :=
  match fromItfTrace decodeState decodeAction itf with
  | some tr => verifyAttackTrace spec sys tr
  | none => false

/-- **Zero-Trust External Model-Checker Replay Theorem**: regardless of which
external solver (`sim`, `tlc`, or `apalache`) or agent produced `itf`, if
`verifyItf` returns `true`, safety of `sys` against `spec` is provably FALSE
inside the Lean 4 kernel (zero external solvers in the TCB). -/
theorem verifyItf_disproves_safety {S A : Type}
    (spec : BusinessSpec S A) (sys : CheckedSystem S A)
    (decodeState : ItfState → Option S)
    (decodeAction : Option String → Option A)
    (itf : ItfTrace)
    (hOk : verifyItf spec sys decodeState decodeAction itf = true) :
    ¬ (∀ s, Reachable sys.isInit sys.stepRel s → spec.anyThreatActive s = false) := by
  unfold verifyItf at hOk
  cases hDec : fromItfTrace decodeState decodeAction itf with
  | none => rw [hDec] at hOk; cases hOk
  | some tr =>
      rw [hDec] at hOk
      exact verifyAttackTrace_disproves_safety spec sys tr hOk

end LeanPoo.Challenge.Oracle
