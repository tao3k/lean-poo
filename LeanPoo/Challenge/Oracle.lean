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

/-! ## 3. Business-Logic Design-Challenge Oracles (Split Bypass, Arbitrage & Workflow Liveness) -/

/-- Check whether action `a` has NO outgoing transition from `s` in `stepFn`. -/
def forwardActionBlocked {S A : Type} [DecidableEq A]
    (stepFn : S → List (A × S)) (s : S) (a : A) : Bool :=
  (stepFn s).all fun p => p.1 != a

/-- **Universal Action-Block Soundness**: if `forwardActionBlocked stepFn s a = true`,
then NO post-state `s'` is reachable in one step via `a` from `s`. -/
theorem forwardActionBlocked_sound {S A : Type} [DecidableEq A]
    (stepFn : S → List (A × S)) (s : S) (a : A)
    (hBlk : forwardActionBlocked stepFn s a = true) :
    ∀ s', ¬ ((a, s') ∈ stepFn s) := by
  intro s' hMem
  have hAll := List.all_eq_true.mp hBlk (a, s') hMem
  simp at hAll

/-- Deterministically execute an action sequence `acts` from `cur` using the
first matching transition in `stepFn`. -/
def execActionSeq {S A : Type} [DecidableEq A]
    (stepFn : S → List (A × S)) : S → List A → Option (List (A × S))
  | _, [] => some []
  | cur, a :: rest =>
      match (stepFn cur).find? fun p => p.1 == a with
      | none => none
      | some (_, next) =>
          match execActionSeq stepFn next rest with
          | none => none
          | some tail => some ((a, next) :: tail)

/-- Concrete split-order / structuring bypass witness: from a reachable state
`prefixTrace.finalState`, `blockedAction` is rejected in one step, yet the
non-empty multi-step sequence `splitSteps` succeeds and satisfies `law.isBypass`. -/
structure SplitBypassWitness (S A : Type) where
  prefixTrace : AttackTrace S A
  blockedAction : A
  splitSteps : List (A × S)
  deriving DecidableEq, Repr

def SplitBypassWitness.baseState {S A : Type} (w : SplitBypassWitness S A) : S :=
  w.prefixTrace.finalState

def SplitBypassWitness.splitFinalState {S A : Type} (w : SplitBypassWitness S A) : S :=
  traceFinalState w.prefixTrace.finalState w.splitSteps

/-- Decidable kernel verifier for a `SplitBypassWitness`. -/
def verifySplitBypass {S A : Type}
    (law : SplitBypassLaw S A)
    (sys : CheckedSystem S A)
    (isBlocked : S → A → Bool)
    (w : SplitBypassWitness S A) : Bool :=
  verifyTrace sys w.prefixTrace &&
    isBlocked w.baseState w.blockedAction &&
    !w.splitSteps.isEmpty &&
    checkTraceSteps sys.stepCheck w.baseState w.splitSteps &&
    law.isBypass w.baseState w.splitFinalState w.blockedAction

/-- **Split-Order Bypass Disproof Theorem**: any witness accepted by
`verifySplitBypass` constructively disproves split-invariance safety inside the
Lean 4 kernel. -/
theorem verifySplitBypass_disproves_splitSafety {S A : Type}
    (law : SplitBypassLaw S A)
    (sys : CheckedSystem S A)
    (isBlocked : S → A → Bool)
    (hBlockedSound : ∀ s a, isBlocked s a = true → ∀ s', ¬ sys.stepRel s a s')
    (w : SplitBypassWitness S A)
    (hOk : verifySplitBypass law sys isBlocked w = true) :
    ¬ (∀ s steps,
        Reachable sys.isInit sys.stepRel s →
        (∀ sNext, ¬ sys.stepRel s w.blockedAction sNext) →
        steps ≠ [] →
        traceStepsValid sys.stepRel s steps →
        law.isBypass s (traceFinalState s steps) w.blockedAction = false) := by
  unfold verifySplitBypass at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
  rcases hOk with ⟨⟨⟨⟨hPref, hBlk⟩, hNonEmpty⟩, hSteps⟩, hBypass⟩
  intro hSafe
  have hReach := verifyTrace_reachable sys w.prefixTrace hPref
  have hNoStep := hBlockedSound w.baseState w.blockedAction hBlk
  have hNeNil : w.splitSteps ≠ [] := by
    intro hNil
    simp [hNil] at hNonEmpty
  have hValid := checkTraceSteps_sound sys.stepRel sys.stepCheck sys.stepCheck_sound
    w.splitSteps w.baseState hSteps
  have hFalse := hSafe w.baseState w.splitSteps hReach hNoStep hNeNil hValid
  dsimp only [SplitBypassWitness.splitFinalState, SplitBypassWitness.baseState] at hBypass hFalse
  rw [hFalse] at hBypass
  cases hBypass

private def searchSplitBypassTrySplits {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SplitBypassLaw S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (tr : AttackTrace S A) : List (A × List A) → Option (SplitBypassWitness S A)
  | [] => none
  | (big, splitActs) :: rest =>
      match execActionSeq stepFn tr.finalState splitActs with
      | some steps =>
          let w : SplitBypassWitness S A :=
            { prefixTrace := tr, blockedAction := big, splitSteps := steps }
          if verifySplitBypass law sys (forwardActionBlocked stepFn) w then some w
          else searchSplitBypassTrySplits law sys stepFn tr rest
      | none => searchSplitBypassTrySplits law sys stepFn tr rest

private def searchSplitBypassTrySeeds {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SplitBypassLaw S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (candidateSplits : List (A × List A)) :
    List (AttackTrace S A) → Option (SplitBypassWitness S A)
  | [] => none
  | tr :: rest =>
      match searchSplitBypassTrySplits law sys stepFn tr candidateSplits with
      | some w => some w
      | none => searchSplitBypassTrySeeds law sys stepFn candidateSplits rest

/-- Automated discovery oracle probing candidate `(blockedAction, splitActions)`
decompositions across reachable `seedTraces`. -/
def searchSplitBypass {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SplitBypassLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidateSplits : List (A × List A)) : Option (SplitBypassWitness S A) :=
  searchSplitBypassTrySeeds law (CheckedSystem.ofForwardStep name isInit stepFn)
    stepFn candidateSplits seedTraces

private theorem searchSplitBypassTrySplits_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SplitBypassLaw S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (tr : AttackTrace S A) :
    ∀ (splits : List (A × List A)) (w : SplitBypassWitness S A),
      searchSplitBypassTrySplits law sys stepFn tr splits = some w →
      verifySplitBypass law sys (forwardActionBlocked stepFn) w = true
  | [], _, h => by cases h
  | (big, splitActs) :: rest, w, h => by
      unfold searchSplitBypassTrySplits at h
      cases hExec : execActionSeq stepFn tr.finalState splitActs with
      | none =>
          rw [hExec] at h
          exact searchSplitBypassTrySplits_sound law sys stepFn tr rest w h
      | some steps =>
          rw [hExec] at h
          dsimp only at h
          split at h
          · rename_i hVer
            injection h with hEq
            subst hEq
            exact hVer
          · exact searchSplitBypassTrySplits_sound law sys stepFn tr rest w h

private theorem searchSplitBypassTrySeeds_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SplitBypassLaw S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (candidateSplits : List (A × List A)) :
    ∀ (seeds : List (AttackTrace S A)) (w : SplitBypassWitness S A),
      searchSplitBypassTrySeeds law sys stepFn candidateSplits seeds = some w →
      verifySplitBypass law sys (forwardActionBlocked stepFn) w = true
  | [], _, h => by cases h
  | tr :: rest, w, h => by
      unfold searchSplitBypassTrySeeds at h
      cases hTry : searchSplitBypassTrySplits law sys stepFn tr candidateSplits with
      | some w0 =>
          rw [hTry] at h
          injection h with hEq
          subst hEq
          exact searchSplitBypassTrySplits_sound law sys stepFn tr candidateSplits w0 hTry
      | none =>
          rw [hTry] at h
          exact searchSplitBypassTrySeeds_sound law sys stepFn candidateSplits rest w h

/-- **Automated Split-Bypass Oracle Soundness**: every witness synthesized by
`searchSplitBypass` constructively passes `verifySplitBypass` inside the Lean 4
kernel. -/
theorem searchSplitBypass_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SplitBypassLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidateSplits : List (A × List A))
    (w : SplitBypassWitness S A)
    (hSome : searchSplitBypass law name isInit stepFn seedTraces candidateSplits = some w) :
    verifySplitBypass law (CheckedSystem.ofForwardStep name isInit stepFn)
      (forwardActionBlocked stepFn) w = true :=
  searchSplitBypassTrySeeds_sound law (CheckedSystem.ofForwardStep name isInit stepFn)
    stepFn candidateSplits seedTraces w hSome

/-- Concrete 2-sequence order-dependence / replay arbitrage witness from a
common reachable base state `prefixTrace.finalState`. -/
structure SequenceArbitrageWitness (S A : Type) where
  prefixTrace : AttackTrace S A
  branchA : List (A × S)
  branchB : List (A × S)
  deriving DecidableEq, Repr

def SequenceArbitrageWitness.baseState {S A : Type} (w : SequenceArbitrageWitness S A) : S :=
  w.prefixTrace.finalState

def SequenceArbitrageWitness.finalA {S A : Type} (w : SequenceArbitrageWitness S A) : S :=
  traceFinalState w.prefixTrace.finalState w.branchA

def SequenceArbitrageWitness.finalB {S A : Type} (w : SequenceArbitrageWitness S A) : S :=
  traceFinalState w.prefixTrace.finalState w.branchB

/-- Decidable kernel verifier for a `SequenceArbitrageWitness`. -/
def verifySequenceArbitrage {S A : Type}
    (law : SequenceArbitrageLaw S A)
    (sys : CheckedSystem S A)
    (w : SequenceArbitrageWitness S A) : Bool :=
  verifyTrace sys w.prefixTrace &&
    checkTraceSteps sys.stepCheck w.baseState w.branchA &&
    checkTraceSteps sys.stepCheck w.baseState w.branchB &&
    law.isArbitrage w.baseState w.finalA w.finalB

/-- **Sequence-Arbitrage & Replay Disproof Theorem**: any witness accepted by
`verifySequenceArbitrage` constructively disproves 2-sequence equivalence
inside the Lean 4 kernel. -/
theorem verifySequenceArbitrage_disproves_equivalence {S A : Type}
    (law : SequenceArbitrageLaw S A)
    (sys : CheckedSystem S A)
    (w : SequenceArbitrageWitness S A)
    (hOk : verifySequenceArbitrage law sys w = true) :
    ¬ (∀ s stepsA stepsB,
        Reachable sys.isInit sys.stepRel s →
        traceStepsValid sys.stepRel s stepsA →
        traceStepsValid sys.stepRel s stepsB →
        law.isArbitrage s (traceFinalState s stepsA) (traceFinalState s stepsB) = false) := by
  unfold verifySequenceArbitrage at hOk
  simp only [Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨hPref, hA⟩, hB⟩, hArb⟩
  intro hEqv
  have hReach := verifyTrace_reachable sys w.prefixTrace hPref
  have hValidA := checkTraceSteps_sound sys.stepRel sys.stepCheck sys.stepCheck_sound
    w.branchA w.baseState hA
  have hValidB := checkTraceSteps_sound sys.stepRel sys.stepCheck sys.stepCheck_sound
    w.branchB w.baseState hB
  have hFalse := hEqv w.baseState w.branchA w.branchB hReach hValidA hValidB
  dsimp only [SequenceArbitrageWitness.finalA, SequenceArbitrageWitness.finalB,
    SequenceArbitrageWitness.baseState] at hArb hFalse
  rw [hFalse] at hArb
  cases hArb

/-- Generate standard replay (`[a]` vs `[a, a]`) and pairwise commutation
(`[a, b]` vs `[b, a]`) challenge pairs from a finite action alphabet. -/
def commutationAndReplayPairs {A : Type} [DecidableEq A] (actions : List A) :
    List (List A × List A) :=
  let replays := actions.map fun a => ([a], [a, a])
  let commutes := actions.flatMap fun a =>
    actions.filterMap fun b =>
      if a == b then none else some ([a, b], [b, a])
  replays ++ commutes

private def searchArbitrageTryPairs {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SequenceArbitrageLaw S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (tr : AttackTrace S A) :
    List (List A × List A) → Option (SequenceArbitrageWitness S A)
  | [] => none
  | (actsA, actsB) :: rest =>
      match execActionSeq stepFn tr.finalState actsA, execActionSeq stepFn tr.finalState actsB with
      | some sA, some sB =>
          let w : SequenceArbitrageWitness S A :=
            { prefixTrace := tr, branchA := sA, branchB := sB }
          if verifySequenceArbitrage law sys w then some w
          else searchArbitrageTryPairs law sys stepFn tr rest
      | _, _ => searchArbitrageTryPairs law sys stepFn tr rest

private def searchArbitrageTrySeeds {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SequenceArbitrageLaw S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (candidatePairs : List (List A × List A)) :
    List (AttackTrace S A) → Option (SequenceArbitrageWitness S A)
  | [] => none
  | tr :: rest =>
      match searchArbitrageTryPairs law sys stepFn tr candidatePairs with
      | some w => some w
      | none => searchArbitrageTrySeeds law sys stepFn candidatePairs rest

/-- Automated discovery oracle probing 2-sequence action pairs across reachable
`seedTraces`. -/
def searchSequenceArbitrage {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SequenceArbitrageLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidatePairs : List (List A × List A)) : Option (SequenceArbitrageWitness S A) :=
  searchArbitrageTrySeeds law (CheckedSystem.ofForwardStep name isInit stepFn)
    stepFn candidatePairs seedTraces

private theorem searchArbitrageTryPairs_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SequenceArbitrageLaw S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (tr : AttackTrace S A) :
    ∀ (pairs : List (List A × List A)) (w : SequenceArbitrageWitness S A),
      searchArbitrageTryPairs law sys stepFn tr pairs = some w →
      verifySequenceArbitrage law sys w = true
  | [], _, h => by cases h
  | (actsA, actsB) :: rest, w, h => by
      unfold searchArbitrageTryPairs at h
      cases hA : execActionSeq stepFn tr.finalState actsA with
      | none =>
          rw [hA] at h
          exact searchArbitrageTryPairs_sound law sys stepFn tr rest w h
      | some sA =>
          rw [hA] at h
          cases hB : execActionSeq stepFn tr.finalState actsB with
          | none =>
              rw [hB] at h
              exact searchArbitrageTryPairs_sound law sys stepFn tr rest w h
          | some sB =>
              rw [hB] at h
              dsimp only at h
              split at h
              · rename_i hVer
                injection h with hEq
                subst hEq
                exact hVer
              · exact searchArbitrageTryPairs_sound law sys stepFn tr rest w h

private theorem searchArbitrageTrySeeds_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SequenceArbitrageLaw S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (candidatePairs : List (List A × List A)) :
    ∀ (seeds : List (AttackTrace S A)) (w : SequenceArbitrageWitness S A),
      searchArbitrageTrySeeds law sys stepFn candidatePairs seeds = some w →
      verifySequenceArbitrage law sys w = true
  | [], _, h => by cases h
  | tr :: rest, w, h => by
      unfold searchArbitrageTrySeeds at h
      cases hTry : searchArbitrageTryPairs law sys stepFn tr candidatePairs with
      | some w0 =>
          rw [hTry] at h
          injection h with hEq
          subst hEq
          exact searchArbitrageTryPairs_sound law sys stepFn tr candidatePairs w0 hTry
      | none =>
          rw [hTry] at h
          exact searchArbitrageTrySeeds_sound law sys stepFn candidatePairs rest w h

/-- **Automated Sequence-Arbitrage Oracle Soundness**: every witness returned
by `searchSequenceArbitrage` constructively passes `verifySequenceArbitrage`
inside the Lean 4 kernel. -/
theorem searchSequenceArbitrage_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SequenceArbitrageLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidatePairs : List (List A × List A))
    (w : SequenceArbitrageWitness S A)
    (hSome : searchSequenceArbitrage law name isInit stepFn seedTraces candidatePairs = some w) :
    verifySequenceArbitrage law (CheckedSystem.ofForwardStep name isInit stepFn) w = true :=
  searchArbitrageTrySeeds_sound law (CheckedSystem.ofForwardStep name isInit stepFn)
    stepFn candidatePairs seedTraces w hSome

/-- Decidable kernel verifier certifying that a mandatory business workflow
`goal` is reachable in `sys` via `tr` without triggering any `spec` threat. -/
def verifyWorkflowWitness {S A : Type}
    (spec : BusinessSpec S A)
    (sys : CheckedSystem S A)
    (goal : WorkflowGoal S)
    (tr : AttackTrace S A) : Bool :=
  verifyPositiveTrace spec sys tr && goal.isReached tr.finalState

/-- **Mandatory Business Workflow Liveness Theorem**: any witness accepted by
`verifyWorkflowWitness` constructively proves inside the Lean 4 kernel that
`goal` is reachable in `sys` in a non-threat state (defeating over-constrained
"safe because broken" designs). -/
theorem verifyWorkflowWitness_certifies_reachability {S A : Type}
    (spec : BusinessSpec S A)
    (sys : CheckedSystem S A)
    (goal : WorkflowGoal S)
    (tr : AttackTrace S A)
    (hOk : verifyWorkflowWitness spec sys goal tr = true) :
    ∃ s, Reachable sys.isInit sys.stepRel s ∧
      spec.anyThreatActive s = false ∧ goal.isReached s = true := by
  unfold verifyWorkflowWitness verifyPositiveTrace at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
  rcases hOk with ⟨⟨hTr, hNoThreat⟩, hGoal⟩
  exact ⟨tr.finalState, verifyTrace_reachable sys tr hTr, hNoThreat, hGoal⟩

private def searchWorkflowBfs {S A : Type}
    (spec : BusinessSpec S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (goal : WorkflowGoal S) :
    Nat → List (AttackTrace S A) → Option (AttackTrace S A)
  | 0, frontier =>
      frontier.find? fun tr => verifyWorkflowWitness spec sys goal tr
  | depth + 1, frontier =>
      match frontier.find? fun tr => verifyWorkflowWitness spec sys goal tr with
      | some tr => some tr
      | none =>
          let nextFrontier := frontier.flatMap fun tr =>
            (stepFn tr.finalState).map fun (a, next) =>
              { initial := tr.initial, steps := tr.steps ++ [(a, next)] }
          searchWorkflowBfs spec sys stepFn goal depth nextFrontier

/-- Bounded forward BFS witness synthesizer for mandatory business workflows,
returning a kernel-checked `AttackTrace S A` reaching `goal` safely. -/
def searchWorkflowWitness {S A : Type} [DecidableEq S] [DecidableEq A]
    (spec : BusinessSpec S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (initStates : List S) (goal : WorkflowGoal S)
    (maxDepth : Nat) : Option (AttackTrace S A) :=
  let sys := CheckedSystem.ofForwardStep name isInit stepFn
  let initFrontier : List (AttackTrace S A) :=
    (initStates.filter isInit).map fun s => { initial := s, steps := [] }
  searchWorkflowBfs spec sys stepFn goal maxDepth initFrontier

private theorem searchWorkflowBfs_sound {S A : Type}
    (spec : BusinessSpec S A) (sys : CheckedSystem S A) (stepFn : S → List (A × S))
    (goal : WorkflowGoal S) :
    ∀ (depth : Nat) (frontier : List (AttackTrace S A)) (tr : AttackTrace S A),
      searchWorkflowBfs spec sys stepFn goal depth frontier = some tr →
      verifyWorkflowWitness spec sys goal tr = true
  | 0, frontier, tr, h => by
      unfold searchWorkflowBfs at h
      exact List.find?_some h
  | depth + 1, frontier, tr, h => by
      unfold searchWorkflowBfs at h
      cases hFind : frontier.find? (fun t => verifyWorkflowWitness spec sys goal t) with
      | some t0 =>
          rw [hFind] at h
          injection h with hEq
          subst hEq
          exact List.find?_some hFind
      | none =>
          rw [hFind] at h
          exact searchWorkflowBfs_sound spec sys stepFn goal depth _ tr h

/-- **Workflow Witness Oracle Soundness**: every trace discovered by
`searchWorkflowWitness` constructively certifies non-threat reachability of
`goal` inside the Lean 4 kernel. -/
theorem searchWorkflowWitness_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (spec : BusinessSpec S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (initStates : List S) (goal : WorkflowGoal S)
    (maxDepth : Nat) (tr : AttackTrace S A)
    (hSome : searchWorkflowWitness spec name isInit stepFn initStates goal maxDepth = some tr) :
    verifyWorkflowWitness spec (CheckedSystem.ofForwardStep name isInit stepFn) goal tr = true :=
  searchWorkflowBfs_sound spec (CheckedSystem.ofForwardStep name isInit stepFn)
    stepFn goal maxDepth ((initStates.filter isInit).map fun s => { initial := s, steps := [] }) tr hSome

end LeanPoo.Challenge.Oracle
