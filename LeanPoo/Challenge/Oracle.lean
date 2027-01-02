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

/-- Generic verified-witness search over a candidate list, guaranteeing that every
returned witness satisfies `verify w = true`. -/
private def findVerified {α W : Type} (build : α → Option W) (verify : W → Bool) :
    List α → Option W
  | [] => none
  | x :: rest =>
      match build x with
      | some w => if verify w then some w else findVerified build verify rest
      | none => findVerified build verify rest

private theorem findVerified_sound {α W : Type} (build : α → Option W) (verify : W → Bool) :
    ∀ (xs : List α) (w : W), findVerified build verify xs = some w → verify w = true
  | [], _, h => by cases h
  | x :: rest, w, h => by
      unfold findVerified at h
      cases hB : build x with
      | none => rw [hB] at h; exact findVerified_sound build verify rest w h
      | some w0 =>
          rw [hB] at h; dsimp only at h
          split at h
          · rename_i hV; injection h with hEq; subst hEq; exact hV
          · exact findVerified_sound build verify rest w h

private def findAcrossSeeds {Seed α W : Type}
    (build : Seed → α → Option W) (verify : W → Bool) (cands : List α) :
    List Seed → Option W
  | [] => none
  | seed :: rest =>
      match findVerified (build seed) verify cands with
      | some w => some w
      | none => findAcrossSeeds build verify cands rest

private theorem findAcrossSeeds_sound {Seed α W : Type}
    (build : Seed → α → Option W) (verify : W → Bool) (cands : List α) :
    ∀ (seeds : List Seed) (w : W),
      findAcrossSeeds build verify cands seeds = some w → verify w = true
  | [], _, h => by cases h
  | seed :: rest, w, h => by
      unfold findAcrossSeeds at h
      cases hF : findVerified (build seed) verify cands with
      | some w0 =>
          rw [hF] at h; injection h with hEq; subst hEq
          exact findVerified_sound (build seed) verify cands w0 hF
      | none =>
          rw [hF] at h; exact findAcrossSeeds_sound build verify cands rest w h

/-- Automated discovery oracle probing candidate `(blockedAction, splitActions)`
decompositions across reachable `seedTraces`. -/
def searchSplitBypass {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SplitBypassLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidateSplits : List (A × List A)) : Option (SplitBypassWitness S A) :=
  findAcrossSeeds
    (fun tr (big, splitActs) =>
      (execActionSeq stepFn tr.finalState splitActs).map fun steps =>
        { prefixTrace := tr, blockedAction := big, splitSteps := steps })
    (verifySplitBypass law (CheckedSystem.ofForwardStep name isInit stepFn)
      (forwardActionBlocked stepFn))
    candidateSplits seedTraces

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
  findAcrossSeeds_sound _ _ candidateSplits seedTraces w hSome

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

/-- Automated discovery oracle probing 2-sequence action pairs across reachable
`seedTraces`. -/
def searchSequenceArbitrage {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : SequenceArbitrageLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidatePairs : List (List A × List A)) : Option (SequenceArbitrageWitness S A) :=
  findAcrossSeeds
    (fun tr (actsA, actsB) =>
      match execActionSeq stepFn tr.finalState actsA, execActionSeq stepFn tr.finalState actsB with
      | some sA, some sB => some { prefixTrace := tr, branchA := sA, branchB := sB }
      | _, _ => none)
    (verifySequenceArbitrage law (CheckedSystem.ofForwardStep name isInit stepFn))
    candidatePairs seedTraces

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
  findAcrossSeeds_sound _ _ candidatePairs seedTraces w hSome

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

/-! ## 4. Rounding-Dust Arbitrage & Reentrant-Callback Interaction Oracles -/

/-- Concrete rounding / fee-dust arbitrage witness comparing an atomic transition
`(atomicAction, atomicNext)` against a split sequence `splitSteps` launched from
the same reachable state `prefixTrace.finalState`. -/
structure RoundingArbitrageWitness (S A : Type) where
  prefixTrace : AttackTrace S A
  atomicAction : A
  atomicNext : S
  splitSteps : List (A × S)
  deriving DecidableEq, Repr

def RoundingArbitrageWitness.splitFinalState {S A : Type}
    (w : RoundingArbitrageWitness S A) : S :=
  traceFinalState w.prefixTrace.finalState w.splitSteps

/-- Decidable kernel verifier certifying a rounding / fee-dust arbitrage witness. -/
def verifyRoundingArbitrage {S A : Type}
    (law : RoundingArbitrageLaw S A) (sys : CheckedSystem S A)
    (w : RoundingArbitrageWitness S A) : Bool :=
  !w.splitSteps.isEmpty &&
    verifyTrace sys w.prefixTrace &&
    sys.stepCheck w.prefixTrace.finalState w.atomicAction w.atomicNext &&
    checkTraceSteps sys.stepCheck w.prefixTrace.finalState w.splitSteps &&
    law.isExploit w.atomicNext w.splitFinalState

/-- **Rounding-Arbitrage Disproof Theorem**: any witness accepted by
`verifyRoundingArbitrage` constructively proves inside Lean's kernel that an
atomic transition and a valid split sequence from the same reachable state
exhibit strict `valueMetric` arbitrage (zero SMT in the proof TCB). -/
theorem verifyRoundingArbitrage_disproves_roundingSafety {S A : Type}
    (law : RoundingArbitrageLaw S A) (sys : CheckedSystem S A)
    (w : RoundingArbitrageWitness S A)
    (hOk : verifyRoundingArbitrage law sys w = true) :
    ¬ (∀ s0 sAtomic sSplit,
        Reachable sys.isInit sys.stepRel s0 →
        sys.stepRel s0 w.atomicAction sAtomic →
        traceStepsValid sys.stepRel s0 w.splitSteps →
        sSplit = traceFinalState s0 w.splitSteps →
        law.isExploit sAtomic sSplit = false) := by
  intro hSafe
  unfold verifyRoundingArbitrage at hOk
  simp only [Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨_, hPrefix⟩, hAtom⟩, hSplit⟩, hExp⟩
  have hFalse := hSafe w.prefixTrace.finalState w.atomicNext w.splitFinalState
    (verifyTrace_reachable sys w.prefixTrace hPrefix)
    (sys.stepCheck_sound _ _ _ hAtom)
    (checkTraceSteps_sound sys.stepRel sys.stepCheck sys.stepCheck_sound
      w.splitSteps w.prefixTrace.finalState hSplit)
    rfl
  rw [hExp] at hFalse; cases hFalse

/-- Automated rounding/fee-dust arbitrage discovery oracle across `seedTraces`. -/
def searchRoundingArbitrage {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : RoundingArbitrageLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidates : List (A × List A)) : Option (RoundingArbitrageWitness S A) :=
  findAcrossSeeds
    (fun tr (atomicAct, splitActs) =>
      match (stepFn tr.finalState).find? (fun p => p.1 == atomicAct),
            execActionSeq stepFn tr.finalState splitActs with
      | some (_, sAtom), some sSplit =>
          some { prefixTrace := tr, atomicAction := atomicAct, atomicNext := sAtom, splitSteps := sSplit }
      | _, _ => none)
    (verifyRoundingArbitrage law (CheckedSystem.ofForwardStep name isInit stepFn))
    candidates seedTraces

theorem searchRoundingArbitrage_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : RoundingArbitrageLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A)) (candidates : List (A × List A))
    (w : RoundingArbitrageWitness S A)
    (hSome : searchRoundingArbitrage law name isInit stepFn seedTraces candidates = some w) :
    verifyRoundingArbitrage law (CheckedSystem.ofForwardStep name isInit stepFn) w = true :=
  findAcrossSeeds_sound _ _ candidates seedTraces w hSome

/-- Concrete reentrant-callback / cross-workflow interaction witness. -/
structure ReentrancyWitness (S A : Type) where
  prefixTrace : AttackTrace S A
  interleavedSteps : List (A × S)
  deriving DecidableEq, Repr

def ReentrancyWitness.finalState {S A : Type} (w : ReentrancyWitness S A) : S :=
  traceFinalState w.prefixTrace.finalState w.interleavedSteps

/-- Decidable kernel verifier certifying a reentrant-callback invariant break. -/
def verifyReentrancyBypass {S A : Type}
    (law : ReentrancyInteractionLaw S A) (sys : CheckedSystem S A)
    (w : ReentrancyWitness S A) : Bool :=
  !w.interleavedSteps.isEmpty &&
    verifyTrace sys w.prefixTrace &&
    checkTraceSteps sys.stepCheck w.prefixTrace.finalState w.interleavedSteps &&
    (w.interleavedSteps.any fun p => law.isCallbackAction p.1) &&
    law.isInvariantBroken w.prefixTrace.finalState w.finalState

/-- **Reentrancy-Bypass Disproof Theorem**: any witness accepted by
`verifyReentrancyBypass` constructively proves inside Lean's kernel that an
interleaved sequence containing a callback action breaks `law` from a reachable
state. -/
theorem verifyReentrancyBypass_disproves_isolation {S A : Type}
    (law : ReentrancyInteractionLaw S A) (sys : CheckedSystem S A)
    (w : ReentrancyWitness S A)
    (hOk : verifyReentrancyBypass law sys w = true) :
    ¬ (∀ s0 s1,
        Reachable sys.isInit sys.stepRel s0 →
        traceStepsValid sys.stepRel s0 w.interleavedSteps →
        s1 = traceFinalState s0 w.interleavedSteps →
        (∃ p ∈ w.interleavedSteps, law.isCallbackAction p.1 = true) →
        law.isInvariantBroken s0 s1 = false) := by
  intro hSafe
  unfold verifyReentrancyBypass at hOk
  simp only [Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨_, hPrefix⟩, hSteps⟩, hCb⟩, hBroken⟩
  have hFalse := hSafe w.prefixTrace.finalState w.finalState
    (verifyTrace_reachable sys w.prefixTrace hPrefix)
    (checkTraceSteps_sound sys.stepRel sys.stepCheck sys.stepCheck_sound
      w.interleavedSteps w.prefixTrace.finalState hSteps)
    rfl (List.any_eq_true.mp hCb)
  rw [hBroken] at hFalse; cases hFalse

/-- Automated reentrant-callback / cross-workflow discovery oracle. -/
def searchReentrancyBypass {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : ReentrancyInteractionLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidateSeqs : List (List A)) : Option (ReentrancyWitness S A) :=
  findAcrossSeeds
    (fun tr acts =>
      (execActionSeq stepFn tr.finalState acts).map fun steps =>
        { prefixTrace := tr, interleavedSteps := steps })
    (verifyReentrancyBypass law (CheckedSystem.ofForwardStep name isInit stepFn))
    candidateSeqs seedTraces

theorem searchReentrancyBypass_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (law : ReentrancyInteractionLaw S A) (name : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A)) (candidateSeqs : List (List A))
    (w : ReentrancyWitness S A)
    (hSome : searchReentrancyBypass law name isInit stepFn seedTraces candidateSeqs = some w) :
    verifyReentrancyBypass law (CheckedSystem.ofForwardStep name isInit stepFn) w = true :=
  findAcrossSeeds_sound _ _ candidateSeqs seedTraces w hSome

/-! ## 4. Kernel-Verified Reachable Seed Discovery (Multi-Step Auto-Seeding) -/

private theorem checkTraceSteps_append {S A : Type} (stepCheck : S → A → S → Bool) :
    ∀ (steps : List (A × S)) (cur : S) (a : A) (next : S),
      checkTraceSteps stepCheck cur steps = true →
      stepCheck (traceFinalState cur steps) a next = true →
      checkTraceSteps stepCheck cur (steps ++ [(a, next)]) = true
  | [], cur, a, next, _, hStep => by
      simp only [List.nil_append, checkTraceSteps, Bool.and_true]
      exact hStep
  | (a0, s0) :: rest, cur, a, next, hSteps, hLast => by
      simp only [List.cons_append, checkTraceSteps, Bool.and_eq_true] at hSteps ⊢
      exact ⟨hSteps.1, checkTraceSteps_append stepCheck rest s0 a next hSteps.2 hLast⟩

private theorem verifyTrace_appendStep {S A : Type} [DecidableEq S] [DecidableEq A]
    (name : String) (isInit : S → Bool) (stepFn : S → List (A × S))
    (tr : AttackTrace S A) (a : A) (next : S)
    (hTr : verifyTrace (CheckedSystem.ofForwardStep name isInit stepFn) tr = true)
    (hMem : (a, next) ∈ stepFn tr.finalState) :
    verifyTrace (CheckedSystem.ofForwardStep name isInit stepFn)
      { initial := tr.initial, steps := tr.steps ++ [(a, next)] } = true := by
  unfold verifyTrace at hTr ⊢
  simp only [Bool.and_eq_true] at hTr ⊢
  refine ⟨hTr.1, checkTraceSteps_append _ tr.steps tr.initial a next hTr.2 ?_⟩
  simp only [CheckedSystem.ofForwardStep]
  exact List.any_eq_true.mpr ⟨(a, next), hMem, by simp⟩

private def collectSeedsGo {S A : Type} [DecidableEq S]
    (stepFn : S → List (A × S)) (maxExpanded : Nat) :
    Nat → List (AttackTrace S A) → List S → List (AttackTrace S A) → List (AttackTrace S A)
  | 0, _, _, acc => acc
  | _, [], _, acc => acc
  | depth + 1, frontier, visited, acc =>
      if visited.length >= maxExpanded then acc
      else
        let nextLayer := frontier.flatMap fun tr =>
          (stepFn tr.finalState).filterMap fun (a, s') =>
            if visited.contains s' then none
            else some { initial := tr.initial, steps := tr.steps ++ [(a, s')] }
        let newStates := nextLayer.map AttackTrace.finalState
        collectSeedsGo stepFn maxExpanded depth nextLayer (newStates ++ visited) (acc ++ nextLayer)

/-- Bounded forward BFS seed collector synthesizing valid multi-step prefix
`AttackTrace`s from `initStates` up to `maxDepth` / `maxExpanded`, allowing
design-challenge probes (`ofSplitBypass`, `ofSequenceArbitrage`,
`ofRoundingArbitrage`, `ofReentrancyBypass`) to attack deep reachable
intermediate states automatically instead of only initial states. -/
def collectReachableSeeds {S A : Type} [DecidableEq S]
    (isInit : S → Bool) (initStates : List S) (stepFn : S → List (A × S))
    (maxDepth : Nat) (maxExpanded : Nat := 128) : List (AttackTrace S A) :=
  let initFiltered := initStates.filter isInit
  let initSeeds := initFiltered.map fun s => { initial := s, steps := [] }
  collectSeedsGo stepFn maxExpanded maxDepth initSeeds initFiltered initSeeds

private theorem collectSeedsGo_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (name : String) (isInit : S → Bool) (stepFn : S → List (A × S)) (maxExpanded : Nat) :
    ∀ (depth : Nat) (frontier : List (AttackTrace S A)) (visited : List S)
      (acc : List (AttackTrace S A)),
      (∀ tr ∈ frontier, verifyTrace (CheckedSystem.ofForwardStep name isInit stepFn) tr = true) →
      (∀ tr ∈ acc, verifyTrace (CheckedSystem.ofForwardStep name isInit stepFn) tr = true) →
      ∀ tr ∈ collectSeedsGo stepFn maxExpanded depth frontier visited acc,
        verifyTrace (CheckedSystem.ofForwardStep name isInit stepFn) tr = true
  | 0, _, _, _, _, hAcc, tr, hMem => hAcc tr hMem
  | _ + 1, [], _, _, _, hAcc, tr, hMem => hAcc tr hMem
  | depth + 1, f :: fs, visited, acc, hFront, hAcc, tr, hMem => by
      unfold collectSeedsGo at hMem
      split at hMem
      · exact hAcc tr hMem
      · have hNext : ∀ tr' ∈ (f :: fs).flatMap (fun tr0 =>
            (stepFn tr0.finalState).filterMap fun (a, s') =>
              if visited.contains s' then none
              else some { initial := tr0.initial, steps := tr0.steps ++ [(a, s')] }),
            verifyTrace (CheckedSystem.ofForwardStep name isInit stepFn) tr' = true := by
          intro tr' hIn
          rw [List.mem_flatMap] at hIn
          rcases hIn with ⟨tr0, hTr0, hFilt⟩
          rw [List.mem_filterMap] at hFilt
          rcases hFilt with ⟨⟨a, s'⟩, hStep, hSome⟩
          dsimp only at hSome
          split at hSome
          · cases hSome
          · injection hSome with hEq
            subst hEq
            exact verifyTrace_appendStep name isInit stepFn tr0 a s' (hFront tr0 hTr0) hStep
        apply collectSeedsGo_sound name isInit stepFn maxExpanded depth _ _ _ hNext _ tr hMem
        intro tr' hIn
        rcases List.mem_append.mp hIn with hA | hN
        · exact hAcc tr' hA
        · exact hNext tr' hN

/-- **Kernel Seed-Discovery Soundness**: every trace synthesized by
`collectReachableSeeds` is a genuinely reachable, valid `AttackTrace` starting
at `isInit`. -/
theorem collectReachableSeeds_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (name : String) (isInit : S → Bool) (initStates : List S) (stepFn : S → List (A × S))
    (maxDepth maxExpanded : Nat) (tr : AttackTrace S A)
    (hMem : tr ∈ collectReachableSeeds isInit initStates stepFn maxDepth maxExpanded) :
    verifyTrace (CheckedSystem.ofForwardStep name isInit stepFn) tr = true := by
  have hInit : ∀ t ∈ (initStates.filter isInit).map (fun s => ({ initial := s, steps := [] } : AttackTrace S A)),
      verifyTrace (CheckedSystem.ofForwardStep name isInit stepFn) t = true := by
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩
    have hIs := (List.mem_filter.mp hs).2
    simp [verifyTrace, CheckedSystem.ofForwardStep, checkTraceSteps, hIs]
  exact collectSeedsGo_sound name isInit stepFn maxExpanded maxDepth _ _ _ hInit hInit tr hMem

private theorem collectSeedsGo_monotone_acc {S A : Type} [DecidableEq S]
    (stepFn : S → List (A × S)) (maxExpanded : Nat) :
    ∀ (depth : Nat) (frontier : List (AttackTrace S A)) (visited : List S)
      (acc : List (AttackTrace S A)) (tr : AttackTrace S A),
      tr ∈ acc → tr ∈ collectSeedsGo stepFn maxExpanded depth frontier visited acc
  | 0, _, _, _, _, hIn => hIn
  | _ + 1, [], _, _, _, hIn => hIn
  | depth + 1, f :: fs, visited, acc, tr, hIn => by
      unfold collectSeedsGo
      split
      · exact hIn
      · exact collectSeedsGo_monotone_acc stepFn maxExpanded depth _ _ _ tr
          (List.mem_append_left _ hIn)

/-- Every valid initial state in `initStates` is retained as a 0-step seed. -/
theorem collectReachableSeeds_contains_init {S A : Type} [DecidableEq S]
    (isInit : S → Bool) (initStates : List S) (stepFn : S → List (A × S))
    (maxDepth maxExpanded : Nat) (s : S)
    (hMem : s ∈ initStates) (hInit : isInit s = true) :
    { initial := s, steps := [] } ∈ collectReachableSeeds isInit initStates stepFn maxDepth maxExpanded := by
  apply collectSeedsGo_monotone_acc
  exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hMem, hInit⟩, rfl⟩

end LeanPoo.Challenge.Oracle
