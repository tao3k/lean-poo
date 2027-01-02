/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Inductive, Liveness & Assumption-Drop Refutation Primitives
  (`LeanPoo.Challenge.Inductive`).

  Isolated domain-agnostic witness engines separated from `Synthesis.lean` to
  eliminate flat-namespace pollution:
  - 1-step Counterexample-to-Induction (`CtiWitness`, `verifyCti`, `searchCti`);
  - Adversarial griefing / progress-trap liveness refutation
    (`GriefingTrapWitness`, `honestCanReachGoal`, `verifyGriefingTrap`,
     `searchGriefingTrap`);
  - Environmental assumption-drop falsification (`AssumptionStressProbe`).

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Synthesis

namespace LeanPoo.Challenge.Inductive

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Challenge
open LeanPoo.Verification

/-! ## 1. Counterexample-to-Induction (CTI) Refutation -/

/-- One-step Counterexample-to-Induction (CTI) exposing why a candidate
invariant `inv` fails to be inductive (`inv pre = true ∧ step pre a post ∧ inv post = false`). -/
structure CtiWitness (S A : Type) where
  preState : S
  action : A
  postState : S
  deriving DecidableEq, Repr

/-- Decidable kernel checker for a 1-step CTI witness on `sys`. -/
def verifyCti {S A : Type} (sys : CheckedSystem S A) (inv : S → Bool)
    (w : CtiWitness S A) : Bool :=
  inv w.preState && sys.stepCheck w.preState w.action w.postState && !inv w.postState

/-- **Kernel Soundness of CTI Verification**: any witness passing `verifyCti`
constructively disproves inductiveness of `inv` on `sys.stepRel`. -/
theorem verifyCti_disproves_inductiveness {S A : Type}
    (sys : CheckedSystem S A) (inv : S → Bool) (w : CtiWitness S A)
    (hOk : verifyCti sys inv w = true) :
    ¬ (∀ s a s', inv s = true → sys.stepRel s a s' → inv s' = true) := by
  unfold verifyCti at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
  intro hInd
  have hPost := hInd w.preState w.action w.postState hOk.1.1
    (sys.stepCheck_sound w.preState w.action w.postState hOk.1.2)
  rw [hPost] at hOk
  cases hOk.2

/-- Finite-space CTI search returning the first 1-step witness where `inv`
holds before a transition and fails immediately after. -/
def searchCti {S A : Type} (sys : CheckedSystem S A) (inv : S → Bool)
    (states : List S) (stepFn : S → List (A × S)) : Option (CtiWitness S A) :=
  states.findSome? fun s =>
    if inv s then
      (stepFn s).findSome? fun p =>
        let w : CtiWitness S A := { preState := s, action := p.1, postState := p.2 }
        if verifyCti sys inv w then some w else none
    else none

private theorem findSome?_eq_some_of_guard {α β : Type} (p : α → Option β) :
    ∀ (xs : List α) (y : β), xs.findSome? p = some y → ∃ x ∈ xs, p x = some y
  | [], _, h => by simp [List.findSome?] at h
  | x :: xs, y, h => by
      simp only [List.findSome?] at h
      cases hx : p x with
      | some v =>
          rw [hx] at h
          injection h with hEq; subst hEq
          exact ⟨x, List.mem_cons_self, hx⟩
      | none =>
          rw [hx] at h
          obtain ⟨x', hMem, hPx⟩ := findSome?_eq_some_of_guard p xs y h
          exact ⟨x', List.mem_cons_of_mem _ hMem, hPx⟩

/-- **Soundness of `searchCti`**: every witness discovered by `searchCti`
satisfies `verifyCti sys inv w = true` (hence disproves inductiveness). -/
theorem searchCti_sound {S A : Type}
    (sys : CheckedSystem S A) (inv : S → Bool)
    (states : List S) (stepFn : S → List (A × S))
    (w : CtiWitness S A)
    (hFound : searchCti sys inv states stepFn = some w) :
    verifyCti sys inv w = true := by
  unfold searchCti at hFound
  obtain ⟨s, _, hs⟩ := findSome?_eq_some_of_guard _ states w hFound
  split at hs
  · obtain ⟨p, _, hp⟩ := findSome?_eq_some_of_guard _ (stepFn s) w hs
    dsimp only at hp
    split at hp
    · injection hp with hEq; subst hEq; assumption
    · cases hp
  · cases hs

/-- Canonical `"leanpoo.cti.v1"` JSON payload guiding invariant strengthening. -/
def CtiWitness.toJson {S A : Type}
    (encodeState : S → Json) (encodeAction : A → Json) (w : CtiWitness S A) : Json :=
  Json.mkObj
    [ ("schema", .str "leanpoo.cti.v1"),
      ("preState", encodeState w.preState),
      ("action", encodeAction w.action),
      ("postState", encodeState w.postState),
      ("hint", .str "strengthen invariant to exclude preState or tighten guard on action") ]

/-- Type-erased CTI inductive-gap probe carried by `Target.ctiProbes`. -/
structure CtiProbe where
  label : String
  search : Option Json

/-- Construct a `CtiProbe` from a finite state list and forward step function. -/
def CtiProbe.ofForwardStep {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String) (isInit : S → Bool) (inv : S → Bool)
    (states : List S) (stepFn : S → List (A × S))
    (encodeState : S → Json) (encodeAction : A → Json) : CtiProbe :=
  let sys := CheckedSystem.ofForwardStep label isInit stepFn
  { label := label
    search := (searchCti sys inv states stepFn).map (·.toJson encodeState encodeAction) }

/-! ## 2. Adversarial Griefing / Progress-Trap Refutation -/

private def honestBfs {S A : Type} [DecidableEq S]
    (honestStepFn : S → List (A × S)) (goal : S → Bool) :
    Nat → Nat → List S → List S → Bool
  | 0, _, _, _ => false
  | _, 0, _, _ => false
  | _, _, [], _ => false
  | fuel + 1, budget, frontier, visited =>
      if frontier.any goal then true
      else
        let nextRaw := frontier.flatMap fun s => (honestStepFn s).map Prod.snd
        let nextNew := nextRaw.foldl
          (fun acc s => if visited.contains s || acc.contains s then acc else acc ++ [s]) []
        let rem := budget - frontier.length
        if rem == 0 then false
        else honestBfs honestStepFn goal fuel rem nextNew (visited ++ nextNew)

/-- Bounded honest-only BFS checking whether `goal` remains reachable from
`start` using ONLY `honestStepFn` (without adversarial cooperation). -/
def honestCanReachGoal {S A : Type} [DecidableEq S]
    (honestStepFn : S → List (A × S)) (goal : S → Bool)
    (start : S) (maxDepth maxExpanded : Nat) : Bool :=
  honestBfs honestStepFn goal (maxDepth + 1) (maxExpanded + 1) [start] [start]

/-- Concrete witness proving an adversary can drive `fullSys` into a reachable
trap state where honest actors can no longer reach `goal` (griefing / DoS). -/
structure GriefingTrapWitness (S A : Type) where
  attackPrefix : AttackTrace S A

/-- Decidable verifier checking that `w.attackPrefix` is a valid trace of
`fullSys` ending in a state from which `honestCanReachGoal` returns `false`. -/
def verifyGriefingTrap {S A : Type} [DecidableEq S]
    (fullSys : CheckedSystem S A) (honestStepFn : S → List (A × S))
    (goal : S → Bool) (honestDepth honestExpanded : Nat)
    (w : GriefingTrapWitness S A) : Bool :=
  verifyTrace fullSys w.attackPrefix &&
    !honestCanReachGoal honestStepFn goal w.attackPrefix.finalState honestDepth honestExpanded

/-- **Kernel Soundness of Griefing Trap Verification**: any passing witness
constructively certifies reachability of a starvation trap state in `fullSys`. -/
theorem verifyGriefingTrap_reaches_trap {S A : Type} [DecidableEq S]
    (fullSys : CheckedSystem S A) (honestStepFn : S → List (A × S))
    (goal : S → Bool) (honestDepth honestExpanded : Nat)
    (w : GriefingTrapWitness S A)
    (hOk : verifyGriefingTrap fullSys honestStepFn goal honestDepth honestExpanded w = true) :
    Reachable fullSys.isInit fullSys.stepRel w.attackPrefix.finalState ∧
      honestCanReachGoal honestStepFn goal w.attackPrefix.finalState honestDepth honestExpanded = false := by
  unfold verifyGriefingTrap at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
  exact ⟨verifyTrace_reachable fullSys w.attackPrefix hOk.1, hOk.2⟩

private def searchGriefingAux {S A : Type} [DecidableEq S]
    (fullSys : CheckedSystem S A)
    (fullStepFn honestStepFn : S → List (A × S))
    (goal : S → Bool) (honestDepth honestExpanded : Nat) :
    Nat → Nat → List (AttackTrace S A) → List S → Option (GriefingTrapWitness S A)
  | 0, _, _, _ => none
  | _, 0, _, _ => none
  | _, _, [], _ => none
  | fuel + 1, budget, frontier, visited =>
      match frontier.findSome? fun tr =>
          let w : GriefingTrapWitness S A := { attackPrefix := tr }
          if verifyGriefingTrap fullSys honestStepFn goal honestDepth honestExpanded w then
            some w
          else none with
      | some w => some w
      | none =>
          let nextRaw := frontier.flatMap fun tr =>
            (fullStepFn tr.finalState).map fun p => { tr with steps := tr.steps ++ [p] }
          let (nextNew, visited') := nextRaw.foldl
            (fun (acc : List (AttackTrace S A) × List S) tr =>
              let s := tr.finalState
              if acc.2.contains s then acc else (acc.1 ++ [tr], acc.2 ++ [s]))
            ([], visited)
          let rem := budget - frontier.length
          if rem == 0 then none
          else searchGriefingAux fullSys fullStepFn honestStepFn goal honestDepth honestExpanded
            fuel rem nextNew visited'

/-- Shortest-prefix BFS searching for an adversarial griefing trap state. -/
def searchGriefingTrap {S A : Type} [DecidableEq S]
    (fullSys : CheckedSystem S A) (fullStepFn honestStepFn : S → List (A × S))
    (initStates : List S) (goal : S → Bool)
    (attackDepth honestDepth maxExpanded : Nat) : Option (GriefingTrapWitness S A) :=
  let seeds := (initStates.filter fullSys.isInit).map fun s => { initial := s, steps := [] }
  searchGriefingAux fullSys fullStepFn honestStepFn goal honestDepth maxExpanded
    (attackDepth + 1) (maxExpanded + 1) seeds (seeds.map AttackTrace.initial)

/-- Type-erased adversarial griefing liveness probe carried by `Target.griefingProbes`. -/
structure GriefingProbe where
  label : String
  search : Budget → Option Json

/-- Construct a `GriefingProbe` emitting `"leanpoo.griefing.v1"` with an
embedded `"leanpoo.reproducer.v1"` adversarial prefix when a trap exists. -/
def GriefingProbe.ofForwardStep {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String) (isInit : S → Bool)
    (fullStepFn honestStepFn : S → List (A × S))
    (initStates : List S) (goal : S → Bool)
    (encodeState : S → Json) (encodeAction : A → Json) : GriefingProbe :=
  let fullSys := CheckedSystem.ofForwardStep label isInit fullStepFn
  { label := label
    search := fun b =>
      (searchGriefingTrap fullSys fullStepFn honestStepFn initStates goal
        b.maxDepth b.maxDepth b.maxExpanded).map fun w =>
        Json.mkObj
          [ ("schema", .str "leanpoo.griefing.v1"),
            ("label", .str label),
            ("trapState", encodeState w.attackPrefix.finalState),
            ("reproducer", w.attackPrefix.toReproducerJson encodeState encodeAction) ] }

/-! ## 3. Environmental Assumption-Drop Falsification -/

/-- Assumption-drop stress probe checking whether relaxing an environmental
assumption (`assumption`) causes a kernel-certified safety collapse. -/
structure AssumptionStressProbe where
  label : String
  assumption : String
  failClosedGuarded : Bool
  collapsedWitness? : Option Json

/-- Kernel-checked constructor testing whether `candidateTrace` breaches `spec`
once an environmental assumption is dropped (`droppedSys`). -/
def AssumptionStressProbe.ofCheckedDrop {S A : Type}
    (label assumption : String) (failClosedGuarded : Bool)
    (spec : BusinessSpec S A) (droppedSys : CheckedSystem S A)
    (candidateTrace : AttackTrace S A)
    (encodeState : S → Json) (encodeAction : A → Json) : AssumptionStressProbe :=
  let collapsed? :=
    if verifyAttackTrace spec droppedSys candidateTrace then
      some (Json.mkObj
        [ ("schema", .str "leanpoo.assumption-collapse.v1"),
          ("label", .str label),
          ("droppedAssumption", .str assumption),
          ("failClosedGuarded", .bool failClosedGuarded),
          ("reproducer", candidateTrace.toReproducerJson encodeState encodeAction) ])
    else none
  { label, assumption, failClosedGuarded, collapsedWitness? := collapsed? }

/-- **Kernel Soundness of Assumption-Drop Falsification**: if
`ofCheckedDrop` records a `collapsedWitness?`, then `droppedSys` provably
violates `spec` safety inside the Lean 4 kernel. -/
theorem assumptionStress_ofCheckedDrop_disproves_dropped_safety {S A : Type}
    (label assumption : String) (failClosedGuarded : Bool)
    (spec : BusinessSpec S A) (droppedSys : CheckedSystem S A)
    (tr : AttackTrace S A) (es : S → Json) (ea : A → Json)
    (hHit : (AssumptionStressProbe.ofCheckedDrop label assumption failClosedGuarded
        spec droppedSys tr es ea).collapsedWitness?.isSome = true) :
    ¬ (∀ s, Reachable droppedSys.isInit droppedSys.stepRel s → spec.anyThreatActive s = false) := by
  unfold AssumptionStressProbe.ofCheckedDrop at hHit
  dsimp only at hHit
  split at hHit
  · exact verifyAttackTrace_disproves_safety spec droppedSys tr (by assumption)
  · cases hHit

end LeanPoo.Challenge.Inductive
