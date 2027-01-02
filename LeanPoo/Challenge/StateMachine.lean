/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Compact Finite-State Challenge Machine Builder (`LeanPoo.Challenge.StateMachine`).

  Eliminates repetitive per-subsystem modeling boilerplate by deriving all
  Challenge artifacts from a single declarative `FiniteMachine S A`:
  - `toBusinessSpec`: `BusinessSpec S A` with a proved safety invariant;
  - `toBackwardSystem`: `BackwardSystem S A` backed by `forwardPredecessors`;
  - `toCheckedSystem`: `CheckedSystem S A` for kernel trace verification;
  - `toBackwardProbe`: `BackwardProbe` with automatic JSON trace encoding;
  - `mutantProbe`: kernel-backed `MutantProbe` derived from any mutated `stepFn`;
  - `positiveWitness`: kernel-verified non-vacuity witness from an `AttackTrace`.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Refutation

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Proof
open LeanPoo.Verification

/-- Declarative finite-state machine bundle from which `BusinessSpec`,
`BackwardSystem`, `CheckedSystem`, `BackwardProbe`, `MutantProbe`, and
non-vacuity witnesses are derived in one line each. -/
structure FiniteMachine (S A : Type) where
  name : String
  isInit : S → Bool
  inv : S → Bool
  states : List S
  stepFn : S → List (A × S)
  threats : List (ThreatGoal S)
  encodeState : S → Json
  encodeAction : A → Json

namespace FiniteMachine

/-- Derive a `Protocol S A` from a `FiniteMachine` given a single preservation proof. -/
@[instance_reducible] def toProtocol {S A : Type} (m : FiniteMachine S A)
    (hPres : ∀ s a s', m.inv s = true → (a, s') ∈ m.stepFn s → m.inv s' = true) :
    Protocol S A where
  inv := fun s => m.inv s = true
  authorized := fun _ _ => True
  transition := fun s a s' => (a, s') ∈ m.stepFn s
  step_sound := fun s a s' hInv _ hStep => hPres s a s' hInv hStep

/-- Derive a `BusinessSpec S A` directly from `FiniteMachine`. -/
def toBusinessSpec {S A : Type} (m : FiniteMachine S A)
    (hPres : ∀ s a s', m.inv s = true → (a, s') ∈ m.stepFn s → m.inv s' = true) :
    BusinessSpec S A where
  name := m.name
  protocol := m.toProtocol hPres
  threats := m.threats

/-- Derive a sound `BackwardSystem S A` directly from `FiniteMachine`. -/
def toBackwardSystem {S A : Type} [DecidableEq S] (m : FiniteMachine S A) :
    BackwardSystem S A :=
  BackwardSystem.ofForwardStep m.isInit m.states m.stepFn

/-- Derive a `CheckedSystem S A` directly from `FiniteMachine`. -/
def toCheckedSystem {S A : Type} [DecidableEq S] [DecidableEq A]
    (m : FiniteMachine S A) : CheckedSystem S A :=
  CheckedSystem.ofForwardStep m.name m.isInit m.stepFn

/-- Canonical JSON trace encoder for a `FiniteMachine`. -/
def encodeTrace {S A : Type} (m : FiniteMachine S A)
    (tr : AttackTrace S A) : Json :=
  Json.mkObj
    [ ("machine", .str m.name),
      ("initial", m.encodeState tr.initial),
      ("final", m.encodeState tr.finalState),
      ("length", Lean.toJson tr.steps.length),
      ("steps", .arr (tr.steps.map fun p =>
        Json.mkObj [("action", m.encodeAction p.1), ("state", m.encodeState p.2)]).toArray) ]

/-- Derive a `BackwardProbe` for the safe machine itself. -/
def toBackwardProbe {S A : Type} [DecidableEq S]
    (m : FiniteMachine S A)
    (spec : BusinessSpec S A)
    (label : String := m.name ++ "-bfs") : BackwardProbe :=
  BackwardProbe.ofBusinessSpec label spec m.toBackwardSystem m.states m.encodeTrace

/-- Derive a kernel-backed `MutantProbe` by replacing `stepFn` with `mutStepFn`
over `mutStates` (defaulting to `m.states`). -/
def mutantProbe {S A : Type} [DecidableEq S]
    (m : FiniteMachine S A)
    (spec : BusinessSpec S A)
    (mutantName : String)
    (mutStepFn : S → List (A × S))
    (maxDepth maxExpanded : Nat)
    (mutStates : List S := m.states)
    (mandatory : Bool := true) : MutantProbe :=
  MutantProbe.ofBackwardSpec
    mutantName
    spec
    (BackwardSystem.ofForwardStep m.isInit mutStates mutStepFn)
    mutStates
    maxDepth
    maxExpanded
    mandatory

/-- Derive a kernel-checked positive non-vacuity witness pair `(label, Bool)`
from a concrete candidate trace `tr`. -/
def positiveWitness {S A : Type} [DecidableEq S] [DecidableEq A]
    (m : FiniteMachine S A) (spec : BusinessSpec S A)
    (label : String) (tr : AttackTrace S A) : String × Bool :=
  (label, verifyPositiveTrace spec m.toCheckedSystem tr)

/-- **Positive Witness Soundness**: whenever `m.positiveWitness` returns `true`,
there constructively exists a reachable safe state in `m.toCheckedSystem`. -/
theorem positiveWitness_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (m : FiniteMachine S A) (spec : BusinessSpec S A)
    (label : String) (tr : AttackTrace S A)
    (hOk : (m.positiveWitness spec label tr).2 = true) :
    ∃ s, Reachable m.toCheckedSystem.isInit m.toCheckedSystem.stepRel s ∧
      spec.anyThreatActive s = false :=
  verifyPositiveTrace_witnesses_nonVacuity spec m.toCheckedSystem tr hOk

/-- **Mutant Kill Soundness**: whenever `m.mutantProbe` reports `killed = true`,
safety of the mutated transition system is provably FALSE inside the Lean 4
kernel (`0 sorryAx`, `0 native_decide`). -/
theorem mutantProbe_killed_disproves_safety {S A : Type} [DecidableEq S]
    (m : FiniteMachine S A) (spec : BusinessSpec S A)
    (mutantName : String) (mutStepFn : S → List (A × S))
    (maxDepth maxExpanded : Nat) (mutStates : List S) (mandatory : Bool)
    (hKilled : (m.mutantProbe spec mutantName mutStepFn maxDepth maxExpanded mutStates mandatory).killed = true) :
    ¬ (∀ s, Reachable m.isInit (fun s a s' => (a, s') ∈ mutStepFn s) s →
        spec.anyThreatActive s = false) := by
  unfold mutantProbe MutantProbe.ofBackwardSpec at hKilled
  cases hRes : refuteBusinessThreats spec
      (BackwardSystem.ofForwardStep m.isInit mutStates mutStepFn) mutStates maxDepth maxExpanded with
  | exhausted _ => rw [hRes] at hKilled; cases hKilled
  | budgetExceeded _ => rw [hRes] at hKilled; cases hKilled
  | refuted tr =>
      exact refuteBusinessThreats_disproves_safety spec
        (BackwardSystem.ofForwardStep m.isInit mutStates mutStepFn)
        mutStates maxDepth maxExpanded tr hRes

end FiniteMachine

end LeanPoo.Challenge
