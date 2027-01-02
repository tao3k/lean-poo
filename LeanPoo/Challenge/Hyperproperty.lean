/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Domain-Agnostic 2-Safety & Relational Hyperproperty Refutation
  (`LeanPoo.Challenge.Hyperproperty`).

  Single-trace safety invariants are structurally blind to cross-execution
  information flow, cross-tenant leakage, temporal look-ahead violations, and
  compositional confused-deputy / taint escalation. This module provides a
  polymorphic, Zero-SMT kernel-checked refutation algebra for 2-safety
  non-interference hyperproperties:

    ∀ s₁ s₂, lowEquiv s₁ s₂ = true →
      obsEq (lowObs (step s₁)) (lowObs (step s₂)) = true

  Any finite witness pair `(leftState, rightState)` checked by
  `verifyBreakage` constructively disproves the universal hyperproperty inside
  the Lean 4 kernel (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`)
  and emits a canonical `"leanpoo.non-interference.v1"` JSON payload.
-/

import Lean.Data.Json

namespace LeanPoo.Challenge.Hyperproperty

open Lean (Json)

private theorem findSome?_some_of_mem_aux {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (b : β), xs.findSome? f = some b →
      ∃ a ∈ xs, f a = some b
  | [], _, h => by cases h
  | x :: xs, b, h => by
      simp only [List.findSome?] at h
      cases hfx : f x with
      | some v =>
          rw [hfx] at h
          injection h with hEq
          subst hEq
          exact ⟨x, List.Mem.head _, hfx⟩
      | none =>
          rw [hfx] at h
          obtain ⟨a, hMem, hFa⟩ := findSome?_some_of_mem_aux f xs b h
          exact ⟨a, List.Mem.tail _ hMem, hFa⟩

/-- Polymorphic 2-trace non-interference breakage witness: two states
`leftState` and `rightState` that are indistinguishable under `lowEquiv`
yet produce distinct low-observable outputs `leftObs` and `rightObs` after
executing `step`. -/
structure NonInterferenceWitness (S O : Type) where
  leftState : S
  rightState : S
  leftObs : O
  rightObs : O
  deriving DecidableEq, Repr

/-- Decidable kernel checker for a `NonInterferenceWitness`. -/
def verifyBreakage {S O : Type} [DecidableEq O]
    (lowEquiv : S → S → Bool) (step : S → S) (lowObs : S → O)
    (obsEq : O → O → Bool) (w : NonInterferenceWitness S O) : Bool :=
  lowEquiv w.leftState w.rightState &&
  (w.leftObs == lowObs (step w.leftState)) &&
  (w.rightObs == lowObs (step w.rightState)) &&
  !obsEq w.leftObs w.rightObs

/-- **Kernel Soundness of 2-Safety Non-Interference Refutation**: any witness
passing `verifyBreakage` constructively disproves the universal 2-safety
non-interference hyperproperty with `0 sorryAx` and `0 SMT`. -/
theorem verifyBreakage_disproves_nonInterference {S O : Type} [DecidableEq O]
    (lowEquiv : S → S → Bool) (step : S → S) (lowObs : S → O)
    (obsEq : O → O → Bool) (w : NonInterferenceWitness S O)
    (hOk : verifyBreakage lowEquiv step lowObs obsEq w = true) :
    ¬ (∀ s₁ s₂, lowEquiv s₁ s₂ = true →
        obsEq (lowObs (step s₁)) (lowObs (step s₂)) = true) := by
  unfold verifyBreakage at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hOk
  rcases hOk with ⟨⟨⟨hEqv, hLeft⟩, hRight⟩, hDiff⟩
  intro hNi
  have hSame := hNi w.leftState w.rightState hEqv
  rw [hLeft, hRight, hSame] at hDiff
  cases hDiff

/-- Finite search over candidate state pairs `(s₁, s₂)` returning the first
kernel-checkable non-interference breakage witness. -/
def searchBreakage {S O : Type} [DecidableEq O]
    (lowEquiv : S → S → Bool) (step : S → S) (lowObs : S → O)
    (obsEq : O → O → Bool) (pairs : List (S × S)) :
    Option (NonInterferenceWitness S O) :=
  pairs.findSome? fun p =>
    let w : NonInterferenceWitness S O :=
      { leftState := p.1
        rightState := p.2
        leftObs := lowObs (step p.1)
        rightObs := lowObs (step p.2) }
    if verifyBreakage lowEquiv step lowObs obsEq w then some w else none

theorem searchBreakage_sound {S O : Type} [DecidableEq O]
    (lowEquiv : S → S → Bool) (step : S → S) (lowObs : S → O)
    (obsEq : O → O → Bool) (pairs : List (S × S))
    (w : NonInterferenceWitness S O)
    (hFound : searchBreakage lowEquiv step lowObs obsEq pairs = some w) :
    verifyBreakage lowEquiv step lowObs obsEq w = true := by
  unfold searchBreakage at hFound
  obtain ⟨p, _, hp⟩ := findSome?_some_of_mem_aux _ pairs w hFound
  dsimp only at hp
  split at hp
  · injection hp with hEq; subst hEq; assumption
  · cases hp

/-- Canonical `"leanpoo.non-interference.v1"` JSON payload for 2-safety
information-flow, temporal look-ahead, and compositional authority leaks. -/
def NonInterferenceWitness.toJson {S O : Type}
    (encodeState : S → Json) (encodeObs : O → Json)
    (w : NonInterferenceWitness S O) : Json :=
  Json.mkObj
    [ ("schema", .str "leanpoo.non-interference.v1"),
      ("leftState", encodeState w.leftState),
      ("rightState", encodeState w.rightState),
      ("leftObs", encodeObs w.leftObs),
      ("rightObs", encodeObs w.rightObs),
      ("hint", .str "eliminate high-to-low information flow, look-ahead leakage, or untrusted-taint authority escalation") ]

/-- Type-erased 2-safety non-interference probe carried by
`Target.nonInterferenceProbes`. -/
structure NonInterferenceProbe where
  label : String
  search : Option Json

def NonInterferenceProbe.ofStepPair {S O : Type} [DecidableEq O]
    (label : String)
    (lowEquiv : S → S → Bool) (step : S → S) (lowObs : S → O)
    (obsEq : O → O → Bool) (pairs : List (S × S))
    (encodeState : S → Json) (encodeObs : O → Json) : NonInterferenceProbe :=
  { label := label
    search := (searchBreakage lowEquiv step lowObs obsEq pairs).map
      (·.toJson encodeState encodeObs) }

end LeanPoo.Challenge.Hyperproperty
