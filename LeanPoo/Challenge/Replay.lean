/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Differential Witness-to-Host Replay & 3-Valued Selective Adjudication
  (`LeanPoo.Challenge.Replay`).

  Domain-agnostic algebraic engine closing the gap between abstract formal
  specifications and concrete compiled host observations (C, Rust, Scheme,
  or FFI binaries) under a Zero-SMT Lean 4 kernel TCB:

  1. `DifferentialWitness`: concrete input + expected specification oracle
     output + concrete host output proving refinement divergence.
  2. `verifyDivergence_disproves_refinement`: constructive kernel theorem
     proving `¬ (∀ x, valid x = true → equiv (host x) (specOracle x) = true)`.
  3. `SelectiveVerdict` (`refuted | evidenceSupported | abstain`): 3-valued
     selective adjudication preventing vacuous passes when held-out coverage
     falls below a C4-sealed `minHeldOut` threshold.
  4. `classifyReplay_refuted_sound`, `classifyReplay_abstain_on_insufficient_heldout`,
     and `classifyReplay_supported_requires_heldout`: kernel guarantees that
     empty/unexercised held-out suites ALWAYS return `.abstain` and can never
     masquerade as `.evidenceSupported`.
  5. Canonical `"leanpoo.witness-replay.v1"` JSON payload + `ReplayProbe` for
     open JSON-POO `prototypes+: ["witness-replay"]` composition.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import Lean.Data.Json

namespace LeanPoo.Challenge.Replay

open Lean (Json)

/-! ## 1. Differential Host-to-Spec Divergence Witness -/

/-- Concrete counterexample witness exposing a divergence between an abstract
specification oracle (`specOracle`) and a concrete host execution (`hostOut`). -/
structure DifferentialWitness (I O : Type) where
  input : I
  expectedOut : O
  hostOut : O
  deriving DecidableEq, Repr

/-- Decidable kernel checker for a `DifferentialWitness`:
`input` satisfies `valid`, `expectedOut == specOracle input`, and
`equiv hostOut expectedOut = false`. -/
def verifyDivergence {I O : Type} [DecidableEq O]
    (valid : I → Bool) (specOracle : I → O) (equiv : O → O → Bool)
    (w : DifferentialWitness I O) : Bool :=
  valid w.input &&
  (w.expectedOut == specOracle w.input) &&
  !equiv w.hostOut w.expectedOut

/-- **Kernel Soundness of Differential Witness Replay**: any concrete witness
observed from `host` that passes `verifyDivergence` constructively disproves
functional refinement `∀ x, valid x = true → equiv (host x) (specOracle x) = true`. -/
theorem verifyDivergence_disproves_refinement {I O : Type} [DecidableEq O]
    (valid : I → Bool) (specOracle host : I → O) (equiv : O → O → Bool)
    (w : DifferentialWitness I O)
    (hObs : w.hostOut = host w.input)
    (hOk : verifyDivergence valid specOracle equiv w = true) :
    ¬ (∀ x, valid x = true → equiv (host x) (specOracle x) = true) := by
  unfold verifyDivergence at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hOk
  rcases hOk with ⟨⟨hVal, hExp⟩, hDiff⟩
  intro hRefines
  have hAgree := hRefines w.input hVal
  rw [hObs, hExp, hAgree] at hDiff
  cases hDiff

/-! ## 2. 3-Valued Selective Adjudication (`refuted | evidenceSupported | abstain`) -/

/-- 3-valued selective verdict separating kernel-certified divergence
(`refuted`) from insufficient held-out evidence (`abstain`) and bounded
non-refuted differential evidence (`evidenceSupported`). -/
inductive SelectiveVerdict where
  | refuted
  | evidenceSupported
  | abstain
  deriving DecidableEq, Repr

def SelectiveVerdict.label : SelectiveVerdict → String
  | .refuted => "refuted"
  | .evidenceSupported => "evidence-supported"
  | .abstain => "abstain"

/-- One recorded host execution observation paired with whether its input was
held out from the agent's repair/synthesis loop. -/
structure ReplayObservation (I O : Type) where
  input : I
  hostOut : O
  heldOut : Bool := true
  deriving DecidableEq, Repr

/-- Count valid held-out observations in a replay batch. -/
def validHeldOutCount {I O : Type} (valid : I → Bool)
    (observations : List (ReplayObservation I O)) : Nat :=
  (observations.filter fun obs => obs.heldOut && valid obs.input).length

/-- Find the first concrete host-to-spec divergence witness in `observations`. -/
def findDivergence {I O : Type} [DecidableEq O]
    (valid : I → Bool) (specOracle : I → O) (equiv : O → O → Bool)
    (observations : List (ReplayObservation I O)) : Option (DifferentialWitness I O) :=
  observations.findSome? fun obs =>
    let w : DifferentialWitness I O :=
      { input := obs.input, expectedOut := specOracle obs.input, hostOut := obs.hostOut }
    if verifyDivergence valid specOracle equiv w then some w else none

private theorem findSome?_some_replay {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (y : β), xs.findSome? f = some y → ∃ x ∈ xs, f x = some y
  | [], _, h => by simp [List.findSome?] at h
  | x :: xs, y, h => by
      simp only [List.findSome?] at h
      cases hx : f x with
      | some v =>
          rw [hx] at h; injection h with hEq; subst hEq
          exact ⟨x, List.mem_cons_self, hx⟩
      | none =>
          rw [hx] at h
          obtain ⟨x', hMem, hFx⟩ := findSome?_some_replay f xs y h
          exact ⟨x', List.mem_cons_of_mem _ hMem, hFx⟩

theorem findDivergence_sound {I O : Type} [DecidableEq O]
    (valid : I → Bool) (specOracle : I → O) (equiv : O → O → Bool)
    (observations : List (ReplayObservation I O)) (w : DifferentialWitness I O)
    (hFound : findDivergence valid specOracle equiv observations = some w) :
    verifyDivergence valid specOracle equiv w = true := by
  unfold findDivergence at hFound
  obtain ⟨obs, _, hObs⟩ := findSome?_some_replay _ observations w hFound
  dsimp only at hObs
  split at hObs
  · injection hObs with hEq; subst hEq; assumption
  · cases hObs

/-- Selective differential replay classifier:
1. Any concrete divergence immediately returns `(.refuted, some w)`.
2. Otherwise, if `validHeldOutCount < minHeldOut` (or `minHeldOut == 0` with no
   valid held-out inputs when `minHeldOut` is enforced positive), returns
   `(.abstain, none)` so vacuous/unexercised replay suites never claim support.
3. Only when zero divergences occur AND `validHeldOutCount ≥ minHeldOut`
   (with `minHeldOut ≥ 1`) does it return `(.evidenceSupported, none)`. -/
def classifyReplay {I O : Type} [DecidableEq O]
    (valid : I → Bool) (specOracle : I → O) (equiv : O → O → Bool)
    (minHeldOut : Nat) (observations : List (ReplayObservation I O)) :
    SelectiveVerdict × Option (DifferentialWitness I O) :=
  match findDivergence valid specOracle equiv observations with
  | some w => (.refuted, some w)
  | none =>
      let threshold := max 1 minHeldOut
      if validHeldOutCount valid observations < threshold then
        (.abstain, none)
      else
        (.evidenceSupported, none)

/-- **Soundness of `.refuted` Verdict**: whenever `classifyReplay` emits
`(.refuted, some w)`, `w` passes `verifyDivergence`. -/
theorem classifyReplay_refuted_sound {I O : Type} [DecidableEq O]
    (valid : I → Bool) (specOracle : I → O) (equiv : O → O → Bool)
    (minHeldOut : Nat) (observations : List (ReplayObservation I O))
    (w : DifferentialWitness I O)
    (hRef : classifyReplay valid specOracle equiv minHeldOut observations = (.refuted, some w)) :
    verifyDivergence valid specOracle equiv w = true := by
  unfold classifyReplay at hRef
  cases hFind : findDivergence valid specOracle equiv observations with
  | some w' =>
      rw [hFind] at hRef
      injection hRef with _ hW
      injection hW with hEq; subst hEq
      exact findDivergence_sound valid specOracle equiv observations w' hFind
  | none =>
      rw [hFind] at hRef
      dsimp only at hRef
      split at hRef <;> cases hRef

/-- **Anti-Vacuity Abstention Theorem**: when no divergence is observed and
valid held-out coverage is below `max 1 minHeldOut`, `classifyReplay` MUST
return `(.abstain, none)` and can never emit `.evidenceSupported`. -/
theorem classifyReplay_abstain_on_insufficient_heldout {I O : Type} [DecidableEq O]
    (valid : I → Bool) (specOracle : I → O) (equiv : O → O → Bool)
    (minHeldOut : Nat) (observations : List (ReplayObservation I O))
    (hNoDiv : findDivergence valid specOracle equiv observations = none)
    (hLow : validHeldOutCount valid observations < max 1 minHeldOut) :
    classifyReplay valid specOracle equiv minHeldOut observations = (.abstain, none) := by
  unfold classifyReplay
  rw [hNoDiv]
  simp [hLow]

/-- **Held-Out Floor Soundness**: whenever `classifyReplay` returns
`(.evidenceSupported, none)`, at least `max 1 minHeldOut` valid held-out
observations were checked and zero divergences existed. -/
theorem classifyReplay_supported_requires_heldout {I O : Type} [DecidableEq O]
    (valid : I → Bool) (specOracle : I → O) (equiv : O → O → Bool)
    (minHeldOut : Nat) (observations : List (ReplayObservation I O))
    (hSup : classifyReplay valid specOracle equiv minHeldOut observations = (.evidenceSupported, none)) :
    findDivergence valid specOracle equiv observations = none ∧
      max 1 minHeldOut ≤ validHeldOutCount valid observations := by
  unfold classifyReplay at hSup
  cases hFind : findDivergence valid specOracle equiv observations with
  | some _ => rw [hFind] at hSup; cases hSup
  | none =>
      rw [hFind] at hSup
      dsimp only at hSup
      split at hSup
      · cases hSup
      · rename_i hNotLt
        exact ⟨rfl, Nat.le_of_not_lt hNotLt⟩

/-! ## 3. Canonical JSON Payload & Open Type-Erased Replay Probe -/

/-- Canonical `"leanpoo.witness-replay.v1"` JSON payload for differential
host-to-spec divergence witnesses. -/
def DifferentialWitness.toJson {I O : Type}
    (encodeIn : I → Json) (encodeOut : O → Json)
    (w : DifferentialWitness I O) : Json :=
  Json.mkObj
    [ ("schema", .str "leanpoo.witness-replay.v1"),
      ("input", encodeIn w.input),
      ("expectedOut", encodeOut w.expectedOut),
      ("hostOut", encodeOut w.hostOut),
      ("hint", .str "repair host implementation divergence or eliminate incomplete patch bypass") ]

/-- Type-erased differential host-replay probe carried by `Target.replayProbes`. -/
structure ReplayProbe where
  label : String
  verdict : SelectiveVerdict
  heldOutCount : Nat
  minHeldOut : Nat
  witness? : Option Json

/-- Construct a `ReplayProbe` from concrete host observations against a
specification oracle under an explicit held-out coverage floor. -/
def ReplayProbe.ofObservations {I O : Type} [DecidableEq O]
    (label : String)
    (valid : I → Bool) (specOracle : I → O) (equiv : O → O → Bool)
    (minHeldOut : Nat) (observations : List (ReplayObservation I O))
    (encodeIn : I → Json) (encodeOut : O → Json) : ReplayProbe :=
  let (v, w?) := classifyReplay valid specOracle equiv minHeldOut observations
  { label := label
    verdict := v
    heldOutCount := validHeldOutCount valid observations
    minHeldOut := max 1 minHeldOut
    witness? := w?.map (·.toJson encodeIn encodeOut) }

/-- Construct a `ReplayProbe` directly from an executable host function and a
list of `(input, heldOut)` test pairs. -/
def ReplayProbe.ofHostFn {I O : Type} [DecidableEq O]
    (label : String)
    (valid : I → Bool) (specOracle host : I → O) (equiv : O → O → Bool)
    (minHeldOut : Nat) (cases : List (I × Bool))
    (encodeIn : I → Json) (encodeOut : O → Json) : ReplayProbe :=
  ReplayProbe.ofObservations label valid specOracle equiv minHeldOut
    (cases.map fun p => { input := p.1, hostOut := host p.1, heldOut := p.2 })
    encodeIn encodeOut

end LeanPoo.Challenge.Replay
