/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Universal Language-Agnostic Counterexample Witness Schema
  (`LeanPoo.Verification.CounterexampleWitness`).

  Lightweight zero-dependency data layer (`leanpoo.counterexample.v1`) shared by
  `LeanPoo.Quint.Itf`, `LeanPoo.Verification.AlgorithmicRefutation`, and
  downstream FFI/CLI consumers without dragging in heavy conformance or
  prototype closures.
-/

import Lean.Data.Json

namespace LeanPoo.Verification

/-- Classification of an algorithmic, optimization, or theoretical counterexample. -/
inductive CounterexampleKind where
  | optimizationRefinement
  | algebraicLaw
  | theoreticalBound
  | algorithmicConvergence
  deriving DecidableEq, Repr

/-- Canonical wire tag for `CounterexampleKind`. -/
def CounterexampleKind.tag : CounterexampleKind → String
  | .optimizationRefinement => "optimization-refinement"
  | .algebraicLaw => "algebraic-law"
  | .theoreticalBound => "theoretical-bound"
  | .algorithmicConvergence => "algorithmic-convergence"

/-- Parse a wire tag into a `CounterexampleKind`. -/
def CounterexampleKind.fromTag? : String → Option CounterexampleKind
  | "optimization-refinement" => some .optimizationRefinement
  | "algebraic-law" => some .algebraicLaw
  | "theoretical-bound" => some .theoreticalBound
  | "algorithmic-convergence" => some .algorithmicConvergence
  | _ => none

theorem CounterexampleKind.fromTag_tag (k : CounterexampleKind) :
    CounterexampleKind.fromTag? k.tag = some k := by
  cases k <;> rfl

/-- Universal language-agnostic counterexample witness emitted by Lean
algorithmic/optimization/theoretical refuters and replayed against real code. -/
structure CounterexampleWitness where
  kind : CounterexampleKind
  property : String
  witness : Lean.Json
  expected : Lean.Json
  actual : Lean.Json
  note : String := ""

/-- Canonical schema tag for universal algorithmic/theoretical counterexamples. -/
def counterexampleWitnessSchema : String := "leanpoo.counterexample.v1"

/-- Serialize a `CounterexampleWitness` to universal JSON (`leanpoo.counterexample.v1`). -/
def CounterexampleWitness.toJson (w : CounterexampleWitness) : Lean.Json :=
  Lean.Json.mkObj
    [ ("schema", Lean.Json.str counterexampleWitnessSchema)
    , ("kind", Lean.Json.str w.kind.tag)
    , ("property", Lean.Json.str w.property)
    , ("witness", w.witness)
    , ("expected", w.expected)
    , ("actual", w.actual)
    , ("note", Lean.Json.str w.note)
    ]

/-- Render a `CounterexampleWitness` as pretty-printed JSON text. -/
def CounterexampleWitness.toJsonString (w : CounterexampleWitness) : String :=
  w.toJson.pretty 2

/-- Parse a `CounterexampleWitness` from JSON (fail-closed on wrong schema or kind). -/
def CounterexampleWitness.fromJson? (j : Lean.Json) : Option CounterexampleWitness :=
  match j.getObjValAs? String "schema",
        j.getObjValAs? String "kind",
        j.getObjValAs? String "property",
        j.getObjVal? "witness",
        j.getObjVal? "expected",
        j.getObjVal? "actual" with
  | .ok sch, .ok kStr, .ok prop, .ok wit, .ok exp, .ok act =>
      if sch != counterexampleWitnessSchema || prop.isEmpty then
        none
      else
        match CounterexampleKind.fromTag? kStr with
        | none => none
        | some k =>
            let note :=
              match j.getObjValAs? String "note" with
              | .ok s => s
              | .error _ => ""
            some { kind := k, property := prop, witness := wit,
                   expected := exp, actual := act, note := note }
  | _, _, _, _, _, _ => none

/-! ## General Constructive Counterexample Search & Soundness -/

/-- Search a finite candidate list for any witness falsifying `prop`. -/
def searchCounterexample {α : Type} (candidates : List α) (prop : α → Bool) : Option α :=
  candidates.find? fun x => !prop x

/-- Any witness returned by `searchCounterexample` belongs to `candidates` and
genuinely falsifies `prop`. -/
theorem searchCounterexample_mem {α : Type} (candidates : List α) (prop : α → Bool) (x : α)
    (hFind : searchCounterexample candidates prop = some x) :
    x ∈ candidates ∧ prop x = false := by
  unfold searchCounterexample at hFind
  have hMem := List.mem_of_find?_eq_some hFind
  have hPred := List.find?_some hFind
  exact ⟨hMem, by simpa using hPred⟩

/-- Constructive kernel refutation: whenever `searchCounterexample` returns `some x`,
the universal claim `∀ a, prop a = true` is strictly disproved inside Lean's kernel. -/
theorem searchCounterexample_refutes {α : Type} (candidates : List α) (prop : α → Bool) (x : α)
    (hFind : searchCounterexample candidates prop = some x) :
    ¬ (∀ a : α, prop a = true) := by
  intro hAll
  have hFalse := (searchCounterexample_mem candidates prop x hFind).2
  have hTrue := hAll x
  rw [hTrue] at hFalse
  cases hFalse

/-- Bounded completeness: if `searchCounterexample` returns `none`, every candidate
in `candidates` satisfies `prop`. -/
theorem searchCounterexample_none_complete {α : Type} (candidates : List α) (prop : α → Bool)
    (hNone : searchCounterexample candidates prop = none) :
    ∀ a ∈ candidates, prop a = true := by
  intro a hMem
  unfold searchCounterexample at hNone
  have hNot := List.find?_eq_none.mp hNone a hMem
  cases hP : prop a with
  | true => rfl
  | false => simp [hP] at hNot

end LeanPoo.Verification
