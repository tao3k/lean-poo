/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Top-Level Kernel-Guarded Monotonic Evolution Ratchet (`LeanPoo.Evolution.Ratchet`).

  First-class core module (peer to `LeanPoo.Challenge`, `LeanPoo.Business`,
  `LeanPoo.Quint`, and `LeanPoo.Verification`) formalizing the asymmetric
  mutability law for Recursive Self-Improvement (RSI):
  - The trusted verification kernel, C4 `$sealed` contracts, and adjudicators
    are strictly immutable (`KernelBoundary.isIntact`).
  - The JSON-POO prototype overlay (`GenerationFloor`: search budgets, held-out
    floors, and composable `prototypes+` stages) is dynamically adaptable by
    agents under a provably monotonic preorder (`GenerationFloor.monotoneLe`).
  - Previously discovered kernel-certified defects form an append-only
    regression archive (`ArchiveRecord`) that no subsequent generation may drop
    or regress.
  - Multi-round RSI chains preserve kernel immutability and monotonically
    strengthen verification coverage by structural induction
    (`evolutionChain_monotone`).

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import Lean.Data.Json

namespace LeanPoo.Evolution

open Lean (Json)

/-! ## 1. Immutable Trusted Kernel Boundary -/

/-- Digest and seal-preservation witness enforcing that an adaptive evolution
step never mutates the trusted verification kernel or C4 `$sealed` constraints. -/
structure KernelBoundary where
  kernelDigestBefore : String
  kernelDigestAfter : String
  sealedConstraintsPreserved : Bool := true
  deriving DecidableEq, Repr

/-- The trusted kernel boundary is intact iff the digest is non-empty,
unchanged across the generation transition, and all sealed C4 constraints hold. -/
def KernelBoundary.isIntact (kb : KernelBoundary) : Bool :=
  !kb.kernelDigestBefore.isEmpty &&
  (kb.kernelDigestBefore == kb.kernelDigestAfter) &&
  kb.sealedConstraintsPreserved

/-! ## 2. Monotonic JSON-POO Prototype Floor -/

/-- Lower-bound verification floor exported by a resolved JSON-POO prototype
overlay for a single adaptive generation. -/
structure GenerationFloor where
  minDepth : Nat
  minExpanded : Nat
  minHeldOut : Nat
  requiredPrototypes : List String
  deriving DecidableEq, Repr

/-- Decidable monotonic strengthening preorder on `GenerationFloor`:
budgets and held-out floors may only increase, and every required prototype in
generation `a` must remain present in generation `b`. -/
def GenerationFloor.monotoneLe (a b : GenerationFloor) : Bool :=
  decide (a.minDepth ≤ b.minDepth) &&
  decide (a.minExpanded ≤ b.minExpanded) &&
  decide (a.minHeldOut ≤ b.minHeldOut) &&
  a.requiredPrototypes.all fun p => b.requiredPrototypes.contains p

/-- Strict strengthening of a JSON-POO prototype floor: non-weakened AND
strictly raises at least one budget/held-out bound or adds a new prototype. -/
def GenerationFloor.strictlyStronger (a b : GenerationFloor) : Bool :=
  a.monotoneLe b &&
  (decide (a.minDepth < b.minDepth) ||
   decide (a.minExpanded < b.minExpanded) ||
   decide (a.minHeldOut < b.minHeldOut) ||
   b.requiredPrototypes.any fun p => !a.requiredPrototypes.contains p)

theorem GenerationFloor.monotoneLe_refl (a : GenerationFloor) :
    a.monotoneLe a = true := by
  unfold monotoneLe
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨Nat.le_refl _, Nat.le_refl _⟩, Nat.le_refl _⟩, ?_⟩
  intro p hMem
  exact List.contains_iff_mem.mpr hMem

theorem GenerationFloor.monotoneLe_trans {a b c : GenerationFloor}
    (hab : a.monotoneLe b = true) (hbc : b.monotoneLe c = true) :
    a.monotoneLe c = true := by
  unfold monotoneLe at hab hbc ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hab hbc ⊢
  rcases hab with ⟨⟨⟨hd1, he1⟩, hh1⟩, hp1⟩
  rcases hbc with ⟨⟨⟨hd2, he2⟩, hh2⟩, hp2⟩
  refine ⟨⟨⟨Nat.le_trans hd1 hd2, Nat.le_trans he1 he2⟩, Nat.le_trans hh1 hh2⟩, ?_⟩
  intro p hMem
  have hInB : p ∈ b.requiredPrototypes := List.contains_iff_mem.mp (hp1 p hMem)
  exact hp2 p hInB

/-! ## 3. Append-Only Certified Defect Archive & Evolution Step -/

/-- One kernel-certified defect or counterexample witness tracked across RSI
generations. -/
structure ArchiveRecord where
  defectId : String
  kernelCertified : Bool := true
  eliminatedAfter : Bool := true
  deriving DecidableEq, Repr

/-- Every prior archived defect must be kernel-certified and remain eliminated
after the proposed adaptive modification (zero regressions). -/
def allPriorPreserved (prior : List ArchiveRecord) : Bool :=
  prior.all fun r => r.kernelCertified && r.eliminatedAfter

/-- Reject any attempt to inject an uncertified/hallucinated witness into the
regression archive. -/
def hasUncertifiedSubmission (newlyDiscovered : List ArchiveRecord) : Bool :=
  newlyDiscovered.any fun r => !r.kernelCertified

/-- Count genuinely kernel-certified newly discovered defects in this round. -/
def certifiedDiscoveryCount (newlyDiscovered : List ArchiveRecord) : Nat :=
  (newlyDiscovered.filter fun r => r.kernelCertified).length

/-- Complete record of one adaptive RSI transition `generation t → t + 1`. -/
structure EvolutionStep where
  generation : Nat
  boundary : KernelBoundary
  floorBefore : GenerationFloor
  floorAfter : GenerationFloor
  priorArchive : List ArchiveRecord
  newlyDiscovered : List ArchiveRecord := []
  newlyRepairedCount : Nat := 0
  deriving DecidableEq, Repr

/-- Genuine non-vacuous progress criterion preventing no-op churn or
cosmetic oscillation across generations. -/
def hasStrictProgress (step : EvolutionStep) : Bool :=
  step.floorBefore.strictlyStronger step.floorAfter ||
  decide (0 < certifiedDiscoveryCount step.newlyDiscovered) ||
  decide (0 < step.newlyRepairedCount)

/-! ## 4. 5-Valued Kernel Ratchet Adjudicator & Soundness Theorems -/

/-- Adjudication verdict for a single adaptive evolution step. -/
inductive EvolutionVerdict where
  | improved
  | unchanged
  | regressed
  | weakened
  | kernelTampered
  deriving DecidableEq, Repr

def EvolutionVerdict.label : EvolutionVerdict → String
  | .improved => "improved"
  | .unchanged => "unchanged"
  | .regressed => "regressed"
  | .weakened => "weakened"
  | .kernelTampered => "kernel-tampered"

/-- Kernel ratchet adjudicator enforcing strict precedence:
1. Immutable kernel boundary check (`kernelTampered`),
2. Monotonic JSON-POO prototype floor check (`weakened`),
3. Permanent regression archive & witness certification check (`regressed`),
4. Strict non-vacuous progress check (`improved` vs. `unchanged`). -/
def adjudicateEvolution (step : EvolutionStep) : EvolutionVerdict :=
  if !step.boundary.isIntact then
    .kernelTampered
  else if !step.floorBefore.monotoneLe step.floorAfter then
    .weakened
  else if !allPriorPreserved step.priorArchive || hasUncertifiedSubmission step.newlyDiscovered then
    .regressed
  else if hasStrictProgress step then
    .improved
  else
    .unchanged

/-- **Kernel Immutability Theorem**: any RSI proposal that alters the trusted
kernel digest or violates C4 sealed constraints is unconditionally rejected as
`.kernelTampered`. -/
theorem adjudicateEvolution_rejects_kernel_tampering (step : EvolutionStep)
    (hTamper : step.boundary.isIntact = false) :
    adjudicateEvolution step = .kernelTampered := by
  unfold adjudicateEvolution
  simp [hTamper]

/-- **Anti-Weakening Theorem**: any RSI proposal with an intact kernel that
shrinks `GenerationFloor` or drops a required prototype is rejected as
`.weakened`. -/
theorem adjudicateEvolution_rejects_weakening (step : EvolutionStep)
    (hIntact : step.boundary.isIntact = true)
    (hWeak : step.floorBefore.monotoneLe step.floorAfter = false) :
    adjudicateEvolution step = .weakened := by
  unfold adjudicateEvolution
  simp [hIntact, hWeak]

/-- **Anti-Regression Theorem**: if any previously archived defect regresses
(or lacks kernel certification), `adjudicateEvolution` can never accept the step
as `.improved`. -/
theorem adjudicateEvolution_rejects_regression (step : EvolutionStep)
    (r : ArchiveRecord) (hMem : r ∈ step.priorArchive)
    (hBad : (r.kernelCertified && r.eliminatedAfter) = false) :
    adjudicateEvolution step ≠ .improved := by
  have hNotAll : allPriorPreserved step.priorArchive = false := by
    unfold allPriorPreserved
    cases hAll : step.priorArchive.all fun x => x.kernelCertified && x.eliminatedAfter with
    | false => rfl
    | true =>
        have hTrue := (List.all_eq_true.mp hAll) r hMem
        rw [hBad] at hTrue
        cases hTrue
  unfold adjudicateEvolution
  cases hIntact : step.boundary.isIntact <;>
  cases hMono : step.floorBefore.monotoneLe step.floorAfter <;>
  simp [hNotAll]

/-- **Anti-Hallucination Witness Theorem**: injecting any uncertified witness
into `newlyDiscovered` prevents acceptance as `.improved`. -/
theorem adjudicateEvolution_rejects_uncertified_witness (step : EvolutionStep)
    (r : ArchiveRecord) (hMem : r ∈ step.newlyDiscovered)
    (hUncert : r.kernelCertified = false) :
    adjudicateEvolution step ≠ .improved := by
  have hAny : hasUncertifiedSubmission step.newlyDiscovered = true := by
    unfold hasUncertifiedSubmission
    exact List.any_eq_true.mpr ⟨r, hMem, by simp [hUncert]⟩
  unfold adjudicateEvolution
  cases hIntact : step.boundary.isIntact <;>
  cases hMono : step.floorBefore.monotoneLe step.floorAfter <;>
  simp [hAny]

/-- **Soundness of Accepted Improvement**: every `.improved` verdict guarantees
kernel immutability, floor monotonicity, full archive preservation, zero
uncertified witnesses, and strict non-vacuous progress. -/
theorem adjudicateEvolution_improved_guarantees (step : EvolutionStep)
    (hImp : adjudicateEvolution step = .improved) :
    step.boundary.isIntact = true ∧
    step.floorBefore.monotoneLe step.floorAfter = true ∧
    allPriorPreserved step.priorArchive = true ∧
    hasUncertifiedSubmission step.newlyDiscovered = false ∧
    hasStrictProgress step = true := by
  unfold adjudicateEvolution at hImp
  cases hIntact : step.boundary.isIntact with
  | false => simp [hIntact] at hImp
  | true =>
      cases hMono : step.floorBefore.monotoneLe step.floorAfter with
      | false => simp [hIntact, hMono] at hImp
      | true =>
          cases hPrior : allPriorPreserved step.priorArchive with
          | false => simp [hIntact, hMono, hPrior] at hImp
          | true =>
              cases hUncert : hasUncertifiedSubmission step.newlyDiscovered with
              | true => simp [hIntact, hMono, hPrior, hUncert] at hImp
              | false =>
                  cases hProg : hasStrictProgress step with
                  | false => simp [hIntact, hMono, hPrior, hUncert, hProg] at hImp
                  | true => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Multi-Round Inductive RSI Chain Theorem -/

/-- A contiguous chain of accepted RSI transitions starting from `(digest, floor)`
and ending at `(finalDigest, finalFloor)`. -/
def validEvolutionChain (digest : String) (floor : GenerationFloor) :
    List EvolutionStep → String × GenerationFloor → Prop
  | [], (dEnd, fEnd) => dEnd = digest ∧ fEnd = floor
  | s :: rest, target =>
      s.boundary.kernelDigestBefore = digest ∧
      s.floorBefore = floor ∧
      adjudicateEvolution s = .improved ∧
      validEvolutionChain s.boundary.kernelDigestAfter s.floorAfter rest target

/-- **Multi-Round Monotonic RSI Theorem**: across an arbitrary sequence of
accepted adaptive generations, the immutable kernel digest never changes and
the JSON-POO prototype floor strengthens monotonically (`floor₀ ≤ floorₖ`). -/
theorem evolutionChain_monotone :
    ∀ (steps : List EvolutionStep) (d0 dEnd : String) (f0 fEnd : GenerationFloor),
      validEvolutionChain d0 f0 steps (dEnd, fEnd) →
      dEnd = d0 ∧ f0.monotoneLe fEnd = true
  | [], d0, dEnd, f0, fEnd, ⟨hd, hf⟩ => by
      subst hd; subst hf
      exact ⟨rfl, GenerationFloor.monotoneLe_refl _⟩
  | s :: rest, d0, dEnd, f0, fEnd, ⟨hD0, hF0, hImp, hRest⟩ => by
      have ⟨hIntact, hMono, _, _, _⟩ := adjudicateEvolution_improved_guarantees s hImp
      have hDigEq : s.boundary.kernelDigestBefore = s.boundary.kernelDigestAfter := by
        unfold KernelBoundary.isIntact at hIntact
        simp only [Bool.and_eq_true, beq_iff_eq] at hIntact
        exact hIntact.1.2
      have ⟨hDigTail, hMonoTail⟩ :=
        evolutionChain_monotone rest s.boundary.kernelDigestAfter dEnd s.floorAfter fEnd hRest
      refine ⟨?_, ?_⟩
      · rw [hDigTail, ← hDigEq, hD0]
      · rw [← hF0]
        exact GenerationFloor.monotoneLe_trans hMono hMonoTail

/-! ## 6. Canonical JSON Payload & Open Type-Erased Evolution Probe -/

/-- Serialize a `KernelBoundary` to canonical JSON. -/
def KernelBoundary.toJson (b : KernelBoundary) : Json :=
  Json.mkObj
    [ ("kernelDigestBefore", .str b.kernelDigestBefore),
      ("kernelDigestAfter", .str b.kernelDigestAfter),
      ("sealedConstraintsPreserved", .bool b.sealedConstraintsPreserved) ]

/-- Serialize a `GenerationFloor` to canonical JSON. -/
def GenerationFloor.toJson (f : GenerationFloor) : Json :=
  Json.mkObj
    [ ("minDepth", Lean.toJson f.minDepth),
      ("minExpanded", Lean.toJson f.minExpanded),
      ("minHeldOut", Lean.toJson f.minHeldOut),
      ("requiredPrototypes", .arr (f.requiredPrototypes.map Json.str).toArray) ]

/-- Serialize an `ArchiveRecord` to canonical JSON. -/
def ArchiveRecord.toJson (r : ArchiveRecord) : Json :=
  Json.mkObj
    [ ("defectId", .str r.defectId),
      ("kernelCertified", .bool r.kernelCertified),
      ("eliminatedAfter", .bool r.eliminatedAfter) ]

/-- Canonical lossless `"leanpoo.rsi-evolution.v1"` JSON payload for adaptive
RSI ratchet verdicts (roundtrips cleanly through `decodeEvolutionStepE`). -/
def EvolutionStep.toJson (step : EvolutionStep) : Json :=
  let v := adjudicateEvolution step
  Json.mkObj
    [ ("schema", .str "leanpoo.rsi-evolution.v1"),
      ("generation", Lean.toJson step.generation),
      ("verdict", .str v.label),
      ("kernelIntact", Lean.toJson step.boundary.isIntact),
      ("floorMonotone", Lean.toJson (step.floorBefore.monotoneLe step.floorAfter)),
      ("priorArchiveCount", Lean.toJson step.priorArchive.length),
      ("priorPreserved", Lean.toJson (allPriorPreserved step.priorArchive)),
      ("certifiedDiscoveries", Lean.toJson (certifiedDiscoveryCount step.newlyDiscovered)),
      ("newlyRepairedCount", Lean.toJson step.newlyRepairedCount),
      ("strictProgress", Lean.toJson (hasStrictProgress step)),
      ("boundary", step.boundary.toJson),
      ("floorBefore", step.floorBefore.toJson),
      ("floorAfter", step.floorAfter.toJson),
      ("priorArchive", .arr (step.priorArchive.map ArchiveRecord.toJson).toArray),
      ("newlyDiscovered", .arr (step.newlyDiscovered.map ArchiveRecord.toJson).toArray) ]

/-- Type-erased adaptive evolution ratchet probe usable by `LeanPoo.Challenge`,
`LeanPoo.Quint`, and external reasoning/lineage engines. -/
structure EvolutionProbe where
  label : String
  verdict : EvolutionVerdict
  payload : Json

/-- Construct an `EvolutionProbe` directly from an `EvolutionStep`. -/
def EvolutionProbe.ofStep (label : String) (step : EvolutionStep) : EvolutionProbe :=
  { label := label
    verdict := adjudicateEvolution step
    payload := step.toJson }

end LeanPoo.Evolution
