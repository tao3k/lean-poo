-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.JsonProto

/-!
  # Constructive Non-Vacuity & Specification Soundness (`LeanPoo.Verification.SpecSoundness`)

  Domain-agnostic kernel module defeating two pervasive failure modes of
  AI-assisted and human-authored formal verification (documented in late-2026
  systems verification research):

  1. **Vacuous Premise (`False → Q`)**: a mechanically checked proof passes
     the theorem prover and conformance tests while a precondition silently
     excludes reachable target inputs (e.g., an unsatisfiable or mismatched
     cardinality premise).
  2. **Tautological / Non-Discriminating Postcondition (`P → True`)**: a
     specification binds syntactically yet accepts arbitrary broken or
     defensive-fallback mutant implementations.

  This module provides:
  - **Layer 1 & 3 C4-Sealed Base Prototype** (`baseSpecSoundnessPrototype`):
    seals `requirePremiseWitness`, `requireMutantDiscrimination`,
    `requireHostParity`, and `forbidVacuousUniversal`, with `$min` floors
    (`minPremiseWitnesses ≥ 1`, `minMutantRefutations ≥ 1`) and `$appendOnly`
    `requiredWitnessClasses` / `hardInvariants`.
  - **Constructive Lean 4 Witness Algebra (`NonVacuityCertificate`)**:
    pairs a proved candidate (`∀ x, premise x → post x (candidate x)`) with an
    inhabited concrete input (`premise premiseWitness`) AND a mutant refutation
    (`¬ post premiseWitness (mutant premiseWitness)`), constructively proving
    that neither the premise is empty nor the postcondition is tautological.
  - **Fail-Closed JSON Evaluator (`evaluateSpecSoundnessE`)**: audits Layer-2
    JSON prototype extensions and target soundness claims against the C4-sealed
    floors and emits structured diagnostics whenever any surface fails.

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace LeanPoo.Verification

open Lean (Json)

def specSoundnessSchema : String := "leanpoo.spec-soundness-verdict.v1"

/-! ## 1. Layer 1 & 3: C4-Sealed Base Prototype -/

/-- Immutable Lean base prototype sealing the non-vacuity, mutant-refutation,
and host-parity invariants under C4 (`$sealed`, `$appendOnly`, `$min`).
Layer-2 JSON prototype extensions may monotonically raise witness floors or
append domain witness classes, but can never weaken these base guarantees. -/
def baseSpecSoundnessPrototype : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[
        .str "requirePremiseWitness",
        .str "requireMutantDiscrimination",
        .str "requireHostParity",
        .str "forbidVacuousUniversal" ]),
      ("$appendOnly", .arr #[
        .str "requiredWitnessClasses",
        .str "hardInvariants" ]),
      ("$min", Json.mkObj
        [ ("minPremiseWitnesses", .num 1),
          ("minMutantRefutations", .num 1) ]),
      ("requirePremiseWitness", .bool true),
      ("requireMutantDiscrimination", .bool true),
      ("requireHostParity", .bool true),
      ("forbidVacuousUniversal", .bool true),
      ("minPremiseWitnesses", .num 1),
      ("minMutantRefutations", .num 1),
      ("requiredWitnessClasses", .arr #[]),
      ("hardInvariants", .arr #[
        .str "premise-constructively-inhabited",
        .str "postcondition-refutes-concrete-mutant",
        .str "zero-host-differential-drift" ]) ]

/-- Monotonically compose Layer-2 JSON extensions onto
`baseSpecSoundnessPrototype` under C4 checked merge. Any attempt to weaken a
`$sealed` flag, lower `$min`, or replace `$appendOnly` lists fails closed. -/
def extendSpecSoundnessPrototypeE (extensions : List Json)
    (ctx : String := "spec-soundness") : Except String Json :=
  extensions.foldlM (fun acc ext => jsonCheckedMergeE acc ext ctx)
    baseSpecSoundnessPrototype

/-! ## 2. Constructive Kernel Non-Vacuity & Mutant-Discrimination Certificate -/

/-- Constructive proof certificate binding all three logical surfaces of a
specification:
- `premiseInhabited`: defeats vacuous universal quantification (`False → Q`).
- `candidateSound`: Surface A kernel soundness of the verified candidate.
- `mutantRefuted`: defeats tautological/rubber-stamp postconditions (`P → True`)
  by constructively refuting a concrete defective mutant on the inhabited input. -/
structure NonVacuityCertificate (Input Output : Type) where
  premise : Input → Prop
  postcondition : Input → Output → Prop
  candidate : Input → Output
  mutant : Input → Output
  premiseWitness : Input
  premiseInhabited : premise premiseWitness
  candidateSound : ∀ x, premise x → postcondition x (candidate x)
  mutantRefuted : ¬ postcondition premiseWitness (mutant premiseWitness)

/-- **Theorem 1 (Premise Inhabitance)**: a `NonVacuityCertificate` constructively
witnesses `∃ x, cert.premise x`. -/
theorem nonVacuityCertificate_premise_inhabited {I O : Type}
    (cert : NonVacuityCertificate I O) :
    ∃ x, cert.premise x :=
  ⟨cert.premiseWitness, cert.premiseInhabited⟩

/-- **Theorem 2 (Postcondition Non-Tautology)**: a `NonVacuityCertificate`
constructively witnesses an inhabited input and output rejected by
`cert.postcondition`. -/
theorem nonVacuityCertificate_not_tautological {I O : Type}
    (cert : NonVacuityCertificate I O) :
    ∃ x y, cert.premise x ∧ ¬ cert.postcondition x y :=
  ⟨cert.premiseWitness, cert.mutant cert.premiseWitness,
   cert.premiseInhabited, cert.mutantRefuted⟩

/-- **Theorem 3 (Candidate-Mutant Separation)**: on the inhabited witness input,
the verified candidate and the refuted mutant are provably behaviorally distinct. -/
theorem nonVacuityCertificate_candidate_ne_mutant {I O : Type}
    (cert : NonVacuityCertificate I O) :
    cert.candidate cert.premiseWitness ≠ cert.mutant cert.premiseWitness := by
  intro hEq
  have hOk : cert.postcondition cert.premiseWitness (cert.candidate cert.premiseWitness) :=
    cert.candidateSound cert.premiseWitness cert.premiseInhabited
  rw [hEq] at hOk
  exact cert.mutantRefuted hOk

/-- **Theorem 4 (Rules Out Empty Premise)**: no `NonVacuityCertificate` can exist
for the identically false premise `fun _ => False`. -/
theorem nonVacuityCertificate_rules_out_false_premise {I O : Type}
    (cert : NonVacuityCertificate I O) :
    cert.premise ≠ (fun _ => False) := by
  intro hFalse
  have hP := cert.premiseInhabited
  rw [hFalse] at hP
  exact hP

/-- **Theorem 5 (Rules Out Tautological Postcondition)**: no
`NonVacuityCertificate` can exist for the trivial postcondition `fun _ _ => True`. -/
theorem nonVacuityCertificate_rules_out_true_post {I O : Type}
    (cert : NonVacuityCertificate I O) :
    cert.postcondition ≠ (fun _ _ => True) := by
  intro hTrue
  have hNot := cert.mutantRefuted
  rw [hTrue] at hNot
  exact hNot trivial

/-! ## 3. Fail-Closed Executable Soundness Evaluator -/

structure SpecSoundnessThresholds where
  minPremiseWitnesses : Nat
  minMutantRefutations : Nat
  requiredWitnessClasses : List String
  deriving DecidableEq, Repr

structure SpecSoundnessClaim where
  targetId : String
  premiseWitnessCount : Nat
  uninhabitedPremises : List String
  mutantRefutationCount : Nat
  hostDifferentialMismatches : Nat
  providedWitnessClasses : List String
  deriving DecidableEq, Repr

inductive SpecSoundnessStatus where
  | admittedNonVacuous
  | rejectedVacuousPremise
  | rejectedTautologicalPostcondition
  | rejectedHostParityDrift
  | rejectedMissingWitnessClasses
  deriving DecidableEq, Repr

def SpecSoundnessStatus.tag : SpecSoundnessStatus → String
  | .admittedNonVacuous => "admitted-non-vacuous"
  | .rejectedVacuousPremise => "rejected-vacuous-premise"
  | .rejectedTautologicalPostcondition => "rejected-tautological-postcondition"
  | .rejectedHostParityDrift => "rejected-host-parity-drift"
  | .rejectedMissingWitnessClasses => "rejected-missing-witness-classes"

def SpecSoundnessStatus.isAdmitted : SpecSoundnessStatus → Bool
  | .admittedNonVacuous => true
  | _ => false

structure SpecSoundnessVerdict where
  targetId : String
  status : SpecSoundnessStatus
  missingWitnessClasses : List String
  uninhabitedPremises : List String
  minPremiseWitnesses : Nat
  minMutantRefutations : Nat
  deriving DecidableEq, Repr

def SpecSoundnessVerdict.isAdmitted (v : SpecSoundnessVerdict) : Bool :=
  v.status.isAdmitted

def SpecSoundnessVerdict.toJson (v : SpecSoundnessVerdict) : Json :=
  Json.mkObj
    [ ("schema", .str specSoundnessSchema),
      ("targetId", .str v.targetId),
      ("status", .str v.status.tag),
      ("admitted", .bool v.isAdmitted),
      ("missingWitnessClasses", .arr (v.missingWitnessClasses.map Json.str).toArray),
      ("uninhabitedPremises", .arr (v.uninhabitedPremises.map Json.str).toArray),
      ("minPremiseWitnesses", Lean.toJson v.minPremiseWitnesses),
      ("minMutantRefutations", Lean.toJson v.minMutantRefutations) ]

def missingWitnessClassesOf (required provided : List String) : List String :=
  required.filter fun cls => !provided.contains cls

/-- Pure fail-closed evaluator enforcing all four verification surfaces
(premise inhabitance, mutant discrimination, host differential parity, and
required domain witness classes). -/
def evaluateSpecSoundness (thresholds : SpecSoundnessThresholds)
    (claim : SpecSoundnessClaim) : SpecSoundnessVerdict :=
  let missing := missingWitnessClassesOf thresholds.requiredWitnessClasses claim.providedWitnessClasses
  if !claim.uninhabitedPremises.isEmpty || claim.premiseWitnessCount < thresholds.minPremiseWitnesses then
    { targetId := claim.targetId
      status := .rejectedVacuousPremise
      missingWitnessClasses := missing
      uninhabitedPremises := claim.uninhabitedPremises
      minPremiseWitnesses := thresholds.minPremiseWitnesses
      minMutantRefutations := thresholds.minMutantRefutations }
  else if claim.mutantRefutationCount < thresholds.minMutantRefutations then
    { targetId := claim.targetId
      status := .rejectedTautologicalPostcondition
      missingWitnessClasses := missing
      uninhabitedPremises := []
      minPremiseWitnesses := thresholds.minPremiseWitnesses
      minMutantRefutations := thresholds.minMutantRefutations }
  else if claim.hostDifferentialMismatches > 0 then
    { targetId := claim.targetId
      status := .rejectedHostParityDrift
      missingWitnessClasses := missing
      uninhabitedPremises := []
      minPremiseWitnesses := thresholds.minPremiseWitnesses
      minMutantRefutations := thresholds.minMutantRefutations }
  else if !missing.isEmpty then
    { targetId := claim.targetId
      status := .rejectedMissingWitnessClasses
      missingWitnessClasses := missing
      uninhabitedPremises := []
      minPremiseWitnesses := thresholds.minPremiseWitnesses
      minMutantRefutations := thresholds.minMutantRefutations }
  else
    { targetId := claim.targetId
      status := .admittedNonVacuous
      missingWitnessClasses := []
      uninhabitedPremises := []
      minPremiseWitnesses := thresholds.minPremiseWitnesses
      minMutantRefutations := thresholds.minMutantRefutations }

/-! ## 4. Fail-Closed JSON Decoding & End-to-End Evaluator -/

private def ssReqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjValAs? String k with
  | .ok s => .ok s
  | .error e => .error s!"{ctx}: missing or non-string field '{k}': {e}"

private def ssReqNatE (j : Json) (k ctx : String) : Except String Nat :=
  match j.getObjValAs? Nat k with
  | .ok n => .ok n
  | .error e => .error s!"{ctx}: missing or non-nat field '{k}': {e}"

private def ssOptStrListE (j : Json) (k ctx : String) : Except String (List String) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"{ctx}: field '{k}' must be string array: {e}"

def decodeSpecSoundnessClaimE (j : Json) (ctx : String) :
    Except String SpecSoundnessClaim := do
  let targetId ← ssReqStrE j "targetId" ctx
  let premiseWitnessCount ← ssReqNatE j "premiseWitnessCount" ctx
  let uninhabitedPremises ← ssOptStrListE j "uninhabitedPremises" ctx
  let mutantRefutationCount ← ssReqNatE j "mutantRefutationCount" ctx
  let hostDifferentialMismatches ← ssReqNatE j "hostDifferentialMismatches" ctx
  let providedWitnessClasses ← ssOptStrListE j "providedWitnessClasses" ctx
  .ok { targetId, premiseWitnessCount, uninhabitedPremises,
        mutantRefutationCount, hostDifferentialMismatches,
        providedWitnessClasses }

/-- End-to-end C4-checked specification-soundness evaluation:
1. Composes `extensions` onto `baseSpecSoundnessPrototype` via C4 checked merge.
2. Extracts non-weakened witness floors and `$appendOnly` witness classes.
3. Decodes `claimJson` strictly and returns a fail-closed `SpecSoundnessVerdict`. -/
def evaluateSpecSoundnessE (extensions : List Json) (claimJson : Json)
    (ctx : String := "spec-soundness") : Except String SpecSoundnessVerdict := do
  let merged ← extendSpecSoundnessPrototypeE extensions ctx
  let minPrem ← ssReqNatE merged "minPremiseWitnesses" ctx
  let minMut ← ssReqNatE merged "minMutantRefutations" ctx
  let reqCls ← ssOptStrListE merged "requiredWitnessClasses" ctx
  let claim ← decodeSpecSoundnessClaimE claimJson s!"{ctx}.claim"
  let thresholds : SpecSoundnessThresholds :=
    { minPremiseWitnesses := minPrem
      minMutantRefutations := minMut
      requiredWitnessClasses := reqCls }
  .ok (evaluateSpecSoundness thresholds claim)

/-! ## 5. Constructive Soundness Theorems for `evaluateSpecSoundness` -/

/-- **Theorem 6 (Vacuous Premise Rejection)**: any claim reporting an
uninhabited premise or fewer premise witnesses than required ALWAYS fails
closed as `.rejectedVacuousPremise`. -/
theorem evaluateSpecSoundness_rejects_vacuous_premise
    (t : SpecSoundnessThresholds) (c : SpecSoundnessClaim)
    (hVac : c.uninhabitedPremises.isEmpty = false ∨ c.premiseWitnessCount < t.minPremiseWitnesses) :
    let v := evaluateSpecSoundness t c
    v.status = .rejectedVacuousPremise ∧ v.isAdmitted = false := by
  dsimp only [evaluateSpecSoundness]
  have hCond : (!c.uninhabitedPremises.isEmpty || decide (c.premiseWitnessCount < t.minPremiseWitnesses)) = true := by
    cases hVac with
    | inl hU => simp [hU]
    | inr hLt => simp [hLt]
  simp only [hCond, ↓reduceIte, SpecSoundnessVerdict.isAdmitted, SpecSoundnessStatus.isAdmitted, and_self]

/-- **Theorem 7 (Tautological Postcondition Rejection)**: any claim with
inhabited premises but fewer mutant refutations than required ALWAYS fails
closed as `.rejectedTautologicalPostcondition`. -/
theorem evaluateSpecSoundness_rejects_tautological_post
    (t : SpecSoundnessThresholds) (c : SpecSoundnessClaim)
    (hInh : c.uninhabitedPremises.isEmpty = true)
    (hPrem : ¬ (c.premiseWitnessCount < t.minPremiseWitnesses))
    (hNoMut : c.mutantRefutationCount < t.minMutantRefutations) :
    let v := evaluateSpecSoundness t c
    v.status = .rejectedTautologicalPostcondition ∧ v.isAdmitted = false := by
  dsimp only [evaluateSpecSoundness]
  have hCond1 : (!c.uninhabitedPremises.isEmpty || decide (c.premiseWitnessCount < t.minPremiseWitnesses)) = false := by
    simp [hInh, hPrem]
  simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hNoMut,
             SpecSoundnessVerdict.isAdmitted, SpecSoundnessStatus.isAdmitted, and_self]

/-- **Theorem 8 (Host Parity Drift Rejection)**: any claim with non-zero host
differential mismatches ALWAYS fails closed as `.rejectedHostParityDrift` once
premise and mutant floors pass. -/
theorem evaluateSpecSoundness_rejects_host_drift
    (t : SpecSoundnessThresholds) (c : SpecSoundnessClaim)
    (hInh : c.uninhabitedPremises.isEmpty = true)
    (hPrem : ¬ (c.premiseWitnessCount < t.minPremiseWitnesses))
    (hMut : ¬ (c.mutantRefutationCount < t.minMutantRefutations))
    (hDrift : c.hostDifferentialMismatches > 0) :
    let v := evaluateSpecSoundness t c
    v.status = .rejectedHostParityDrift ∧ v.isAdmitted = false := by
  dsimp only [evaluateSpecSoundness]
  have hCond1 : (!c.uninhabitedPremises.isEmpty || decide (c.premiseWitnessCount < t.minPremiseWitnesses)) = false := by
    simp [hInh, hPrem]
  simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hMut, hDrift,
             SpecSoundnessVerdict.isAdmitted, SpecSoundnessStatus.isAdmitted, and_self]

/-- **Theorem 9 (Admitted Soundness Guarantee)**: whenever
`evaluateSpecSoundness` returns `.admittedNonVacuous`, the claim provably has
zero uninhabited premises, meets both witness floors, has zero host
differential drift, and covers EVERY required witness class. -/
theorem evaluateSpecSoundness_admitted_sound
    (t : SpecSoundnessThresholds) (c : SpecSoundnessClaim)
    (hAdm : (evaluateSpecSoundness t c).status = .admittedNonVacuous) :
    c.uninhabitedPremises = [] ∧
    t.minPremiseWitnesses ≤ c.premiseWitnessCount ∧
    t.minMutantRefutations ≤ c.mutantRefutationCount ∧
    c.hostDifferentialMismatches = 0 ∧
    ∀ cls ∈ t.requiredWitnessClasses, c.providedWitnessClasses.contains cls = true := by
  dsimp only [evaluateSpecSoundness] at hAdm
  split at hAdm
  · cases hAdm
  · next hPremOk =>
    split at hAdm
    · cases hAdm
    · next hMutOk =>
      split at hAdm
      · cases hAdm
      · next hDriftOk =>
        split at hAdm
        · cases hAdm
        · next hMissOk =>
          have hUninhEmpty : c.uninhabitedPremises.isEmpty = true := by
            cases hE : c.uninhabitedPremises.isEmpty
            · exfalso; apply hPremOk; simp [hE]
            · rfl
          have hPremGe : t.minPremiseWitnesses ≤ c.premiseWitnessCount :=
            Nat.le_of_not_lt fun hLt => hPremOk (by simp [hLt])
          have hDriftZero : c.hostDifferentialMismatches = 0 := by
            cases hN : c.hostDifferentialMismatches
            · rfl
            · exact False.elim (hDriftOk (by simp [hN]))
          refine ⟨List.isEmpty_iff.mp hUninhEmpty, hPremGe, Nat.le_of_not_lt hMutOk,
                  hDriftZero, ?_⟩
          intro cls hMem
          have hMissEmpty : (missingWitnessClassesOf t.requiredWitnessClasses c.providedWitnessClasses).isEmpty = true := by
            cases hM : (missingWitnessClassesOf t.requiredWitnessClasses c.providedWitnessClasses).isEmpty
            · exfalso; apply hMissOk; simp [hM]
            · rfl
          have hNil : missingWitnessClassesOf t.requiredWitnessClasses c.providedWitnessClasses = [] :=
            List.isEmpty_iff.mp hMissEmpty
          cases hC : c.providedWitnessClasses.contains cls
          · exfalso
            have hIn : cls ∈ missingWitnessClassesOf t.requiredWitnessClasses c.providedWitnessClasses := by
              unfold missingWitnessClassesOf
              exact List.mem_filter.mpr ⟨hMem, by rw [hC]; rfl⟩
            rw [hNil] at hIn
            cases hIn
          · rfl

end LeanPoo.Verification
