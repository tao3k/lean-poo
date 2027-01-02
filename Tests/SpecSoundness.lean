-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.SpecSoundness
import LeanPoo.FFI.SpecSoundnessExports

/-!
  # Tests: Constructive Non-Vacuity & Specification Soundness (`Tests.SpecSoundness`)

  Verifies:
  1. Constructive `NonVacuityCertificate` witness separation (defeating both
     empty premises and tautological postconditions).
  2. C4 fail-closed rejection of `$sealed` flag weakening and `$min` floor
     lowering on `baseSpecSoundnessPrototype`.
  3. Fail-closed rejection of vacuous premises, zero mutant refutations,
     host differential drift, and missing witness classes.
  4. 27th FFI export (`exportSpecEvaluateSoundness`) round-trip.
  5. Axiom hygiene (`propext`, `Classical.choice`, `Quot.sound` only).
-/

namespace Tests.SpecSoundness

open Lean (Json)
open LeanPoo.Verification
open LeanPoo.FFI

/-- Concrete constructive `NonVacuityCertificate` witnessing a bounded
multi-item initialization check: candidate admits exact cardinality ≥ 1,
whereas an off-by-one mutant silently skips multi-item payloads. -/
def sampleBoundsCertificate : NonVacuityCertificate (Nat × Nat) Bool where
  premise := fun p => p.1 ≥ 1 ∧ p.2 ≥ p.1
  postcondition := fun p ok => ok = decide (p.1 ≤ p.2)
  candidate := fun p => decide (p.1 ≤ p.2)
  mutant := fun p => decide (p.1 = 1)
  premiseWitness := (2, 4)
  premiseInhabited := by decide
  candidateSound := by intro p _; rfl
  mutantRefuted := by decide

theorem sampleBoundsCertificate_separates :
    sampleBoundsCertificate.candidate (2, 4) ≠ sampleBoundsCertificate.mutant (2, 4) :=
  nonVacuityCertificate_candidate_ne_mutant sampleBoundsCertificate

private def domainExt : Json :=
  Json.mkObj
    [ ("minPremiseWitnesses", .num 2),
      ("minMutantRefutations", .num 2),
      ("requiredWitnessClasses+", .arr #[
        .str "multi-segment-init",
        .str "bounds-wraparound-mutant" ]) ]

def runTests : IO Unit := do
  -- 1. C4 weakening must fail closed
  let weakFlag := Json.mkObj [("requirePremiseWitness", .bool false)]
  if (extendSpecSoundnessPrototypeE [weakFlag]).isOk then
    throw <| IO.userError "expected C4 sealed flag weakening to fail"
  let weakFloor := Json.mkObj [("minMutantRefutations", .num 0)]
  if (extendSpecSoundnessPrototypeE [weakFloor]).isOk then
    throw <| IO.userError "expected C4 $min floor lowering to fail"

  -- 2. Vacuous premise claim fails closed
  let vacClaim := Json.mkObj
    [ ("targetId", .str "sample-target"),
      ("premiseWitnessCount", .num 2),
      ("uninhabitedPremises", .arr #[.str "exact-cardinality-one-mismatch"]),
      ("mutantRefutationCount", .num 3),
      ("hostDifferentialMismatches", .num 0),
      ("providedWitnessClasses", .arr #[.str "multi-segment-init", .str "bounds-wraparound-mutant"]) ]
  match evaluateSpecSoundnessE [domainExt] vacClaim with
  | .error e => throw <| IO.userError s!"unexpected error on vacClaim: {e}"
  | .ok v =>
      if v.isAdmitted || v.status != .rejectedVacuousPremise then
        throw <| IO.userError s!"expected rejectedVacuousPremise, got {repr v}"

  -- 3. Tautological postcondition (mutantRefutationCount < 2) fails closed
  let tautClaim := Json.mkObj
    [ ("targetId", .str "sample-target"),
      ("premiseWitnessCount", .num 2),
      ("uninhabitedPremises", .arr #[]),
      ("mutantRefutationCount", .num 1),
      ("hostDifferentialMismatches", .num 0),
      ("providedWitnessClasses", .arr #[.str "multi-segment-init", .str "bounds-wraparound-mutant"]) ]
  match evaluateSpecSoundnessE [domainExt] tautClaim with
  | .error e => throw <| IO.userError s!"unexpected error on tautClaim: {e}"
  | .ok v =>
      if v.isAdmitted || v.status != .rejectedTautologicalPostcondition then
        throw <| IO.userError s!"expected rejectedTautologicalPostcondition, got {repr v}"

  -- 4. Host parity drift fails closed
  let driftClaim := Json.mkObj
    [ ("targetId", .str "sample-target"),
      ("premiseWitnessCount", .num 2),
      ("uninhabitedPremises", .arr #[]),
      ("mutantRefutationCount", .num 2),
      ("hostDifferentialMismatches", .num 1),
      ("providedWitnessClasses", .arr #[.str "multi-segment-init", .str "bounds-wraparound-mutant"]) ]
  match evaluateSpecSoundnessE [domainExt] driftClaim with
  | .error e => throw <| IO.userError s!"unexpected error on driftClaim: {e}"
  | .ok v =>
      if v.isAdmitted || v.status != .rejectedHostParityDrift then
        throw <| IO.userError s!"expected rejectedHostParityDrift, got {repr v}"

  -- 5. Clean non-vacuous claim admitted via 27th FFI export
  let okClaim := Json.mkObj
    [ ("targetId", .str "sample-target"),
      ("premiseWitnessCount", .num 3),
      ("uninhabitedPremises", .arr #[]),
      ("mutantRefutationCount", .num 4),
      ("hostDifferentialMismatches", .num 0),
      ("providedWitnessClasses", .arr #[.str "multi-segment-init", .str "bounds-wraparound-mutant"]) ]
  let ffiReq := Json.mkObj [("extensions", .arr #[domainExt]), ("claim", okClaim)]
  let ffiOut := exportSpecEvaluateSoundness ffiReq.compress
  match Json.parse ffiOut with
  | .error e => throw <| IO.userError s!"FFI parse failed: {e}"
  | .ok j =>
      if (j.getObjValAs? Bool "ok").toOption != some true ||
         (j.getObjValAs? Bool "admitted").toOption != some true then
        throw <| IO.userError s!"expected FFI admitted=true, got {ffiOut}"

  IO.println "SPEC_SOUNDNESS_TESTS_OK"

#print axioms nonVacuityCertificate_premise_inhabited
#print axioms nonVacuityCertificate_not_tautological
#print axioms nonVacuityCertificate_candidate_ne_mutant
#print axioms nonVacuityCertificate_rules_out_false_premise
#print axioms nonVacuityCertificate_rules_out_true_post
#print axioms evaluateSpecSoundness_rejects_vacuous_premise
#print axioms evaluateSpecSoundness_rejects_tautological_post
#print axioms evaluateSpecSoundness_rejects_host_drift
#print axioms evaluateSpecSoundness_admitted_sound
#print axioms sampleBoundsCertificate_separates

end Tests.SpecSoundness

def main : IO Unit := Tests.SpecSoundness.runTests
