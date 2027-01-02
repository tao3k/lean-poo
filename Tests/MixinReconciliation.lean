-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.BaseContract
import LeanPoo.Evolution.MixinReconciliation
import LeanPoo.FFI.MixinReconciliationExports

/-!
  # Tests for Unified `BaseContract`, Declarative Reasoning Agenda Reflection,
    and Parallel-Branch Monotonic Mixin Reconciliation (`Tests.MixinReconciliation`)
-/

namespace LeanPoo.Tests.MixinReconciliation

open Lean (Json)
open LeanPoo.Verification
open LeanPoo.Evolution
open LeanPoo.FFI

private def baseAJson : Json :=
  Json.mkObj
    [ ("baseId", .str "base-stream"),
      ("description", .str "60-70% reusable streaming boundary backbone."),
      ("prototype", Json.mkObj
        [ ("$sealed", .arr #[.str "strictFraming"]),
          ("$appendOnly", .arr #[.str "activeInvariants"]),
          ("$min", Json.mkObj [("minScalePoints", .num 2)]),
          ("strictFraming", .bool true),
          ("minScalePoints", .num 2),
          ("activeInvariants+", .arr #[.str "fail-closed-framing"]) ]) ]

private def baseBJson : Json :=
  Json.mkObj
    [ ("baseId", .str "base-isolation"),
      ("description", .str "60-70% reusable multi-tenant isolation backbone."),
      ("prototype", Json.mkObj
        [ ("$sealed", .arr #[.str "boundsTrapped"]),
          ("$appendOnly", .arr #[.str "activeInvariants"]),
          ("$min", Json.mkObj [("minScalePoints", .num 2)]),
          ("boundsTrapped", .bool true),
          ("minScalePoints", .num 2),
          ("activeInvariants+", .arr #[.str "zero-escape-bounds"]) ]) ]

private def capExtJson : Json :=
  Json.mkObj
    [ ("requiredSlots+", .arr #[.str "engine", .str "checker"]),
      ("slotSpecs", Json.mkObj
        [ ("engine", Json.mkObj
            [ ("whenToUse", .str "Enable external reasoning engine for multi-branch evolution."),
              ("mandatoryTriggers", .arr #[.str "adaptive-evolution"]),
              ("requiredObligations", .arr #[.str "kernelDigest"]),
              ("entrypoints", .arr #[.str "LeanPoo.Evolution.MixinReconciliation"]),
              ("minimalTemplate", Json.mkObj
                [ ("mode", .str "enabled"),
                  ("rationale", .str "<why reasoning engine is required>"),
                  ("targetHazards", .arr #[.str "<hazard>"]),
                  ("providedObligations", .arr #[.str "kernelDigest"]) ]),
              ("hardChecksEnforced", .arr #[.str "no-omitted-slot", .str "no-bare-boolean-escape"]) ]),
          ("checker", Json.mkObj
            [ ("whenToUse", .str "Enable bounded model checker for mutable protocol transitions."),
              ("mandatoryTriggers", .arr #[.str "mutable-state"]),
              ("requiredObligations", .arr #[.str "stateInvariant"]),
              ("entrypoints", .arr #[.str "LeanPoo.Quint.Bridge"]),
              ("minimalTemplate", Json.mkObj
                [ ("mode", .str "enabled"),
                  ("rationale", .str "<why bounded checker is required>"),
                  ("targetHazards", .arr #[.str "<hazard>"]),
                  ("providedObligations", .arr #[.str "stateInvariant"]) ]),
              ("hardChecksEnforced", .arr #[.str "no-omitted-slot", .str "no-bare-boolean-escape"]) ]) ]) ]

private def mixinEqJson : Json :=
  Json.mkObj
    [ ("mixinId", .str "mixin-equivariance"),
      ("description", .str "Chunk-split equivariance contract."),
      ("whenToAdopt", .str "Adopt for incremental streaming parsers."),
      ("reasoningPrompts", .arr #[.str "Does 1-byte vs 7-byte splitting change acceptance?"]),
      ("mandatoryTriggers", .arr #[.str "incremental-stream"]),
      ("requiredSlots", .arr #[.str "splitIso", .str "equivarianceProof"]),
      ("guideTemplate", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "<why split equivariance applies>"),
          ("boundSlots", Json.mkObj [("splitIso", .str "<iso>"), ("equivarianceProof", .str "<thm>")]) ]),
      ("prototype", Json.mkObj [("activeInvariants+", .arr #[.str "split-equivariance"])]) ]

private def mixinNiJson : Json :=
  Json.mkObj
    [ ("mixinId", .str "mixin-isolation"),
      ("description", .str "2-safety cross-principal isolation contract."),
      ("whenToAdopt", .str "Adopt when multiple tenants share an execution boundary."),
      ("reasoningPrompts", .arr #[.str "Can tenant A leak or poison tenant B?"]),
      ("mandatoryTriggers", .arr #[.str "multi-tenant"]),
      ("requiredSlots", .arr #[.str "lowEq", .str "niProof"]),
      ("guideTemplate", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "<why isolation applies>"),
          ("boundSlots", Json.mkObj [("lowEq", .str "<eq>"), ("niProof", .str "<thm>")]) ]),
      ("prototype", Json.mkObj [("activeInvariants+", .arr #[.str "two-safety-isolation"])]) ]

private def validClaim : Json :=
  Json.mkObj
    [ ("targetId", .str "parallel-target"),
      ("premiseWitnessCount", .num 3),
      ("uninhabitedPremises", .arr #[]),
      ("mutantRefutationCount", .num 3),
      ("hostDifferentialMismatches", .num 0),
      ("providedWitnessClasses", .arr #[]) ]

private def capLeftDec : Json :=
  Json.mkObj
    [ ("engine", Json.mkObj
        [ ("mode", .str "enabled"),
          ("rationale", .str "Multi-branch reasoning evolution requires engine supervision."),
          ("targetHazards", .arr #[.str "branch-regression"]),
          ("providedObligations", .arr #[.str "kernelDigest"]) ]) ]

private def capRightDec : Json :=
  Json.mkObj
    [ ("checker", Json.mkObj
        [ ("mode", .str "enabled"),
          ("rationale", .str "Mutable framing and isolation states require bounded checking."),
          ("targetHazards", .arr #[.str "interleaving-desync"]),
          ("providedObligations", .arr #[.str "stateInvariant"]) ]) ]

private def capBothDec : Json :=
  Json.mkObj
    [ ("engine", (capLeftDec.getObjVal? "engine").toOption.getD .null),
      ("checker", (capRightDec.getObjVal? "checker").toOption.getD .null) ]

private def mixLeftDec : Json :=
  Json.mkObj
    [ ("mixin-equivariance", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "Streaming parser requires 1-byte/7-byte chunk split equivariance."),
          ("boundSlots", Json.mkObj [("splitIso", .str "rechunk"), ("equivarianceProof", .str "thm_eq")]) ]) ]

private def mixRightDec : Json :=
  Json.mkObj
    [ ("mixin-isolation", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "Shared tenant boundary requires 2-safety non-interference."),
          ("boundSlots", Json.mkObj [("lowEq", .str "pubView"), ("niProof", .str "thm_ni")]) ]) ]

def runChecks : IO Unit := do
  let bA ← IO.ofExcept (decodeBasePrototypeSpecE baseAJson "test.bA")
  let bB ← IO.ofExcept (decodeBasePrototypeSpecE baseBJson "test.bB")
  let mEq ← IO.ofExcept (decodeMixinSlotSpecE mixinEqJson "test.mEq")
  let mNi ← IO.ofExcept (decodeMixinSlotSpecE mixinNiJson "test.mNi")
  let bases := [bA, bB]
  let mixins := [mEq, mNi]

  -- 1. Declarative Reasoning Agenda Reflection (surfaces BOTH capability slots + triggered/optional mixins)
  let agenda ← IO.ofExcept (reflectReasoningAgendaE [capExtJson] bases mixins
    ["adaptive-evolution", "incremental-stream"] "test.agenda")
  if agenda.capabilitySlots.length != 2 then
    throw <| IO.userError "expected 2 reflected capability slots"
  if agenda.triggeredMixins.map (·.mixinId) != ["mixin-equivariance"] then
    throw <| IO.userError "expected mixin-equivariance triggered"
  if agenda.optionalMixins.map (·.mixinId) != ["mixin-isolation"] then
    throw <| IO.userError "expected mixin-isolation optional"

  -- 2. BaseContract blocks capability escape (omitting 'checker') even if mixins & soundness pass
  let bcEscape ← IO.ofExcept (evaluateBaseContractE bases mixins
    { projectId := "escape-test"
      capabilityExtensions := [capExtJson]
      capabilityDecisions := capLeftDec
      selectedBases := ["base-stream"]
      observedTriggers := ["adaptive-evolution", "mutable-state", "incremental-stream"]
      mixinDecisions := mixLeftDec
      soundnessClaim := validClaim } "test.bc.escape")
  if bcEscape.status != .rejectedCapabilityEscape || bcEscape.isAdmitted || bcEscape.capabilityGuides.isEmpty then
    throw <| IO.userError s!"expected BaseContract capability escape rejection, got {bcEscape.toJson.compress}"

  -- 3. Evolve Branch A (Gen 0 -> Gen 1: base-stream + mixin-equivariance)
  let st0 : MixinGenerationState := { generation := 0, inheritedBases := [], adoptedMixins := [], mergedPrototype := Json.mkObj [] }
  let (vA, stA) ← IO.ofExcept (stepGuidedMixinEvolutionE st0 bases mixins
    { projectId := "parallel-target"
      capabilityExtensions := [capExtJson]
      capabilityDecisions := capBothDec
      selectedBases := ["base-stream"]
      observedTriggers := ["adaptive-evolution", "mutable-state", "incremental-stream"]
      verifiedTheorems := []
      mixinDecisions := mixLeftDec
      specialization := Json.mkObj [("activeInvariants+", .arr #[.str "branch-a-spec"])]
      soundnessExtensions := []
      soundnessClaim := validClaim } "test.branchA")
  if !vA.isCommitted || stA.generation != 1 then
    throw <| IO.userError "expected Branch A commit at Gen 1"

  -- 4. Evolve Branch B (Gen 0 -> Gen 1: base-isolation + mixin-isolation)
  let (vB, stB) ← IO.ofExcept (stepGuidedMixinEvolutionE st0 bases mixins
    { projectId := "parallel-target"
      capabilityExtensions := [capExtJson]
      capabilityDecisions := capBothDec
      selectedBases := ["base-isolation"]
      observedTriggers := ["adaptive-evolution", "mutable-state", "multi-tenant"]
      verifiedTheorems := []
      mixinDecisions := mixRightDec
      specialization := Json.mkObj [("activeInvariants+", .arr #[.str "branch-b-spec"])]
      soundnessExtensions := []
      soundnessClaim := validClaim } "test.branchB")
  if !vB.isCommitted || stB.generation != 1 then
    throw <| IO.userError "expected Branch B commit at Gen 1"

  -- 5. Reconcile Branch A + Branch B -> Gen 2 preserving BOTH bases, BOTH mixins, and BaseContract
  let (vM, stM) ← IO.ofExcept (reconcileMixinGenerationsE stA stB bases mixins
    { projectId := "parallel-target"
      capabilityExtensions := [capExtJson]
      leftCapabilityDecisions := capLeftDec
      rightCapabilityDecisions := capRightDec
      observedTriggers := ["adaptive-evolution", "mutable-state", "incremental-stream", "multi-tenant"]
      leftMixinDecisions := mixLeftDec
      rightMixinDecisions := mixRightDec
      mergedSpecialization := Json.mkObj [("activeInvariants+", .arr #[.str "branch-a-spec", .str "branch-b-spec"])]
      soundnessClaim := validClaim } "test.reconcile")
  if !vM.isCommitted || stM.generation != 2 ||
     !stM.inheritedBases.contains "base-stream" || !stM.inheritedBases.contains "base-isolation" ||
     !stM.adoptedMixins.contains "mixin-equivariance" || !stM.adoptedMixins.contains "mixin-isolation" then
    throw <| IO.userError s!"expected Gen 2 merged commit preserving both branches, got {vM.toJson.compress}"

  -- 6. Conflicting slot binding across parallel branches MUST fail closed
  let conflictRight := Json.mkObj
    [ ("mixin-equivariance", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "Conflicting binding for the same mixin slot."),
          ("boundSlots", Json.mkObj [("splitIso", .str "differentIso"), ("equivarianceProof", .str "thm_other")]) ]) ]
  match reconcileMixinGenerationsE stA stB bases mixins
    { projectId := "parallel-target"
      capabilityExtensions := [capExtJson]
      leftCapabilityDecisions := capLeftDec
      rightCapabilityDecisions := capRightDec
      observedTriggers := ["adaptive-evolution", "mutable-state", "incremental-stream", "multi-tenant"]
      leftMixinDecisions := mixLeftDec
      rightMixinDecisions := conflictRight
      mergedSpecialization := Json.mkObj [("activeInvariants+", .arr #[.str "branch-a-spec", .str "branch-b-spec"])]
      soundnessClaim := validClaim } "test.conflict" with
  | .ok _ => throw <| IO.userError "expected conflicting parallel branch mixin binding to fail closed"
  | .error _ => pure ()

  -- 7. FFI round-trips (30th reflect_agenda & 31st reconcile_mixins)
  let agendaFfi := exportEvolutionReflectAgenda
    (Json.mkObj
      [ ("capabilityExtensions", .arr #[capExtJson]),
        ("baseCatalog", .arr #[baseAJson, baseBJson]),
        ("mixinCatalog", .arr #[mixinEqJson, mixinNiJson]),
        ("observedTriggers", .arr #[.str "adaptive-evolution", .str "incremental-stream"]) ]).compress
  let agendaParsed ← IO.ofExcept (Json.parse agendaFfi)
  if (agendaParsed.getObjValAs? Bool "ok").toOption != some true then
    throw <| IO.userError s!"30th FFI reflect_agenda failed: {agendaFfi}"

  let recFfi := exportEvolutionReconcileMixins
    (Json.mkObj
      [ ("left", Json.mkObj
          [ ("generation", .num 1),
            ("inheritedBases", .arr #[.str "base-stream"]),
            ("adoptedMixins", .arr #[.str "mixin-equivariance"]),
            ("mergedPrototype", stA.mergedPrototype) ]),
        ("right", Json.mkObj
          [ ("generation", .num 1),
            ("inheritedBases", .arr #[.str "base-isolation"]),
            ("adoptedMixins", .arr #[.str "mixin-isolation"]),
            ("mergedPrototype", stB.mergedPrototype) ]),
        ("baseCatalog", .arr #[baseAJson, baseBJson]),
        ("mixinCatalog", .arr #[mixinEqJson, mixinNiJson]),
        ("proposal", Json.mkObj
          [ ("projectId", .str "parallel-target"),
            ("capabilityExtensions", .arr #[capExtJson]),
            ("leftCapabilityDecisions", capLeftDec),
            ("rightCapabilityDecisions", capRightDec),
            ("observedTriggers", .arr #[.str "adaptive-evolution", .str "mutable-state", .str "incremental-stream", .str "multi-tenant"]),
            ("leftMixinDecisions", mixLeftDec),
            ("rightMixinDecisions", mixRightDec),
            ("mergedSpecialization", Json.mkObj [("activeInvariants+", .arr #[.str "branch-a-spec", .str "branch-b-spec"])]),
            ("soundnessExtensions", .arr #[]),
            ("soundnessClaim", validClaim) ]) ]).compress
  let recParsed ← IO.ofExcept (Json.parse recFfi)
  if (recParsed.getObjValAs? Bool "ok").toOption != some true ||
     (recParsed.getObjValAs? Bool "committed").toOption != some true then
    throw <| IO.userError s!"31st FFI reconcile_mixins failed: {recFfi}"

  IO.println "MIXIN_RECONCILIATION_TESTS_OK"

#print axioms classifyBaseContract_rejects_capability_escape
#print axioms classifyBaseContract_admitted_sound
#print axioms classifyGuidedEvolutionWithCap_rejects_capability_escape
#print axioms classifyReconciliation_rejects_capability_escape
#print axioms classifyReconciliation_rejects_vacuous_merge
#print axioms classifyReconciliation_preserves_both_branches

end LeanPoo.Tests.MixinReconciliation

def main : IO Unit := LeanPoo.Tests.MixinReconciliation.runChecks
