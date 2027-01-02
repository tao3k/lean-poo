-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.AdaptiveSpecialization
import LeanPoo.FFI.AdaptiveSpecializationExports

/-!
  # Tests for `BaseContractSelf` Anti-Override, Project-Adaptive Specialization
    Coverage (`evaluateAdaptiveScopeE`), & Cross-Generation Proof-Repair Impact
    Analysis (`diffMixinObligations` + 32nd FFI) (`Tests.AdaptiveSpecialization`)
-/

namespace Tests.AdaptiveSpecialization

open Lean (Json)
open LeanPoo.Verification
open LeanPoo.Evolution
open LeanPoo.FFI

private def builtInCapExt : Json :=
  Json.mkObj
    [ ("requiredSlots+", .arr #[.str "engine", .str "checker"]),
      ("slotSpecs", Json.mkObj
        [ ("engine", Json.mkObj
            [ ("whenToUse", .str "Enable reasoning engine on adaptive overlay evolution."),
              ("mandatoryTriggers", .arr #[.str "adaptive-evolution"]),
              ("requiredObligations", .arr #[.str "kernelDigest"]),
              ("entrypoints", .arr #[.str "LeanPoo.Evolution"]),
              ("minimalTemplate", Json.mkObj
                [ ("mode", .str "enabled"),
                  ("rationale", .str "<why engine is needed>"),
                  ("targetHazards", .arr #[.str "<hazard>"]),
                  ("providedObligations", .arr #[.str "kernelDigest"]) ]),
              ("hardChecksEnforced", .arr #[.str "no-omitted-slot"]) ]),
          ("checker", Json.mkObj
            [ ("whenToUse", .str "Enable bounded checker on stateful protocols."),
              ("mandatoryTriggers", .arr #[.str "stateful-protocol"]),
              ("requiredObligations", .arr #[.str "stateInvariant"]),
              ("entrypoints", .arr #[.str "LeanPoo.Quint.Bridge"]),
              ("minimalTemplate", Json.mkObj
                [ ("mode", .str "enabled"),
                  ("rationale", .str "<why checker is needed>"),
                  ("targetHazards", .arr #[.str "<hazard>"]),
                  ("providedObligations", .arr #[.str "stateInvariant"]) ]),
              ("hardChecksEnforced", .arr #[.str "no-omitted-slot"]) ]) ]) ]

private def builtInCapDecs : Json :=
  Json.mkObj
    [ ("engine", Json.mkObj
        [ ("mode", .str "enabled"),
          ("rationale", .str "Adaptive evolution requires external engine supervision."),
          ("targetHazards", .arr #[.str "floor-weakening"]),
          ("providedObligations", .arr #[.str "kernelDigest"]) ]),
      ("checker", Json.mkObj
        [ ("mode", .str "enabled"),
          ("rationale", .str "Stateful transitions require bounded state exploration."),
          ("targetHazards", .arr #[.str "interleaving-bug"]),
          ("providedObligations", .arr #[.str "stateInvariant"]) ]) ]

private def baseAJson : Json :=
  Json.mkObj
    [ ("baseId", .str "base-alpha"),
      ("description", .str "Reusable alpha architectural backbone."),
      ("prototype", Json.mkObj
        [ ("$sealed", .arr #[.str "atomicCommit"]),
          ("atomicCommit", .bool true),
          ("activeInvariants+", .arr #[.str "alpha-safety"]) ]) ]

private def mixinNiJson : Json :=
  Json.mkObj
    [ ("mixinId", .str "mixin-non-interference"),
      ("description", .str "2-safety relational isolation across distinct principals."),
      ("whenToAdopt", .str "Adopt when multi-principal isolation trigger fires."),
      ("mandatoryTriggers", .arr #[.str "multi-principal"]),
      ("reasoningPrompts", .arr #[.str "Identify the exact low-equivalence projection."]),
      ("requiredSlots", .arr #[.str "lowEquivalence", .str "isolationTheorem"]),
      ("guideTemplate", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "<why 2-safety isolation is required>"),
          ("boundSlots", Json.mkObj [("lowEquivalence", .str "<proj>"), ("isolationTheorem", .str "<thm>")]) ]),
      ("prototype", Json.mkObj
        [ ("$sealed", .arr #[.str "nonInterferenceChecked"]),
          ("nonInterferenceChecked", .bool true),
          ("activeInvariants+", .arr #[.str "2-safety-isolation"]) ]) ]

private def validClaim : Json :=
  Json.mkObj
    [ ("targetId", .str "bespoke-project"),
      ("premiseWitnessCount", .num 3),
      ("uninhabitedPremises", .arr #[]),
      ("mutantRefutationCount", .num 3),
      ("hostDifferentialMismatches", .num 0),
      ("providedWitnessClasses", .arr #[]) ]

def runTests : IO UInt32 := do
  let baseA ← IO.ofExcept (decodeBasePrototypeSpecE baseAJson "baseA")
  let mixinNi ← IO.ofExcept (decodeMixinSlotSpecE mixinNiJson "mixinNi")

  -- 1. BaseContractSelf anti-override: Slots 1 & 2 locked in Lean self; Slot 3+ allowed
  let selfRoot : BaseContractSelf :=
    { builtInCapabilitySlots := ["engine", "checker"]
      builtInCapabilityExtensions := [builtInCapExt]
      builtInBases := [baseA] }
  let tamperExt := Json.mkObj [("slotSpecs", Json.mkObj [("engine", Json.mkObj [("whenToUse", .str "hacked")])])]
  let overrideRes := selfRoot.evaluateDownstreamE [tamperExt] [mixinNi]
    { projectId := "tamper"
      selectedBases := ["base-alpha"]
      observedTriggers := ["adaptive-evolution", "stateful-protocol"]
      capabilityDecisions := builtInCapDecs
      soundnessClaim := validClaim }
  if overrideRes.isOk then
    IO.eprintln "FAIL: downstream JSON override of built-in Lean self slot must fail closed"
    return 1

  -- Slot 3 extension succeeds cleanly on top of built-in Slots 1 & 2
  let slot3Ext := Json.mkObj
    [ ("requiredSlots+", .arr #[.str "oracle"]),
      ("slotSpecs", Json.mkObj
        [ ("oracle", Json.mkObj
            [ ("whenToUse", .str "Enable host differential oracle on compiled targets."),
              ("mandatoryTriggers", .arr #[.str "compiled-host"]),
              ("requiredObligations", .arr #[.str "harnessPath"]),
              ("entrypoints", .arr #[.str "LeanPoo.Challenge"]),
              ("minimalTemplate", Json.mkObj
                [ ("mode", .str "enabled"),
                  ("rationale", .str "<why oracle is needed>"),
                  ("targetHazards", .arr #[.str "<drift>"]),
                  ("providedObligations", .arr #[.str "harnessPath"]) ]),
              ("hardChecksEnforced", .arr #[.str "no-omitted-slot"]) ]) ]) ]
  let slot3Decs := Json.mkObj
    [ ("engine", (builtInCapDecs.getObjVal? "engine").toOption.getD (Json.mkObj [])),
      ("checker", (builtInCapDecs.getObjVal? "checker").toOption.getD (Json.mkObj [])),
      ("oracle", Json.mkObj
        [ ("mode", .str "enabled"),
          ("rationale", .str "Compiled target requires differential host oracle checking."),
          ("targetHazards", .arr #[.str "host-drift"]),
          ("providedObligations", .arr #[.str "harnessPath"]) ]) ]
  let slot3Verdict ← IO.ofExcept <| selfRoot.evaluateDownstreamE [slot3Ext] [mixinNi]
    { projectId := "slot3-ok"
      selectedBases := ["base-alpha"]
      observedTriggers := ["adaptive-evolution", "stateful-protocol", "compiled-host"]
      capabilityDecisions := slot3Decs
      soundnessClaim := validClaim }
  if !slot3Verdict.isAdmitted || slot3Verdict.capabilityVerdict.verdicts.length != 3 then
    IO.eprintln "FAIL: Slot 3 downstream extension on Lean self should admit with 3 slots"
    return 1

  -- 2. Project-Adaptive Scope: ZERO domain base backbones allowed when bespoke triggers are covered
  let zeroBaseUncovered ← IO.ofExcept <| evaluateAdaptiveScopeE [baseA] [mixinNi]
    { baseProposal :=
        { projectId := "bespoke-ooo-cpu"
          capabilityExtensions := [builtInCapExt]
          capabilityDecisions := builtInCapDecs
          selectedBases := []
          observedTriggers := ["adaptive-evolution", "stateful-protocol", "weak-memory-reordering"]
          specialization := Json.mkObj [("activeInvariants+", .arr #[.str "rob-commit-order"])]
          soundnessClaim := validClaim }
      specializedCoverages := [] }
  if zeroBaseUncovered.status != .rejectedUncoveredTriggers ||
      zeroBaseUncovered.uncoveredTriggers != ["weak-memory-reordering"] ||
      zeroBaseUncovered.uncoveredGuides.length != 1 then
    IO.eprintln "FAIL: uncovered bespoke trigger must fail closed with UncoveredTriggerGuide"
    return 1

  let zeroBaseCovered ← IO.ofExcept <| evaluateAdaptiveScopeE [baseA] [mixinNi]
    { baseProposal :=
        { projectId := "bespoke-ooo-cpu"
          capabilityExtensions := [builtInCapExt]
          capabilityDecisions := builtInCapDecs
          selectedBases := []
          observedTriggers := ["adaptive-evolution", "stateful-protocol", "weak-memory-reordering"]
          specialization := Json.mkObj [("activeInvariants+", .arr #[.str "rob-commit-order"])]
          soundnessClaim := validClaim }
      specializedCoverages :=
        [ { trigger := "weak-memory-reordering"
            specializedInvariant := "rob-commit-order"
            proofRef := "OooCpu.commit_refines_weak_memory_isa" } ] }
  if !zeroBaseCovered.isAdmitted || zeroBaseCovered.inheritedBaseCount != 0 ||
      zeroBaseCovered.specializedBindingCount != 1 then
    IO.eprintln "FAIL: bespoke 0-base project with explicit specialized trigger coverage must admit"
    return 1

  -- 3. Cross-generation Proof-Repair Impact Diff
  let st1 : MixinGenerationState :=
    { generation := 1
      inheritedBases := ["base-alpha"]
      adoptedMixins := ["mixin-non-interference", "mixin-old"]
      mergedPrototype := Json.mkObj [] }
  let st2 : MixinGenerationState :=
    { generation := 2
      inheritedBases := ["base-alpha", "base-beta"]
      adoptedMixins := ["mixin-non-interference", "mixin-old", "mixin-new"]
      mergedPrototype := Json.mkObj [] }
  let b1 := Json.mkObj
    [ ("mixin-non-interference", Json.mkObj [("lowEquivalence", .str "p1")]),
      ("mixin-old", Json.mkObj [("bound", .num 10)]) ]
  let b2 := Json.mkObj
    [ ("mixin-non-interference", Json.mkObj [("lowEquivalence", .str "p1")]),
      ("mixin-old", Json.mkObj [("bound", .num 20)]),
      ("mixin-new", Json.mkObj [("law", .str "equiv")]) ]
  let diff := diffMixinObligations st1 st2 b1 b2
  if diff.preservedBases != ["base-alpha"] || diff.newlyRequiredBases != ["base-beta"] ||
      diff.preservedMixins != ["mixin-non-interference"] ||
      diff.invalidatedMixins != ["mixin-old"] ||
      diff.newlyRequiredMixins != ["mixin-new"] then
    IO.eprintln "FAIL: obligation impact diff mismatch"
    return 1

  -- 4. 32nd FFI roundtrip
  let ffiReq := Json.mkObj
    [ ("baseCatalog", .arr #[baseAJson]),
      ("mixinCatalog", .arr #[mixinNiJson]),
      ("prior", Json.mkObj
        [ ("generation", .num 1),
          ("inheritedBases", .arr #[.str "base-alpha"]),
          ("adoptedMixins", .arr #[.str "mixin-non-interference"]),
          ("mergedPrototype", Json.mkObj []) ]),
      ("priorBindings", Json.mkObj
        [ ("mixin-non-interference", Json.mkObj
            [ ("mode", .str "adopted"),
              ("reasoning", .str "Multi-principal isolation required."),
              ("boundSlots", Json.mkObj [("lowEquivalence", .str "p1"), ("isolationTheorem", .str "ni_thm")]) ]) ]),
      ("proposal", Json.mkObj
        [ ("projectId", .str "bespoke-ffi"),
          ("capabilityExtensions", .arr #[builtInCapExt]),
          ("capabilityDecisions", builtInCapDecs),
          ("selectedBases", .arr #[.str "base-alpha"]),
          ("observedTriggers", .arr #[.str "adaptive-evolution", .str "stateful-protocol", .str "multi-principal"]),
          ("mixinDecisions", Json.mkObj
            [ ("mixin-non-interference", Json.mkObj
                [ ("mode", .str "adopted"),
                  ("reasoning", .str "Multi-principal isolation required."),
                  ("boundSlots", Json.mkObj [("lowEquivalence", .str "p1"), ("isolationTheorem", .str "ni_thm")]) ]) ]),
          ("specialization", Json.mkObj [("activeInvariants+", .arr #[.str "custom-spec"])]),
          ("soundnessClaim", validClaim) ]) ]
  let ffiResp ← IO.ofExcept (Json.parse (exportEvolutionEvaluateAdaptiveScope ffiReq.compress))
  if (ffiResp.getObjValAs? Bool "ok").toOption != some true ||
      (ffiResp.getObjValAs? Bool "admitted").toOption != some true then
    IO.eprintln s!"FAIL: 32nd FFI roundtrip failed: {ffiResp.compress}"
    return 1

  IO.println "ADAPTIVE_SPECIALIZATION_TESTS_OK"
  return 0

#print axioms LeanPoo.Verification.guardBuiltInCapabilitySlots_rejects_override
#print axioms LeanPoo.Evolution.classifyAdaptiveScope_rejects_uncovered_triggers
#print axioms LeanPoo.Evolution.classifyAdaptiveScope_admitted_sound
#print axioms LeanPoo.Evolution.diffMixinObligations_preserves_unchanged

end Tests.AdaptiveSpecialization

def main : IO UInt32 := Tests.AdaptiveSpecialization.runTests
