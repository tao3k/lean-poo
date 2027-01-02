-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.CapabilityGate

namespace Tests.CapabilityGate

open Lean (Json)
open LeanPoo.Verification

private def sampleEngineExtension : Json :=
  Json.mkObj
    [ ("requiredSlots+", .arr #[.str "reasoning-engine"]),
      ("slotSpecs", Json.mkObj
        [ ("reasoning-engine", Json.mkObj
            [ ("whenToUse", .str "Enable when target evolves C4 prototypes, spans multi-generation lineage, or reconciles parallel branches."),
              ("mandatoryTriggers", .arr #[.str "adaptive-overlay", .str "multi-generation-lineage", .str "cross-branch-reconciliation"]),
              ("requiredObligations", .arr #[.str "kernelDigest", .str "baseC4Prototype", .str "evolutionGraphLineage", .str "releaseGatePolicy"]),
              ("entrypoints", .arr #[.str "LeanPoo.Evolution.ReasoningProtocol", .str "LeanPoo.Evolution.ReleaseGate", .str "leanpoo_cabi_evolution_step"]),
              ("minimalTemplate", Json.mkObj
                [ ("mode", .str "enabled"),
                  ("rationale", .str "<why>"),
                  ("targetHazards", .arr #[.str "<hazard>"]),
                  ("providedObligations", .arr #[.str "kernelDigest", .str "baseC4Prototype", .str "evolutionGraphLineage", .str "releaseGatePolicy"]) ]),
              ("hardChecksEnforced", .arr #[.str "kernelDigest-immutable", .str "c4-sealed-non-weakening", .str "release-gate-policy-attested"]) ]) ]) ]

/-! 1. Omitted slot fails closed AND emits concise guide -/
#guard match evaluateCapabilityGateE [sampleEngineExtension] ["adaptive-overlay"] [] (Json.mkObj []) with
  | .ok gv =>
      !gv.admitted &&
      match gv.verdicts with
      | [v] => v.status == .rejectedOmitted && v.guide?.isSome && v.missingObligations.length == 4
      | _ => false
  | .error _ => false

/-! 2. Bare boolean opt-out/opt-in fails closed at JSON decode -/
#guard !(evaluateCapabilityGateE [sampleEngineExtension] [] []
  (Json.mkObj [("reasoning-engine", .bool false)])).isOk
#guard !(evaluateCapabilityGateE [sampleEngineExtension] [] []
  (Json.mkObj [("reasoning-engine", .bool true)])).isOk

/-! 3. LLM escape attempt (long plausible rationale, disabled while objective trigger fires) fails closed -/
#guard match evaluateCapabilityGateE [sampleEngineExtension] ["multi-generation-lineage"] []
    (Json.mkObj
      [ ("reasoning-engine", Json.mkObj
          [ ("mode", .str "disabled"),
            ("rationale", .str "This module looks simple enough that we can skip external reasoning evolution."),
            ("basis", Json.mkObj
              [ ("kind", .str "pure-stateless"),
                ("evidence", .str "Claimed simple without verifying lineage graph.") ]) ]) ]) with
  | .ok gv =>
      !gv.admitted &&
      match gv.verdicts with
      | [v] => v.status == .rejectedTriggerEscape && v.triggeredBy == ["multi-generation-lineage"] && v.guide?.isSome
      | _ => false
  | .error _ => false

/-! 4. Legitimate disabled when NO mandatory trigger fires succeeds quietly (no guide noise) -/
#guard match evaluateCapabilityGateE [sampleEngineExtension] ["pure-arithmetic"] []
    (Json.mkObj
      [ ("reasoning-engine", Json.mkObj
          [ ("mode", .str "disabled"),
            ("rationale", .str "Pure arithmetic helper with zero prototype evolution or lineage state."),
            ("basis", Json.mkObj
              [ ("kind", .str "pure-stateless"),
                ("evidence", .str "Zero mutable state and zero adaptive C4 overlays.") ]) ]) ]) with
  | .ok gv =>
      gv.admitted &&
      match gv.verdicts with
      | [v] => v.status == .admittedDisabled && v.guide?.isNone
      | _ => false
  | .error _ => false

/-! 5. Verified kernel theorem override permits disabled even when trigger fires -/
#guard match evaluateCapabilityGateE [sampleEngineExtension] ["adaptive-overlay"] ["KernelProof.full_equivalence"]
    (Json.mkObj
      [ ("reasoning-engine", Json.mkObj
          [ ("mode", .str "disabled"),
            ("rationale", .str "Superseded by exhaustive unbounded Lean 4 kernel theorem for this fixed target."),
            ("basis", Json.mkObj
              [ ("kind", .str "superseded-by-theorem"),
                ("theoremRef", .str "KernelProof.full_equivalence"),
                ("evidence", .str "KernelProof.full_equivalence covers all overlay variations without search.") ]) ]) ]) with
  | .ok gv => gv.admitted
  | .error _ => false

/-! 6. Enabled with missing obligations triggers hard constraint AND emits exact missing list + guide -/
#guard match evaluateCapabilityGateE [sampleEngineExtension] ["adaptive-overlay"] []
    (Json.mkObj
      [ ("reasoning-engine", Json.mkObj
          [ ("mode", .str "enabled"),
            ("rationale", .str "Need multi-branch reasoning evolution for adaptive protocol hardening."),
            ("targetHazards", .arr #[.str "floor-weakening-drift"]),
            ("providedObligations", .arr #[.str "kernelDigest", .str "baseC4Prototype"]) ]) ]) with
  | .ok gv =>
      !gv.admitted &&
      match gv.verdicts with
      | [v] =>
          v.status == .rejectedUnmetObligations &&
          v.missingObligations == ["evolutionGraphLineage", "releaseGatePolicy"] &&
          match v.guide? with
          | some g => g.missingObligations == ["evolutionGraphLineage", "releaseGatePolicy"] && !g.entrypoints.isEmpty
          | none => false
      | _ => false
  | .error _ => false

/-! 7. Enabled with all required obligations passes silently (`guide? = none`) -/
#guard match evaluateCapabilityGateE [sampleEngineExtension] ["adaptive-overlay"] []
    (Json.mkObj
      [ ("reasoning-engine", Json.mkObj
          [ ("mode", .str "enabled"),
            ("rationale", .str "Need multi-branch reasoning evolution for adaptive protocol hardening."),
            ("targetHazards", .arr #[.str "floor-weakening-drift", .str "cross-branch-conflict"]),
            ("providedObligations", .arr #[.str "kernelDigest", .str "baseC4Prototype",
              .str "evolutionGraphLineage", .str "releaseGatePolicy"]) ]) ]) with
  | .ok gv =>
      gv.admitted &&
      match gv.verdicts with
      | [v] => v.status == .admittedEnabled && v.guide?.isNone
      | _ => false
  | .error _ => false

/-! 8. C4 `$sealed` / `$min` weakening in Layer-2 JSON extension fails closed -/
#guard !(extendCapabilityGatePrototypeE [Json.mkObj [("enforceObjectiveTriggers", .bool false)]]).isOk
#guard !(extendCapabilityGatePrototypeE [Json.mkObj [("forbidBareBoolean", .bool false)]]).isOk
#guard !(extendCapabilityGatePrototypeE [Json.mkObj [("minRationaleChars", .num 2)]]).isOk
#guard !(extendCapabilityGatePrototypeE [sampleEngineExtension, Json.mkObj [("requiredSlots", .arr #[])]]).isOk

#print axioms evaluateCapabilitySlot_omitted_rejected_with_guide
#print axioms evaluateCapabilitySlot_short_rationale_enabled_rejected
#print axioms evaluateCapabilitySlot_trigger_escape_rejected
#print axioms evaluateCapabilitySlot_enabled_missing_obligation_rejected_with_guide
#print axioms evaluateCapabilitySlot_admitted_enabled_sound
#print axioms decodeCapabilityDecisionE_rejects_bare_bool

end Tests.CapabilityGate
