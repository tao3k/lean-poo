-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.PrototypeMixin
import LeanPoo.FFI.PrototypeMixinExports

/-!
  # Tests: Declarative POO Mixin Composition & Functional Slot Reasoning
    (`Tests.PrototypeMixin`)

  Verifies:
  1. Multi-inheritance of 60-70% domain base backbones + 30-40% specialization.
  2. Zero-boilerplate clean deferral of untriggered optional mixins.
  3. Fail-closed rejection + `MixinReasoningGuide` emission on:
     - bare boolean mixin decisions,
     - triggered mixin omission / trigger escape,
     - adopted mixin with unbound POO slots,
     - specialization weakening a base `$sealed` invariant.
  4. 28th FFI export (`exportMixinComposeAndEvaluate`) round-trip.
  5. Axiom hygiene (`propext`, `Classical.choice`, `Quot.sound` only).
-/

namespace Tests.PrototypeMixin

open Lean (Json)
open LeanPoo.Verification
open LeanPoo.FFI

private def sampleBaseA : Json :=
  Json.mkObj
    [ ("baseId", .str "base-a"),
      ("description", .str "Shared 60-70% architectural backbone A."),
      ("prototype", Json.mkObj
        [ ("$sealed", .arr #[.str "atomicFailClosed"]),
          ("$min", Json.mkObj [("minScalePoints", .num 2)]),
          ("atomicFailClosed", .bool true),
          ("minScalePoints", .num 2),
          ("activeInvariants+", .arr #[.str "base-a-atomic-framing"]) ]) ]

private def sampleBaseB : Json :=
  Json.mkObj
    [ ("baseId", .str "base-b"),
      ("description", .str "Shared 60-70% architectural backbone B."),
      ("prototype", Json.mkObj
        [ ("$sealed", .arr #[.str "monotonicEpoch"]),
          ("monotonicEpoch", .bool true),
          ("activeInvariants+", .arr #[.str "base-b-monotonic-epoch"]) ]) ]

private def sampleMixinNi : Json :=
  Json.mkObj
    [ ("mixinId", .str "mixin-isolation"),
      ("description", .str "2-safety relational isolation across distinct principals."),
      ("whenToAdopt", .str "Adopt whenever shared state or caches serve multiple principals."),
      ("reasoningPrompts", .arr #[
        .str "Which state fields are secret vs public per principal?",
        .str "Can one principal's failure or cached output leak to another?" ]),
      ("mandatoryTriggers", .arr #[.str "multi-principal-state"]),
      ("requiredSlots", .arr #[.str "lowEquivalence", .str "isolationTheorem"]),
      ("guideTemplate", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "<why 2-safety isolation is required>"),
          ("boundSlots", Json.mkObj
            [ ("lowEquivalence", .str "<public projection>"),
              ("isolationTheorem", .str "<NI proof>") ]) ]),
      ("prototype", Json.mkObj
        [ ("activeInvariants+", .arr #[.str "two-safety-isolation"]) ]) ]

private def sampleMixinMig : Json :=
  Json.mkObj
    [ ("mixinId", .str "mixin-migration"),
      ("description", .str "Schema and state migration preservation across versions."),
      ("whenToAdopt", .str "Adopt when persistent state crosses schema versions."),
      ("reasoningPrompts", .arr #[.str "Does persisted state require versioned upgrades?"]),
      ("mandatoryTriggers", .arr #[.str "versioned-persistent-schema"]),
      ("requiredSlots", .arr #[.str "migrationMap"]),
      ("guideTemplate", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "<why state migration applies>"),
          ("boundSlots", Json.mkObj [("migrationMap", .str "<upgrade fn>")]) ]),
      ("prototype", Json.mkObj
        [ ("activeInvariants+", .arr #[.str "migration-preserves-inv"]) ]) ]

def runTests : IO Unit := do
  -- 1. Bare boolean decision fails closed via FFI
  let reqBare := Json.mkObj
    [ ("projectId", .str "proj-bare"),
      ("baseCatalog", .arr #[sampleBaseA]),
      ("mixinCatalog", .arr #[sampleMixinNi]),
      ("selectedBases", .arr #[.str "base-a"]),
      ("observedTriggers", .arr #[.str "multi-principal-state"]),
      ("mixinDecisions", Json.mkObj [("mixin-isolation", .bool false)]) ]
  match Json.parse (exportMixinComposeAndEvaluate reqBare.compress) with
  | .ok j =>
      if (j.getObjValAs? Bool "ok").toOption != some false then
        throw <| IO.userError s!"expected bare boolean rejection, got {j.compress}"
  | .error e => throw <| IO.userError e

  -- 2. Specialization weakening base $sealed invariant fails closed
  let reqWeak := Json.mkObj
    [ ("projectId", .str "proj-weak"),
      ("baseCatalog", .arr #[sampleBaseA]),
      ("mixinCatalog", .arr #[sampleMixinNi]),
      ("selectedBases", .arr #[.str "base-a"]),
      ("observedTriggers", .arr #[]),
      ("specialization", Json.mkObj [("atomicFailClosed", .bool false)]) ]
  match Json.parse (exportMixinComposeAndEvaluate reqWeak.compress) with
  | .ok j =>
      if (j.getObjValAs? Bool "ok").toOption != some false then
        throw <| IO.userError s!"expected base weakening rejection, got {j.compress}"
  | .error e => throw <| IO.userError e

  -- 3. Adopted mixin missing required POO slot fails closed and emits reasoningPrompts guide
  let reqMissing := Json.mkObj
    [ ("projectId", .str "proj-miss"),
      ("baseCatalog", .arr #[sampleBaseA]),
      ("mixinCatalog", .arr #[sampleMixinNi]),
      ("selectedBases", .arr #[.str "base-a"]),
      ("observedTriggers", .arr #[.str "multi-principal-state"]),
      ("mixinDecisions", Json.mkObj
        [ ("mixin-isolation", Json.mkObj
            [ ("mode", .str "adopted"),
              ("reasoning", .str "Shared multi-principal table requires 2-safety isolation checks."),
              ("boundSlots", Json.mkObj [("lowEquivalence", .str "principalIdEq")]) ]) ]) ]
  match Json.parse (exportMixinComposeAndEvaluate reqMissing.compress) with
  | .ok j =>
      if (j.getObjValAs? Bool "ok").toOption != some true ||
         (j.getObjValAs? Bool "admitted").toOption != some false then
        throw <| IO.userError s!"expected admitted=false on missing slot, got {j.compress}"
  | .error e => throw <| IO.userError e

  -- 4. Multi-inheritance [base-a, base-b] + adopted mixin-isolation + deferred untriggered mixin-migration + 30-40% specialization passes cleanly!
  let reqOk := Json.mkObj
    [ ("projectId", .str "proj-multi"),
      ("baseCatalog", .arr #[sampleBaseA, sampleBaseB]),
      ("mixinCatalog", .arr #[sampleMixinNi, sampleMixinMig]),
      ("selectedBases", .arr #[.str "base-a", .str "base-b"]),
      ("observedTriggers", .arr #[.str "multi-principal-state"]),
      ("mixinDecisions", Json.mkObj
        [ ("mixin-isolation", Json.mkObj
            [ ("mode", .str "adopted"),
              ("reasoning", .str "Shared multi-principal cache requires strict 2-safety non-interference."),
              ("boundSlots", Json.mkObj
                [ ("lowEquivalence", .str "principalKeyEq"),
                  ("isolationTheorem", .str "cross_principal_nonInterference") ]) ]) ]),
      ("specialization", Json.mkObj
        [ ("minScalePoints", .num 4),
          ("customProjectSlot", .str "project-specific-bounds-check"),
          ("activeInvariants+", .arr #[.str "custom-project-invariant"]) ]) ]
  match Json.parse (exportMixinComposeAndEvaluate reqOk.compress) with
  | .ok j =>
      if (j.getObjValAs? Bool "ok").toOption != some true ||
         (j.getObjValAs? Bool "admitted").toOption != some true then
        throw <| IO.userError s!"expected clean multi-inheritance admission, got {j.compress}"
  | .error e => throw <| IO.userError e

  IO.println "PROTOTYPE_MIXIN_TESTS_OK"

#print axioms evaluateMixinDecision_untriggered_omitted_admitted
#print axioms evaluateMixinDecision_triggered_omitted_rejected_with_guide
#print axioms evaluateMixinDecision_trigger_escape_rejected
#print axioms evaluateMixinDecision_adopted_unbound_slots_rejected_with_guide
#print axioms evaluateMixinDecision_admitted_adopted_sound
#print axioms decodeMixinDecisionE_rejects_bare_bool

end Tests.PrototypeMixin

def main : IO Unit := Tests.PrototypeMixin.runTests
