-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.MixinEvolution
import LeanPoo.FFI.MixinEvolutionExports

/-!
  # Tests: Slot-Guided Monotonic Mixin Evolution (`Tests.MixinEvolution`)

  Verifies the closed loop between declarative POO mixin guides, `SpecSoundness`
  non-vacuity gating, and monotonic generation evolution:
  1. Gen 0 -> Gen 1 with unbound POO slot rejects with `nextGuides` (staying at Gen 0).
  2. Gen 0 -> Gen 1 after binding POO slots with vacuous premise rejects (`rejected-spec-soundness`).
  3. Gen 0 -> Gen 1 with bound POO slots + non-vacuous claim commits cleanly to Gen 1.
  4. Gen 1 -> Gen 2 attempting to drop a previously adopted mixin rejects (`rejected-mixin-drop`).
  5. Gen 1 -> Gen 2 attempting to drop a previously inherited base rejects (`rejected-base-drop`).
  6. Gen 1 -> Gen 2 monotonically adding a second base backbone commits cleanly to Gen 2.
-/

namespace Tests.MixinEvolution

open Lean (Json)
open LeanPoo.Verification
open LeanPoo.Evolution
open LeanPoo.FFI

private def baseA : Json :=
  Json.mkObj
    [ ("baseId", .str "base-a"),
      ("description", .str "60-70% backbone A."),
      ("prototype", Json.mkObj
        [ ("$sealed", .arr #[.str "atomicFailClosed"]),
          ("atomicFailClosed", .bool true),
          ("activeInvariants+", .arr #[.str "inv-a"]) ]) ]

private def baseB : Json :=
  Json.mkObj
    [ ("baseId", .str "base-b"),
      ("description", .str "60-70% backbone B."),
      ("prototype", Json.mkObj
        [ ("$sealed", .arr #[.str "monotonicEpoch"]),
          ("monotonicEpoch", .bool true),
          ("activeInvariants+", .arr #[.str "inv-b"]) ]) ]

private def mixinIso : Json :=
  Json.mkObj
    [ ("mixinId", .str "mixin-iso"),
      ("description", .str "2-safety relational isolation."),
      ("whenToAdopt", .str "Adopt for multi-principal state."),
      ("reasoningPrompts", .arr #[.str "Which state is principal-scoped vs shared?"]),
      ("mandatoryTriggers", .arr #[.str "multi-principal"]),
      ("requiredSlots", .arr #[.str "lowEq", .str "isoTheorem"]),
      ("guideTemplate", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "<why>"),
          ("boundSlots", Json.mkObj [("lowEq", .str "<proj>"), ("isoTheorem", .str "<thm>")]) ]),
      ("prototype", Json.mkObj [("activeInvariants+", .arr #[.str "two-safety-iso"])]) ]

private def okSoundClaim : Json :=
  Json.mkObj
    [ ("targetId", .str "proj-evo"),
      ("premiseWitnessCount", .num 2),
      ("uninhabitedPremises", .arr #[]),
      ("mutantRefutationCount", .num 2),
      ("hostDifferentialMismatches", .num 0),
      ("providedWitnessClasses", .arr #[]) ]

private def vacSoundClaim : Json :=
  Json.mkObj
    [ ("targetId", .str "proj-evo"),
      ("premiseWitnessCount", .num 0),
      ("uninhabitedPremises", .arr #[.str "empty-premise"]),
      ("mutantRefutationCount", .num 2),
      ("hostDifferentialMismatches", .num 0),
      ("providedWitnessClasses", .arr #[]) ]

private def parseFfi (req : Json) : IO Json :=
  match Json.parse (exportEvolutionStepGuidedMixin req.compress) with
  | .ok j => pure j
  | .error e => throw <| IO.userError s!"FFI parse error: {e}"

def runTests : IO Unit := do
  let prior0 := Json.mkObj [("generation", .num 0), ("inheritedBases", .arr #[]), ("adoptedMixins", .arr #[])]
  -- 1. Unbound slot -> rejected-mixin-gaps + nextGuides non-empty
  let r1 ← parseFfi <| Json.mkObj
    [ ("prior", prior0), ("baseCatalog", .arr #[baseA, baseB]), ("mixinCatalog", .arr #[mixinIso]),
      ("proposal", Json.mkObj
        [ ("projectId", .str "proj-evo"),
          ("selectedBases", .arr #[.str "base-a"]),
          ("observedTriggers", .arr #[.str "multi-principal"]),
          ("mixinDecisions", Json.mkObj
            [ ("mixin-iso", Json.mkObj
                [ ("mode", .str "adopted"),
                  ("reasoning", .str "Multi-principal boundary requires 2-safety isolation."),
                  ("boundSlots", Json.mkObj [("lowEq", .str "pidEq")]) ]) ]),
          ("soundnessClaim", okSoundClaim) ]) ]
  if (r1.getObjValAs? Bool "committed").toOption != some false then
    throw <| IO.userError s!"expected uncommitted on unbound slot: {r1.compress}"

  -- 2. All slots bound, but vacuous soundness claim -> rejected-spec-soundness
  let boundDecs := Json.mkObj
    [ ("mixin-iso", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "Multi-principal boundary requires 2-safety isolation."),
          ("boundSlots", Json.mkObj [("lowEq", .str "pidEq"), ("isoTheorem", .str "iso_ni_thm")]) ]) ]
  let r2 ← parseFfi <| Json.mkObj
    [ ("prior", prior0), ("baseCatalog", .arr #[baseA, baseB]), ("mixinCatalog", .arr #[mixinIso]),
      ("proposal", Json.mkObj
        [ ("projectId", .str "proj-evo"),
          ("selectedBases", .arr #[.str "base-a"]),
          ("observedTriggers", .arr #[.str "multi-principal"]),
          ("mixinDecisions", boundDecs),
          ("soundnessClaim", vacSoundClaim) ]) ]
  if (r2.getObjValAs? Bool "committed").toOption != some false then
    throw <| IO.userError s!"expected uncommitted on vacuous claim: {r2.compress}"

  -- 3. Bound slots + non-vacuous claim -> commits to generation 1
  let r3 ← parseFfi <| Json.mkObj
    [ ("prior", prior0), ("baseCatalog", .arr #[baseA, baseB]), ("mixinCatalog", .arr #[mixinIso]),
      ("proposal", Json.mkObj
        [ ("projectId", .str "proj-evo"),
          ("selectedBases", .arr #[.str "base-a"]),
          ("observedTriggers", .arr #[.str "multi-principal"]),
          ("mixinDecisions", boundDecs),
          ("soundnessClaim", okSoundClaim) ]) ]
  if (r3.getObjValAs? Bool "committed").toOption != some true then
    throw <| IO.userError s!"expected commit to gen 1: {r3.compress}"
  let st1 := (r3.getObjVal? "nextState").toOption.getD (Json.mkObj [])

  -- 4. Dropping previously adopted mixin-iso -> rejected-mixin-drop
  let r4 ← parseFfi <| Json.mkObj
    [ ("prior", st1), ("baseCatalog", .arr #[baseA, baseB]), ("mixinCatalog", .arr #[mixinIso]),
      ("proposal", Json.mkObj
        [ ("projectId", .str "proj-evo"),
          ("selectedBases", .arr #[.str "base-a"]),
          ("observedTriggers", .arr #[]),
          ("mixinDecisions", Json.mkObj []),
          ("soundnessClaim", okSoundClaim) ]) ]
  if (r4.getObjValAs? Bool "committed").toOption != some false then
    throw <| IO.userError s!"expected rejected-mixin-drop: {r4.compress}"

  -- 5. Dropping previously inherited base-a -> rejected-base-drop
  let r5 ← parseFfi <| Json.mkObj
    [ ("prior", st1), ("baseCatalog", .arr #[baseA, baseB]), ("mixinCatalog", .arr #[mixinIso]),
      ("proposal", Json.mkObj
        [ ("projectId", .str "proj-evo"),
          ("selectedBases", .arr #[.str "base-b"]),
          ("observedTriggers", .arr #[.str "multi-principal"]),
          ("mixinDecisions", boundDecs),
          ("soundnessClaim", okSoundClaim) ]) ]
  if (r5.getObjValAs? Bool "committed").toOption != some false then
    throw <| IO.userError s!"expected rejected-base-drop: {r5.compress}"

  -- 6. Monotonically adding base-b while keeping base-a & mixin-iso -> commits to generation 2
  let r6 ← parseFfi <| Json.mkObj
    [ ("prior", st1), ("baseCatalog", .arr #[baseA, baseB]), ("mixinCatalog", .arr #[mixinIso]),
      ("proposal", Json.mkObj
        [ ("projectId", .str "proj-evo"),
          ("selectedBases", .arr #[.str "base-a", .str "base-b"]),
          ("observedTriggers", .arr #[.str "multi-principal"]),
          ("mixinDecisions", boundDecs),
          ("specialization", Json.mkObj [("activeInvariants+", .arr #[.str "gen2-extra"])]),
          ("soundnessClaim", okSoundClaim) ]) ]
  if (r6.getObjValAs? Bool "committed").toOption != some true then
    throw <| IO.userError s!"expected commit to gen 2: {r6.compress}"

  IO.println "MIXIN_EVOLUTION_TESTS_OK"

#print axioms classifyGuidedEvolution_rejects_base_drop
#print axioms classifyGuidedEvolution_rejects_mixin_drop
#print axioms classifyGuidedEvolution_rejects_vacuous_promotion
#print axioms classifyGuidedEvolution_committed_sound

end Tests.MixinEvolution

def main : IO Unit := Tests.MixinEvolution.runTests
