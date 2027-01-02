/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Tests for `LeanPoo.Evolution.OverlayBridge`, `LeanPoo.Evolution.JsonCodec`,
  and `"evolutionProbes"` JSON-POO target hydration (`Tests.EvolutionOverlayBridge`).

  Concrete JSON-POO executions are checked via `#guard`, while universal
  soundness & C4 non-bypassability theorems are verified inside the Lean 4
  kernel (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Evolution
import LeanPoo.Challenge.JsonSchedule

namespace Tests.EvolutionOverlayBridge

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.Challenge
open LeanPoo.Verification

private def basePolicyCfg : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[.str "requireDisproof", .str "failOnVacuous"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Json.mkObj [("maxDepth", .num 8), ("maxExpanded", .num 128)]),
      ("requireDisproof", .bool true),
      ("failOnVacuous", .bool true),
      ("maxDepth", .num 8),
      ("maxExpanded", .num 128),
      ("minHeldOut", .num 4),
      ("prototypes", .arr #[.str "core-challenge", .str "inductive-invariance"]) ]

private def validStrengtheningPatch : Json :=
  Json.mkObj
    [ ("maxDepth", .num 16),
      ("maxExpanded", .num 512),
      ("minHeldOut", .num 8),
      ("prototypes+", .arr #[.str "witness-replay", .str "monotonic-evolution"]) ]

private def sealedTamperPatch : Json :=
  Json.mkObj
    [ ("requireDisproof", .bool false),
      ("maxDepth", .num 16) ]

private def minShrinkPatch : Json :=
  Json.mkObj
    [ ("maxDepth", .num 4) ]

private def rootDigest : String := "sha256:leanpoo-kernel-v1"

private def baseArchive : List ArchiveRecord :=
  [ { defectId := "def-seed-01", kernelCertified := true, eliminatedAfter := true } ]

private def newDefect : List ArchiveRecord :=
  [ { defectId := "def-replay-02", kernelCertified := true, eliminatedAfter := true } ]

/-! ## 1. C4 Overlay Bridge Execution Checks -/

#guard (evaluateOverlayTransition basePolicyCfg validStrengtheningPatch
    rootDigest 1 baseArchive newDefect 1 "bridge-test").verdict == .improved

#guard (evaluateOverlayTransition basePolicyCfg validStrengtheningPatch
    rootDigest 1 baseArchive newDefect 1 "bridge-test").mergedConfig?.isSome

#guard (evaluateOverlayTransition basePolicyCfg sealedTamperPatch
    rootDigest 1 baseArchive [] 0 "bridge-test").verdict == .kernelTampered

#guard (evaluateOverlayTransition basePolicyCfg sealedTamperPatch
    rootDigest 1 baseArchive [] 0 "bridge-test").mergedConfig?.isNone

#guard (evaluateOverlayTransition basePolicyCfg minShrinkPatch
    rootDigest 1 baseArchive [] 0 "bridge-test").verdict == .kernelTampered

/-! ## 2. Direct Overlay-to-EvolutionGraph Admission & Guard Checks -/

private def rootFloor : GenerationFloor :=
  { minDepth := 8
    minExpanded := 128
    minHeldOut := 4
    requiredPrototypes := ["core-challenge", "inductive-invariance"] }

private def rootGraph : EvolutionGraph :=
  { rootId := "gen-0"
    nodes :=
      [ { nodeId := "gen-0"
          parentId? := none
          generation := 0
          reasoningTraceId := "trace-0"
          kernelDigest := rootDigest
          floor := rootFloor
          archive := baseArchive } ]
    edges := [] }

#guard match rootGraph.admitOverlayEdge "gen-0" "gen-1" "trace-1" "raise floor + replay"
    basePolicyCfg validStrengtheningPatch newDefect 1 "bridge-test" with
  | .admitted g1 => g1.allEdgesCertified && g1.nodes.length == 2 && g1.edges.length == 1
  | .rejected _ _ => false

#guard match rootGraph.admitOverlayEdge "gen-0" "gen-bad" "trace-bad" "disable disproof"
    basePolicyCfg sealedTamperPatch [] 0 "bridge-test" with
  | .rejected .kernelTampered _ => true
  | _ => false

#guard match rootGraph.admitOverlayEdge "gen-0" "gen-shrink" "trace-shrink" "lower minDepth"
    basePolicyCfg minShrinkPatch [] 0 "bridge-test" with
  | .rejected .kernelTampered _ => true
  | _ => false

/-! ## 3. Open JSON Codec & `JsonSchedule` `"evolutionProbes"` Hydration Checks -/

private def jsonOverlayProbeGood : Json :=
  Json.mkObj
    [ ("label", .str "overlay-gen-1"),
      ("kernelDigest", .str rootDigest),
      ("generation", .num 1),
      ("baseConfig", basePolicyCfg),
      ("overlayPatch", validStrengtheningPatch),
      ("priorArchive", .arr #[Json.mkObj [("defectId", .str "def-seed-01")]]),
      ("newlyDiscovered", .arr #[Json.mkObj [("defectId", .str "def-replay-02")]]),
      ("newlyRepairedCount", .num 1) ]

private def jsonOverlayProbeTamper : Json :=
  Json.mkObj
    [ ("label", .str "overlay-tamper"),
      ("kernelDigest", .str rootDigest),
      ("generation", .num 1),
      ("baseConfig", basePolicyCfg),
      ("overlayPatch", sealedTamperPatch) ]

#guard match decodeEvolutionProbeE jsonOverlayProbeGood "codec-test" with
  | .ok p => p.label == "overlay-gen-1" && p.verdict == .improved
  | .error _ => false

#guard match decodeEvolutionProbeE jsonOverlayProbeTamper "codec-test" with
  | .ok p => p.verdict == .kernelTampered
  | .error _ => false

private def sampleEvolutionGraphJson : Json :=
  Json.mkObj
    [ ("rootId", .str "gen-0"),
      ("nodes", .arr
        #[ Json.mkObj
            [ ("nodeId", .str "gen-0"),
              ("parentId", .null),
              ("generation", .num 0),
              ("kernelDigest", .str rootDigest),
              ("floor", Json.mkObj
                [ ("minDepth", .num 8), ("minExpanded", .num 128),
                  ("minHeldOut", .num 4),
                  ("requiredPrototypes", .arr #[.str "core-challenge"]) ]) ],
           Json.mkObj
            [ ("nodeId", .str "gen-1"),
              ("parentId", .str "gen-0"),
              ("generation", .num 1),
              ("kernelDigest", .str rootDigest),
              ("floor", Json.mkObj
                [ ("minDepth", .num 16), ("minExpanded", .num 256),
                  ("minHeldOut", .num 8),
                  ("requiredPrototypes", .arr #[.str "core-challenge", .str "monotonic-evolution"]) ]) ] ]),
      ("edges", .arr
        #[ Json.mkObj
            [ ("fromId", .str "gen-0"),
              ("toId", .str "gen-1"),
              ("rationale", .str "monotonic strengthening"),
              ("step", Json.mkObj
                [ ("generation", .num 1),
                  ("boundary", Json.mkObj
                    [ ("kernelDigestBefore", .str rootDigest),
                      ("kernelDigestAfter", .str rootDigest),
                      ("sealedConstraintsPreserved", .bool true) ]),
                  ("floorBefore", Json.mkObj
                    [ ("minDepth", .num 8), ("minExpanded", .num 128),
                      ("minHeldOut", .num 4),
                      ("requiredPrototypes", .arr #[.str "core-challenge"]) ]),
                  ("floorAfter", Json.mkObj
                    [ ("minDepth", .num 16), ("minExpanded", .num 256),
                      ("minHeldOut", .num 8),
                      ("requiredPrototypes", .arr #[.str "core-challenge", .str "monotonic-evolution"]) ]),
                  ("newlyRepairedCount", .num 1) ]) ] ]) ]

#guard match decodeEvolutionGraphE sampleEvolutionGraphJson "graph-codec" with
  | .ok g => g.allEdgesCertified && g.frontierNodes.length == 1
  | .error _ => false

#guard
  let overlay := Json.mkObj
    [ ("prototypes+", .arr #[.str "monotonic-evolution"]),
      ("evolutionProbes", .arr #[jsonOverlayProbeGood]) ]
  match hydrateTargetWithE builtinHydrators overlay { name := "evo-target" } with
  | .ok t => t.evolutionProbes.length == 1 && (monotonicEvolutionStage.run {} t).isPassed
  | .error _ => false

#guard
  let overlay := Json.mkObj
    [ ("prototypes+", .arr #[.str "monotonic-evolution"]),
      ("evolutionProbes", .arr #[jsonOverlayProbeTamper]) ]
  match hydrateTargetWithE builtinHydrators overlay { name := "evo-tamper" } with
  | .ok t => t.evolutionProbes.length == 1 && !(monotonicEvolutionStage.run {} t).isPassed
  | .error _ => false

#print axioms evaluateOverlayTransition_rejects_c4_violation
#print axioms evaluateOverlayTransition_rejects_sealed_override
#print axioms evaluateOverlayTransition_rejects_below_min
#print axioms evaluateOverlayTransition_improved_sound
#print axioms admitOverlayEdge_rejects_c4_violation
#print axioms decodeEvolutionProbeE_c4_violation_tampered

end Tests.EvolutionOverlayBridge
