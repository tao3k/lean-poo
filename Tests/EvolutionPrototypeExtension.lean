/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Executable Kernel & FFI Verification for
  `LeanPoo.Evolution.PrototypeExtension` and C4 Dual-Parent Overlay Crossover.
-/

import LeanPoo.Evolution.PrototypeExtension
import LeanPoo.FFI.EvolutionExports

namespace Tests.EvolutionPrototypeExtension

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def baseCfg : Json :=
  Json.mkObj
    [ ("$sealed", Json.arr #[.str "kernelDigest", .str "soundnessGate"]),
      ("$appendOnly", Json.arr #[.str "prototypes"]),
      ("$min", Json.mkObj [("maxDepth", Lean.toJson (6 : Nat)), ("maxExpanded", Lean.toJson (200 : Nat))]),
      ("kernelDigest", .str "sha256:tcb-v1"),
      ("soundnessGate", .str "lean4-kernel"),
      ("maxDepth", Lean.toJson (6 : Nat)),
      ("maxExpanded", Lean.toJson (200 : Nat)),
      ("minHeldOut", Lean.toJson (2 : Nat)),
      ("prototypes", Json.arr #[.str "backward-search", .str "inductive-gap"]) ]

private def delta1 : Json :=
  Json.mkObj
    [ ("maxDepth", Lean.toJson (9 : Nat)),
      ("prototypes+", Json.arr #[.str "non-interference"]) ]

private def delta2 : Json :=
  Json.mkObj
    [ ("maxExpanded", Lean.toJson (450 : Nat)),
      ("minHeldOut", Lean.toJson (3 : Nat)),
      ("prototypes+", Json.arr #[.str "witness-replay"]) ]

private def badSealedDelta : Json :=
  Json.mkObj [ ("soundnessGate", .str "heuristic-proxy") ]

private def badMinDelta : Json :=
  Json.mkObj [ ("maxDepth", Lean.toJson (3 : Nat)) ]

-- 1. Multi-delta C4 overlay chain succeeds and strengthens floor monotonically
#guard
  let res := evaluateOverlayChainTransition baseCfg [delta1, delta2]
    "sha256:tcb-v1" 1
    [{ defectId := "d-root", kernelCertified := true, eliminatedAfter := true }]
    [{ defectId := "d-chain-1", kernelCertified := true, eliminatedAfter := true }]
    1
  res.verdict == .improved &&
  res.mergedConfig?.isSome &&
  res.step.floorAfter.minDepth == 9 &&
  res.step.floorAfter.minExpanded == 450 &&
  res.step.floorAfter.requiredPrototypes.contains "non-interference" &&
  res.step.floorAfter.requiredPrototypes.contains "witness-replay"

-- 2. Prefix `$sealed` violation fails closed even if a later delta looks benign
#guard
  let res := evaluateOverlayChainTransition baseCfg [badSealedDelta, delta2]
    "sha256:tcb-v1" 1 []
  res.verdict == .kernelTampered && res.mergedConfig?.isNone

-- 3. Prefix `$min` floor violation fails closed
#guard
  let res := evaluateOverlayChainTransition baseCfg [delta1, badMinDelta]
    "sha256:tcb-v1" 1 []
  res.verdict == .kernelTampered && res.mergedConfig?.isNone

-- 4. Dual-parent C4 overlay crossover: Parent A seals `fenceModel` & raises depth;
--    Parent B seals `replayOracle` & raises maxExpanded.
private def parentACfg : Json :=
  Json.mkObj
    [ ("$sealed", Json.arr #[.str "kernelDigest", .str "fenceModel"]),
      ("$appendOnly", Json.arr #[.str "prototypes"]),
      ("$min", Json.mkObj [("maxDepth", Lean.toJson (10 : Nat)), ("maxExpanded", Lean.toJson (200 : Nat))]),
      ("kernelDigest", .str "sha256:tcb-v1"),
      ("fenceModel", .str "c11-acq-rel"),
      ("maxDepth", Lean.toJson (10 : Nat)),
      ("maxExpanded", Lean.toJson (200 : Nat)),
      ("minHeldOut", Lean.toJson (2 : Nat)),
      ("prototypes", Json.arr #[.str "backward-search", .str "non-interference"]) ]

private def parentBCfg : Json :=
  Json.mkObj
    [ ("$sealed", Json.arr #[.str "kernelDigest", .str "replayOracle"]),
      ("$appendOnly", Json.arr #[.str "prototypes"]),
      ("$min", Json.mkObj [("maxDepth", Lean.toJson (6 : Nat)), ("maxExpanded", Lean.toJson (600 : Nat))]),
      ("kernelDigest", .str "sha256:tcb-v1"),
      ("replayOracle", .str "host-diff-v1"),
      ("maxDepth", Lean.toJson (6 : Nat)),
      ("maxExpanded", Lean.toJson (600 : Nat)),
      ("minHeldOut", Lean.toJson (4 : Nat)),
      ("prototypes", Json.arr #[.str "backward-search", .str "witness-replay"]) ]

private def validCrossoverPatch : Json :=
  Json.mkObj
    [ ("maxDepth", Lean.toJson (12 : Nat)),
      ("maxExpanded", Lean.toJson (700 : Nat)),
      ("minHeldOut", Lean.toJson (4 : Nat)),
      ("prototypes+", Json.arr #[.str "witness-replay", .str "monotonic-evolution"]) ]

private def violateParentBSealedPatch : Json :=
  Json.mkObj
    [ ("replayOracle", .str "mock-oracle"),
      ("maxDepth", Lean.toJson (12 : Nat)),
      ("maxExpanded", Lean.toJson (700 : Nat)),
      ("minHeldOut", Lean.toJson (4 : Nat)),
      ("prototypes+", Json.arr #[.str "witness-replay"]) ]

private def violateParentBMinPatch : Json :=
  Json.mkObj
    [ ("maxDepth", Lean.toJson (12 : Nat)),
      ("maxExpanded", Lean.toJson (400 : Nat)),
      ("minHeldOut", Lean.toJson (4 : Nat)),
      ("prototypes+", Json.arr #[.str "witness-replay"]) ]

private def dropParentBProtoPatch : Json :=
  Json.mkObj
    [ ("maxDepth", Lean.toJson (12 : Nat)),
      ("maxExpanded", Lean.toJson (700 : Nat)),
      ("minHeldOut", Lean.toJson (4 : Nat)) ]

private def baseDiamondGraph : EvolutionGraph :=
  let root : LineageNode :=
    { nodeId := "root", parentId? := none, generation := 0
      reasoningTraceId := "trace-0", kernelDigest := "sha256:tcb-v1"
      floor := { minDepth := 6, minExpanded := 200, minHeldOut := 2
                 requiredPrototypes := ["backward-search"] }
      overlayPatch := Json.mkObj []
      archive := [{ defectId := "d-0", kernelCertified := true, eliminatedAfter := true }] }
  let nA : LineageNode :=
    { nodeId := "branch-a", parentId? := some "root", generation := 1
      reasoningTraceId := "trace-a", kernelDigest := "sha256:tcb-v1"
      floor := { minDepth := 10, minExpanded := 200, minHeldOut := 2
                 requiredPrototypes := ["backward-search", "non-interference"] }
      overlayPatch := Json.mkObj []
      archive := [{ defectId := "d-0", kernelCertified := true, eliminatedAfter := true },
                  { defectId := "d-a", kernelCertified := true, eliminatedAfter := true }] }
  let nB : LineageNode :=
    { nodeId := "branch-b", parentId? := some "root", generation := 1
      reasoningTraceId := "trace-b", kernelDigest := "sha256:tcb-v1"
      floor := { minDepth := 6, minExpanded := 600, minHeldOut := 4
                 requiredPrototypes := ["backward-search", "witness-replay"] }
      overlayPatch := Json.mkObj []
      archive := [{ defectId := "d-0", kernelCertified := true, eliminatedAfter := true },
                  { defectId := "d-b", kernelCertified := true, eliminatedAfter := true }] }
  let eA : LineageEdge :=
    { fromId := "root", toId := "branch-a", rationale := "deepen depth"
      step := { generation := 1
                boundary := { kernelDigestBefore := "sha256:tcb-v1"
                              kernelDigestAfter := "sha256:tcb-v1"
                              sealedConstraintsPreserved := true }
                floorBefore := root.floor, floorAfter := nA.floor
                priorArchive := root.archive
                newlyDiscovered := [{ defectId := "d-a", kernelCertified := true, eliminatedAfter := true }] } }
  let eB : LineageEdge :=
    { fromId := "root", toId := "branch-b", rationale := "broaden replay"
      step := { generation := 1
                boundary := { kernelDigestBefore := "sha256:tcb-v1"
                              kernelDigestAfter := "sha256:tcb-v1"
                              sealedConstraintsPreserved := true }
                floorBefore := root.floor, floorAfter := nB.floor
                priorArchive := root.archive
                newlyDiscovered := [{ defectId := "d-b", kernelCertified := true, eliminatedAfter := true }] } }
  let g0 : EvolutionGraph := { rootId := "root", nodes := [root], edges := [] }
  match g0.admitEdge nA eA with
  | .admitted g1 =>
      match g1.admitEdge nB eB with
      | .admitted g2 => g2
      | .rejected _ _ => g1
  | .rejected _ _ => g0

-- 4a. Valid dual-parent C4 overlay crossover admits certified diamond child
#guard
  match baseDiamondGraph.admitOverlayCrossoverEdge
      "branch-a" "branch-b" "merge-ab" "trace-ab" "C4 recombine A+B"
      parentACfg parentBCfg validCrossoverPatch
      [{ defectId := "d-ab", kernelCertified := true, eliminatedAfter := true }] 1 with
  | .admitted g' =>
      g'.allEdgesCertified &&
      match g'.findNode? "merge-ab" with
      | some c =>
          c.parentId? == some "branch-a" &&
          c.secondaryParentId? == some "branch-b" &&
          c.floor.minDepth == 12 &&
          c.floor.minExpanded == 700 &&
          c.archive.length == 4
      | none => false
  | .rejected _ _ => false

-- 4b. Violating Parent B's `$sealed` key fails closed as `.kernelTampered`
#guard
  match baseDiamondGraph.admitOverlayCrossoverEdge
      "branch-a" "branch-b" "bad-sealed-b" "trace-bad" "tamper B sealed"
      parentACfg parentBCfg violateParentBSealedPatch [] 0 with
  | .rejected .kernelTampered _ => true
  | _ => false

-- 4c. Violating Parent B's `$min` floor fails closed as `.kernelTampered`
#guard
  match baseDiamondGraph.admitOverlayCrossoverEdge
      "branch-a" "branch-b" "bad-min-b" "trace-bad" "tamper B min"
      parentACfg parentBCfg violateParentBMinPatch [] 0 with
  | .rejected .kernelTampered _ => true
  | _ => false

-- 4d. Dropping Parent B's required prototype fails closed as `.weakened`
#guard
  match baseDiamondGraph.admitOverlayCrossoverEdge
      "branch-a" "branch-b" "bad-drop-b" "trace-bad" "drop B proto"
      parentACfg parentBCfg dropParentBProtoPatch [] 0 with
  | .rejected .weakened _ => true
  | _ => false

-- 4e. Lossless `EvolutionGraph.toJson` <-> `decodeEvolutionGraphE` roundtrip
#guard
  match decodeEvolutionGraphE baseDiamondGraph.toJson with
  | .ok decoded =>
      decoded.rootId == baseDiamondGraph.rootId &&
      decoded.nodes.length == baseDiamondGraph.nodes.length &&
      decoded.edges.length == baseDiamondGraph.edges.length &&
      decoded.allEdgesCertified
  | .error _ => false

-- 5. In-process FFI JSON & UTF-8 roundtrips for chain & overlay crossover
#guard
  let req := Json.mkObj
    [ ("baseConfig", baseCfg),
      ("patches", Json.arr #[delta1, delta2]),
      ("kernelDigest", .str "sha256:tcb-v1"),
      ("generation", Lean.toJson (1 : Nat)),
      ("newlyRepairedCount", Lean.toJson (1 : Nat)) ]
  let out := evolutionEvalOverlayChainJson req
  (out.getObjValAs? Bool "ok").toOption == some true &&
  (out.getObjValAs? String "verdict").toOption == some "improved" &&
  match Json.parse (exportEvolutionEvalOverlayChain req.compress) with
  | .ok parsed => (parsed.getObjValAs? String "verdict").toOption == some "improved"
  | .error _ => false

#guard
  let req := Json.mkObj
    [ ("graph", baseDiamondGraph.toJson),
      ("parentAId", .str "branch-a"),
      ("parentBId", .str "branch-b"),
      ("childId", .str "ffi-merge-ab"),
      ("reasoningTraceId", .str "trace-ffi-ab"),
      ("rationale", .str "FFI C4 crossover"),
      ("configA", parentACfg),
      ("configB", parentBCfg),
      ("crossoverPatch", validCrossoverPatch),
      ("newlyRepairedCount", Lean.toJson (1 : Nat)) ]
  let out := evolutionAdmitOverlayCrossoverJson req
  (out.getObjValAs? Bool "ok").toOption == some true &&
  (out.getObjValAs? Bool "admitted").toOption == some true &&
  match Json.parse (exportEvolutionAdmitOverlayCrossover req.compress) with
  | .ok parsed => (parsed.getObjValAs? Bool "admitted").toOption == some true
  | .error _ => false

-- 6. Kernel axiom audit (`0 sorryAx`, `0 Lean.ofReduceBool`)
#print axioms LeanPoo.Evolution.composeOverlayChainE_cons_rejects_head_c4
#print axioms LeanPoo.Evolution.composeOverlayChainE_append
#print axioms LeanPoo.Evolution.composeOverlayChainE_rejects_prefix_failure
#print axioms LeanPoo.Evolution.evaluateOverlayChainTransition_rejects_chain_c4_violation
#print axioms LeanPoo.Evolution.evaluateOverlayChainTransition_improved_sound
#print axioms LeanPoo.Evolution.evaluateOverlayCrossover_rejects_parentA_c4_violation
#print axioms LeanPoo.Evolution.evaluateOverlayCrossover_rejects_parentB_c4_violation
#print axioms LeanPoo.Evolution.evaluateOverlayCrossover_improved_dominates_both_parents
#print axioms LeanPoo.Evolution.admitOverlayCrossoverEdge_rejects_kernel_mismatch
#print axioms LeanPoo.Evolution.admitOverlayCrossoverEdge_rejects_parentA_c4_violation
#print axioms LeanPoo.Evolution.admitOverlayCrossoverEdge_rejects_parentB_c4_violation

end Tests.EvolutionPrototypeExtension
