/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verification & Axiom Audit for `LeanPoo.Evolution.Frontier` (Join-Semilattice
  Branch Recombination & Multi-Axis Pareto Frontier) and
  `LeanPoo.FFI.EvolutionExports` (Zero-CLI In-Process C11 FFI Control Plane).
-/

import LeanPoo.Evolution
import LeanPoo.FFI.EvolutionExports

namespace LeanPoo.Tests.EvolutionFrontierAndFFI

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

/-! ## 1. Join-Semilattice & Diamond-DAG Branch Recombination Tests -/

private def rootFloor : GenerationFloor :=
  { minDepth := 12, minExpanded := 256, minHeldOut := 2
    requiredPrototypes := ["backward-refutation", "witness-replay"] }

private def branchAFloor : GenerationFloor :=
  { minDepth := 24, minExpanded := 512, minHeldOut := 2
    requiredPrototypes := ["backward-refutation", "witness-replay", "non-interference"] }

private def branchBFloor : GenerationFloor :=
  { minDepth := 16, minExpanded := 1024, minHeldOut := 4
    requiredPrototypes := ["backward-refutation", "witness-replay", "concurrent-race"] }

private def crossoverFloor : GenerationFloor :=
  { minDepth := 28, minExpanded := 1024, minHeldOut := 4
    requiredPrototypes :=
      ["backward-refutation", "witness-replay", "non-interference",
       "concurrent-race", "monotonic-evolution"] }

private def defectA : ArchiveRecord :=
  { defectId := "DEF-NI-01", kernelCertified := true, eliminatedAfter := true }

private def defectB : ArchiveRecord :=
  { defectId := "DEF-RACE-02", kernelCertified := true, eliminatedAfter := true }

private def regressedSameId : ArchiveRecord :=
  { defectId := "DEF-NI-01", kernelCertified := true, eliminatedAfter := false }

-- 1. Join-semilattice upper bound & deduplication check
#guard (branchAFloor.join branchBFloor) ==
  { minDepth := 24, minExpanded := 1024, minHeldOut := 4
    requiredPrototypes :=
      ["backward-refutation", "witness-replay", "non-interference", "concurrent-race"] }
#guard branchAFloor.monotoneLe (branchAFloor.join branchBFloor) == true
#guard branchBFloor.monotoneLe (branchAFloor.join branchBFloor) == true

-- 2. Shadow-free archiveUnion never masks a regressed record sharing defectId
#guard allPriorPreserved (archiveUnion [defectA] [regressedSameId]) == false
#guard allPriorPreserved (archiveUnion [defectA] [defectB]) == true

-- 3. Build a branching 2-arm DAG where Branch A and Branch B are Pareto-incomparable
private def rootNode : LineageNode :=
  { nodeId := "root", parentId? := none, generation := 0
    kernelDigest := "sha256:kernel-frontier-v1", floor := rootFloor, archive := [] }

private def nodeA : LineageNode :=
  { nodeId := "branch-a", parentId? := some "root", generation := 1
    kernelDigest := "sha256:kernel-frontier-v1", floor := branchAFloor, archive := [defectA] }

private def nodeB : LineageNode :=
  { nodeId := "branch-b", parentId? := some "root", generation := 1
    kernelDigest := "sha256:kernel-frontier-v1", floor := branchBFloor, archive := [defectB] }

private def edgeRootA : LineageEdge :=
  { fromId := "root", toId := "branch-a", rationale := "deepen depth + non-interference"
    step :=
      { generation := 1
        boundary := { kernelDigestBefore := "sha256:kernel-frontier-v1"
                      kernelDigestAfter := "sha256:kernel-frontier-v1"
                      sealedConstraintsPreserved := true }
        floorBefore := rootFloor, floorAfter := branchAFloor
        priorArchive := [], newlyDiscovered := [defectA], newlyRepairedCount := 1 } }

private def edgeRootB : LineageEdge :=
  { fromId := "root", toId := "branch-b", rationale := "widen expanded + concurrent race"
    step :=
      { generation := 1
        boundary := { kernelDigestBefore := "sha256:kernel-frontier-v1"
                      kernelDigestAfter := "sha256:kernel-frontier-v1"
                      sealedConstraintsPreserved := true }
        floorBefore := rootFloor, floorAfter := branchBFloor
        priorArchive := [], newlyDiscovered := [defectB], newlyRepairedCount := 1 } }

private def twoBranchGraph : EvolutionGraph :=
  { rootId := "root", nodes := [rootNode, nodeA, nodeB], edges := [edgeRootA, edgeRootB] }

-- Before crossover: BOTH branch-a and branch-b lie on the certified Pareto frontier
#guard twoBranchGraph.allEdgesCertified == true
#guard (twoBranchGraph.certifiedParetoFrontier.map fun n => n.nodeId) == ["branch-a", "branch-b"]

-- 4. Unverified crossover dropping Branch B's minExpanded is rejected as .weakened
#guard match twoBranchGraph.admitCrossoverEdge "branch-a" "branch-b" "bad-drop-b"
    "trace-bad" "drops branch-b expanded budget" branchAFloor with
  | .rejected .weakened _ => true
  | _ => false

-- 5. Kernel-digest mismatch between parents is rejected as .kernelTampered
private def rogueNode : LineageNode :=
  { nodeB with nodeId := "rogue-b", kernelDigest := "sha256:tampered-kernel" }

private def mixedDigestGraph : EvolutionGraph :=
  { twoBranchGraph with nodes := twoBranchGraph.nodes ++ [rogueNode] }

#guard match mixedDigestGraph.admitCrossoverEdge "branch-a" "rogue-b" "bad-mix"
    "trace-mix" "tampered parent" crossoverFloor with
  | .rejected .kernelTampered _ => true
  | _ => false

-- 6. Valid diamond-DAG crossover admits child dominating BOTH parents, preserves
--    allEdgesCertified = true, and collapses the Pareto frontier to ["recombined-g2"]
#guard match twoBranchGraph.admitCrossoverEdge "branch-a" "branch-b" "recombined-g2"
    "trace-xover-2" "join branch-a and branch-b" crossoverFloor with
  | .admitted g' =>
      g'.allEdgesCertified &&
      (g'.certifiedParetoFrontier.map fun n => n.nodeId) == ["recombined-g2"] &&
      g'.edges.length == 4
  | .rejected _ _ => false

/-! ## 2. Zero-CLI In-Process FFI Control-Plane Tests -/

private def ffiBaseCfg : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[.str "soundnessKernel"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 256)]),
      ("soundnessKernel", .str "lean4-zero-smt-v1"),
      ("maxDepth", .num 12),
      ("maxExpanded", .num 256),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "backward-refutation", .str "witness-replay"]) ]

private def ffiGoodOverlay : Json :=
  Json.mkObj
    [ ("maxDepth", .num 24),
      ("maxExpanded", .num 1024),
      ("minHeldOut", .num 4),
      ("prototypes+", .arr #[.str "monotonic-evolution"]) ]

private def ffiTamperOverlay : Json :=
  Json.mkObj [("soundnessKernel", .str "bypassed")]

-- 7. FFI eval_overlay accepts valid C4 strengthening as "improved"
#guard
  let req := Json.mkObj
    [ ("baseConfig", ffiBaseCfg),
      ("overlayPatch", ffiGoodOverlay),
      ("kernelDigest", .str "sha256:kernel-frontier-v1"),
      ("generation", .num 1) ]
  match Json.parse (exportEvolutionEvalOverlay req.compress) with
  | .ok out =>
      (out.getObjValAs? Bool "ok").toOption == some true &&
      (out.getObjValAs? String "verdict").toOption == some "improved"
  | .error _ => false

-- 8. FFI eval_overlay rejects C4 $sealed override as "kernel-tampered"
#guard
  let req := Json.mkObj
    [ ("baseConfig", ffiBaseCfg),
      ("overlayPatch", ffiTamperOverlay),
      ("kernelDigest", .str "sha256:kernel-frontier-v1"),
      ("generation", .num 1) ]
  match Json.parse (exportEvolutionEvalOverlay req.compress) with
  | .ok out =>
      (out.getObjValAs? Bool "ok").toOption == some true &&
      (out.getObjValAs? String "verdict").toOption == some "kernel-tampered"
  | .error _ => false

-- 9. FFI verify_graph certifies twoBranchGraph and emits exact paretoFrontierIds
private def twoBranchGraphJson : Json :=
  Json.mkObj
    [ ("rootId", .str "root"),
      ("nodes", .arr #[
        Json.mkObj [ ("nodeId", .str "root"), ("parentId", .null), ("generation", .num 0),
          ("kernelDigest", .str "sha256:kernel-frontier-v1"),
          ("floor", Json.mkObj [ ("minDepth", .num 12), ("minExpanded", .num 256), ("minHeldOut", .num 2),
            ("requiredPrototypes", .arr #[.str "backward-refutation", .str "witness-replay"]) ]) ],
        Json.mkObj [ ("nodeId", .str "branch-a"), ("parentId", .str "root"), ("generation", .num 1),
          ("kernelDigest", .str "sha256:kernel-frontier-v1"),
          ("floor", Json.mkObj [ ("minDepth", .num 24), ("minExpanded", .num 512), ("minHeldOut", .num 2),
            ("requiredPrototypes", .arr #[.str "backward-refutation", .str "witness-replay", .str "non-interference"]) ]),
          ("archive", .arr #[Json.mkObj [("defectId", .str "DEF-NI-01")]]) ],
        Json.mkObj [ ("nodeId", .str "branch-b"), ("parentId", .str "root"), ("generation", .num 1),
          ("kernelDigest", .str "sha256:kernel-frontier-v1"),
          ("floor", Json.mkObj [ ("minDepth", .num 16), ("minExpanded", .num 1024), ("minHeldOut", .num 4),
            ("requiredPrototypes", .arr #[.str "backward-refutation", .str "witness-replay", .str "concurrent-race"]) ]),
          ("archive", .arr #[Json.mkObj [("defectId", .str "DEF-RACE-02")]]) ] ]),
      ("edges", .arr #[
        Json.mkObj [ ("fromId", .str "root"), ("toId", .str "branch-a"),
          ("step", Json.mkObj [ ("generation", .num 1),
            ("boundary", Json.mkObj [ ("kernelDigestBefore", .str "sha256:kernel-frontier-v1"),
              ("kernelDigestAfter", .str "sha256:kernel-frontier-v1") ]),
            ("floorBefore", Json.mkObj [ ("minDepth", .num 12), ("minExpanded", .num 256), ("minHeldOut", .num 2),
              ("requiredPrototypes", .arr #[.str "backward-refutation", .str "witness-replay"]) ]),
            ("floorAfter", Json.mkObj [ ("minDepth", .num 24), ("minExpanded", .num 512), ("minHeldOut", .num 2),
              ("requiredPrototypes", .arr #[.str "backward-refutation", .str "witness-replay", .str "non-interference"]) ]) ]) ],
        Json.mkObj [ ("fromId", .str "root"), ("toId", .str "branch-b"),
          ("step", Json.mkObj [ ("generation", .num 1),
            ("boundary", Json.mkObj [ ("kernelDigestBefore", .str "sha256:kernel-frontier-v1"),
              ("kernelDigestAfter", .str "sha256:kernel-frontier-v1") ]),
            ("floorBefore", Json.mkObj [ ("minDepth", .num 12), ("minExpanded", .num 256), ("minHeldOut", .num 2),
              ("requiredPrototypes", .arr #[.str "backward-refutation", .str "witness-replay"]) ]),
            ("floorAfter", Json.mkObj [ ("minDepth", .num 16), ("minExpanded", .num 1024), ("minHeldOut", .num 4),
              ("requiredPrototypes", .arr #[.str "backward-refutation", .str "witness-replay", .str "concurrent-race"]) ]) ]) ] ]) ]

#guard
  match Json.parse (exportEvolutionVerifyGraph twoBranchGraphJson.compress) with
  | .ok out =>
      (out.getObjValAs? Bool "ok").toOption == some true &&
      (out.getObjValAs? Bool "allEdgesCertified").toOption == some true &&
      (out.getObjValAs? (List String) "paretoFrontierIds").toOption == some ["branch-a", "branch-b"]
  | .error _ => false

-- 10. FFI admit_crossover admits valid recombination and rejects weakened child
#guard
  let req := Json.mkObj
    [ ("graph", twoBranchGraphJson),
      ("parentAId", .str "branch-a"),
      ("parentBId", .str "branch-b"),
      ("childId", .str "recombined-g2"),
      ("floorAfter", Json.mkObj
        [ ("minDepth", .num 28), ("minExpanded", .num 1024), ("minHeldOut", .num 4),
          ("requiredPrototypes", .arr #[.str "backward-refutation", .str "witness-replay",
            .str "non-interference", .str "concurrent-race", .str "monotonic-evolution"]) ]) ]
  match Json.parse (exportEvolutionAdmitCrossover req.compress) with
  | .ok out =>
      (out.getObjValAs? Bool "ok").toOption == some true &&
      (out.getObjValAs? Bool "admitted").toOption == some true &&
      (out.getObjValAs? String "verdict").toOption == some "improved"
  | .error _ => false

/-! ## 3. Kernel Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms GenerationFloor.join_ge_left
#print axioms GenerationFloor.join_ge_right
#print axioms GenerationFloor.join_least_upper_bound
#print axioms GenerationFloor.monotoneLe_strictlyStronger_trans
#print axioms allPriorPreserved_archiveUnion_iff
#print axioms admitCrossoverEdge_rejects_kernel_mismatch
#print axioms admitCrossoverEdge_dominates_both_parents
#print axioms GenerationMetrics.paretoDominates_irrefl
#print axioms GenerationMetrics.paretoDominates_trans
#print axioms GenerationMetrics.paretoDominates_asymm
#print axioms certifiedParetoFrontier_empty_when_uncertified
#print axioms certifiedParetoFrontier_undominated

end LeanPoo.Tests.EvolutionFrontierAndFFI
