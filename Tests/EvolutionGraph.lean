/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Tests for Top-Level `LeanPoo.Evolution` (`Ratchet` + `Graph`) and
  `"monotonic-evolution"` integration in `LeanPoo.Challenge.Extensions`.

  Proves strictly inside the Lean 4 kernel (`0 sorryAx`, `0 Lean.ofReduceBool`):
  1. Tampering with the immutable `KernelBoundary` is unconditionally rejected
     as `.kernelTampered` (both in single-step adjudication and `admitEdge`).
  2. Weakening the mutable JSON-POO `GenerationFloor` is rejected as `.weakened`.
  3. Regressing a previously archived defect or injecting an uncertified witness
     is rejected as `.regressed`; vacuous churn is rejected as `.unchanged`.
  4. A multi-hop `EvolutionGraph` (`root → gen1 → gen2`) certifies every edge,
     preserves the immutable kernel digest end-to-end, and monotonically
     strengthens `GenerationFloor` via `lineagePath_monotone` and
     `evolutionChain_monotone`.
  5. Canonical `"leanpoo.evolution-graph.v1"` export and dynamic JSON-POO
     `prototypes+: ["monotonic-evolution"]` scheduling both succeed cleanly.
-/

import LeanPoo.Evolution
import LeanPoo.Challenge.Extensions
import LeanPoo.Challenge.JsonSchedule

namespace Tests.EvolutionGraph

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.Challenge

private def kernelSha : String := "sha256:lean4-kernel-v1"

private def floorGen0 : GenerationFloor :=
  { minDepth := 4
    minExpanded := 128
    minHeldOut := 2
    requiredPrototypes := ["non-vacuity", "backward-refute", "mutation-challenge"] }

private def floorGen1 : GenerationFloor :=
  { minDepth := 6
    minExpanded := 256
    minHeldOut := 3
    requiredPrototypes :=
      ["non-vacuity", "backward-refute", "mutation-challenge", "non-interference"] }

private def floorGen2 : GenerationFloor :=
  { minDepth := 8
    minExpanded := 512
    minHeldOut := 4
    requiredPrototypes :=
      ["non-vacuity", "backward-refute", "mutation-challenge",
       "non-interference", "witness-replay"] }

private def stepTampered : EvolutionStep :=
  { generation := 1
    boundary :=
      { kernelDigestBefore := kernelSha
        kernelDigestAfter := "sha256:tampered-adjudicator"
        sealedConstraintsPreserved := true }
    floorBefore := floorGen0
    floorAfter := floorGen1
    priorArchive := [{ defectId := "d0" }]
    newlyDiscovered := [{ defectId := "d1" }] }

private def stepWeakened : EvolutionStep :=
  { generation := 1
    boundary := { kernelDigestBefore := kernelSha, kernelDigestAfter := kernelSha }
    floorBefore := floorGen1
    floorAfter := { floorGen1 with minHeldOut := 1 }
    priorArchive := [{ defectId := "d0" }]
    newlyRepairedCount := 1 }

private def stepRegressed : EvolutionStep :=
  { generation := 1
    boundary := { kernelDigestBefore := kernelSha, kernelDigestAfter := kernelSha }
    floorBefore := floorGen0
    floorAfter := floorGen1
    priorArchive := [{ defectId := "d0", kernelCertified := true, eliminatedAfter := false }]
    newlyDiscovered := [{ defectId := "d1" }] }

private def stepUncertified : EvolutionStep :=
  { generation := 1
    boundary := { kernelDigestBefore := kernelSha, kernelDigestAfter := kernelSha }
    floorBefore := floorGen0
    floorAfter := floorGen0
    priorArchive := [{ defectId := "d0" }]
    newlyDiscovered := [{ defectId := "fake-llm-bug", kernelCertified := false }] }

private def stepUnchanged : EvolutionStep :=
  { generation := 1
    boundary := { kernelDigestBefore := kernelSha, kernelDigestAfter := kernelSha }
    floorBefore := floorGen0
    floorAfter := floorGen0
    priorArchive := [{ defectId := "d0" }] }

private def stepGen0To1 : EvolutionStep :=
  { generation := 1
    boundary := { kernelDigestBefore := kernelSha, kernelDigestAfter := kernelSha }
    floorBefore := floorGen0
    floorAfter := floorGen1
    priorArchive := [{ defectId := "d0" }]
    newlyDiscovered := [{ defectId := "d1-non-interference" }] }

private def stepGen1To2 : EvolutionStep :=
  { generation := 2
    boundary := { kernelDigestBefore := kernelSha, kernelDigestAfter := kernelSha }
    floorBefore := floorGen1
    floorAfter := floorGen2
    priorArchive := [{ defectId := "d0" }, { defectId := "d1-non-interference" }]
    newlyDiscovered := [{ defectId := "d2-host-replay" }]
    newlyRepairedCount := 1 }

private def nodeGen0 : LineageNode :=
  { nodeId := "root-g0"
    parentId? := none
    generation := 0
    reasoningTraceId := "trace-0"
    kernelDigest := kernelSha
    floor := floorGen0
    archive := [{ defectId := "d0" }] }

private def nodeGen1 : LineageNode :=
  { nodeId := "branch-g1"
    parentId? := some "root-g0"
    generation := 1
    reasoningTraceId := "trace-1-non-interference"
    kernelDigest := kernelSha
    floor := floorGen1
    overlayPatch := Json.mkObj [("prototypes+", .arr #[.str "non-interference"])]
    archive := [{ defectId := "d0" }, { defectId := "d1-non-interference" }] }

private def nodeGen2 : LineageNode :=
  { nodeId := "branch-g2"
    parentId? := some "branch-g1"
    generation := 2
    reasoningTraceId := "trace-2-witness-replay"
    kernelDigest := kernelSha
    floor := floorGen2
    overlayPatch := Json.mkObj [("prototypes+", .arr #[.str "witness-replay"])]
    archive := [{ defectId := "d0" }, { defectId := "d1-non-interference" }, { defectId := "d2-host-replay" }] }

private def edge01 : LineageEdge :=
  { fromId := "root-g0", toId := "branch-g1"
    rationale := "escalate to 2-safety non-interference after observing cross-tenant state coupling"
    step := stepGen0To1 }

private def edge12 : LineageEdge :=
  { fromId := "branch-g1", toId := "branch-g2"
    rationale := "raise held-out host replay floor to eliminate incomplete-patch bypass"
    step := stepGen1To2 }

private def baseGraph : EvolutionGraph :=
  { rootId := "root-g0", nodes := [nodeGen0], edges := [] }

private def certifiedGraph : EvolutionGraph :=
  { rootId := "root-g0"
    nodes := [nodeGen0, nodeGen1, nodeGen2]
    edges := [edge01, edge12] }

private def tamperedNode : LineageNode :=
  { nodeId := "evil-g1"
    parentId? := some "root-g0"
    generation := 1
    reasoningTraceId := "trace-tamper"
    kernelDigest := "sha256:tampered-adjudicator"
    floor := floorGen1 }

private def tamperedEdge : LineageEdge :=
  { fromId := "root-g0", toId := "evil-g1", rationale := "attempted kernel tamper", step := stepTampered }

theorem tampered_step_rejected :
    adjudicateEvolution stepTampered = .kernelTampered :=
  adjudicateEvolution_rejects_kernel_tampering stepTampered rfl

theorem weakened_step_rejected :
    adjudicateEvolution stepWeakened = .weakened :=
  adjudicateEvolution_rejects_weakening stepWeakened rfl rfl

theorem regressed_step_rejected :
    adjudicateEvolution stepRegressed ≠ .improved :=
  adjudicateEvolution_rejects_regression stepRegressed
    { defectId := "d0", kernelCertified := true, eliminatedAfter := false }
    (by simp [stepRegressed]) rfl

theorem uncertified_step_rejected :
    adjudicateEvolution stepUncertified ≠ .improved :=
  adjudicateEvolution_rejects_uncertified_witness stepUncertified
    { defectId := "fake-llm-bug", kernelCertified := false }
    (by simp [stepUncertified]) rfl

theorem graph_tampered_edge_rejected :
    ∀ g', baseGraph.admitEdge tamperedNode tamperedEdge ≠ .admitted g' :=
  admitEdge_rejects_non_improved baseGraph tamperedNode tamperedEdge
    (by dsimp only [tamperedEdge]; rw [tampered_step_rejected]; intro h; cases h)

theorem two_round_rsi_chain_monotone :
    kernelSha = kernelSha ∧ floorGen0.monotoneLe floorGen2 = true :=
  evolutionChain_monotone [stepGen0To1, stepGen1To2] kernelSha kernelSha floorGen0 floorGen2
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩⟩⟩

theorem certified_lineage_path_monotone :
    nodeGen2.kernelDigest = nodeGen0.kernelDigest ∧
    nodeGen0.floor.monotoneLe nodeGen2.floor = true := by
  have hPath : CertifiedLineagePath certifiedGraph nodeGen0 nodeGen2 :=
    .step nodeGen0 nodeGen1 nodeGen2 edge01 rfl rfl rfl
      (.step nodeGen1 nodeGen2 nodeGen2 edge12 rfl rfl rfl (.refl nodeGen2))
  exact lineagePath_monotone certifiedGraph hPath

-- Executable checks across all 5 ratchet verdicts, graph admission, and JSON export.
#guard adjudicateEvolution stepTampered == .kernelTampered
#guard adjudicateEvolution stepWeakened == .weakened
#guard adjudicateEvolution stepRegressed == .regressed
#guard adjudicateEvolution stepUncertified == .regressed
#guard adjudicateEvolution stepUnchanged == .unchanged
#guard adjudicateEvolution stepGen0To1 == .improved
#guard adjudicateEvolution stepGen1To2 == .improved
#guard certifiedGraph.allEdgesCertified == true
#guard (certifiedGraph.frontierNodes.map LineageNode.nodeId) == ["branch-g2"]
#guard (certifiedGraph.toJson.getObjValAs? String "schema").toOption == some "leanpoo.evolution-graph.v1"
#guard match baseGraph.admitEdge nodeGen1 edge01 with
  | .admitted g1 =>
      match g1.admitEdge nodeGen2 edge12 with
      | .admitted g2 => g2.allEdgesCertified && g2.nodes.length == 3 && g2.edges.length == 2
      | .rejected _ _ => false
  | .rejected _ _ => false
#guard match baseGraph.admitEdge tamperedNode tamperedEdge with
  | .rejected .kernelTampered _ => true
  | _ => false

private def targetWith (p : EvolutionProbe) : Target :=
  { name := "rsi-evolution-fixture"
    positiveWitnesses := [("ok", true)]
    evolutionProbes := [p] }

#guard (monotonicEvolutionStage.run {} (targetWith (EvolutionProbe.ofStep "tampered" stepTampered))).isPassed == false
#guard (monotonicEvolutionStage.run {} (targetWith (EvolutionProbe.ofStep "weakened" stepWeakened))).isPassed == false
#guard (monotonicEvolutionStage.run {} (targetWith (EvolutionProbe.ofStep "regressed" stepRegressed))).isPassed == false
#guard (monotonicEvolutionStage.run {} (targetWith (EvolutionProbe.ofStep "unchanged" stepUnchanged))).isPassed == false
#guard (monotonicEvolutionStage.run {} (targetWith (EvolutionProbe.ofStep "gen1" stepGen0To1))).isPassed == true
#guard (defaultScheduleRegistry.any fun kv => kv.1 == "monotonic-evolution") == true

#print axioms tampered_step_rejected
#print axioms weakened_step_rejected
#print axioms regressed_step_rejected
#print axioms uncertified_step_rejected
#print axioms graph_tampered_edge_rejected
#print axioms two_round_rsi_chain_monotone
#print axioms certified_lineage_path_monotone
#print axioms monotonicEvolutionStage_rejects_non_improved

end Tests.EvolutionGraph
