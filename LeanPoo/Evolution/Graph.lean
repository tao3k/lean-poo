/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Evolution Graph Interface (`LeanPoo.Evolution.Graph`).

  Pure, domain-agnostic Evolution Graph interface designed for external
  reasoning engines and agent runtimes (which own loop execution, branching
  heuristics, and stopping policies). `LeanPoo.Evolution.Graph` owns strictly
  the declarative graph data contract and Lean 4 kernel soundness theorems:

  1. `LineageNode`: a vertex in an evolution/reasoning lineage DAG carrying the
     immutable `kernelDigest`, the active JSON-POO `GenerationFloor`, the
     mutable `overlayPatch`, and the cumulative certified defect `archive`.
  2. `LineageEdge`: a directed transition `(fromId → toId)` carrying its
     `EvolutionStep` and reasoning rationale.
  3. `EvolutionGraph`: open lineage DAG with decidable edge certification
     (`edgeValid`), whole-graph certification (`allEdgesCertified`), single-edge
     admission (`admitEdge`), frontier projection (`frontierNodes`), and
     canonical `"leanpoo.evolution-graph.v1"` JSON export (`toJson`).
  4. Constructive kernel theorems:
     - `edgeValid_preserves_kernel_and_floor`: every certified edge preserves
       `kernelDigest` identically and strengthens `GenerationFloor` monotonically.
     - `lineagePath_monotone`: by structural induction over any certified path
       `root →* leaf`, kernel immutability and monotonic floor strengthening
       hold end-to-end.
     - `admitEdge_rejects_non_improved`: any proposed edge that fails the
       ratchet (`.kernelTampered`, `.weakened`, `.regressed`, `.unchanged`) is
       provably rejected before mutating the graph.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Evolution.Ratchet

namespace LeanPoo.Evolution

open Lean (Json)

/-! ## 1. Evolution Graph Data Interface -/

/-- One vertex in an evolution/reasoning lineage graph. Captures the immutable
kernel digest, the active JSON-POO prototype floor, the mutable overlay patch
at this generation, and the cumulative certified defect archive. -/
structure LineageNode where
  nodeId : String
  parentId? : Option String := none
  secondaryParentId? : Option String := none
  generation : Nat := 0
  reasoningTraceId : String := ""
  kernelDigest : String
  floor : GenerationFloor
  overlayPatch : Json := Json.mkObj []
  archive : List ArchiveRecord := []

/-- One directed reasoning-to-evolution transition in an `EvolutionGraph`. -/
structure LineageEdge where
  fromId : String
  toId : String
  rationale : String := ""
  step : EvolutionStep
  deriving Repr

/-- Pure declarative lineage DAG interface consumed by external reasoning
engines and agent runtimes (no embedded loop controller or stopping policy). -/
structure EvolutionGraph where
  rootId : String
  nodes : List LineageNode
  edges : List LineageEdge

/-- Lookup a `LineageNode` by `nodeId`. -/
def EvolutionGraph.findNode? (g : EvolutionGraph) (id : String) : Option LineageNode :=
  g.nodes.find? fun n => n.nodeId == id

/-- Decidable kernel certification of a single directed lineage edge:
1. Both endpoints exist in `g`,
2. `toNode.parentId? = some fromNode.nodeId` and `toNode.generation > fromNode.generation`,
3. `edge.step` matches `fromNode` and `toNode`'s kernel digests and JSON-POO floors,
4. `adjudicateEvolution edge.step == .improved`. -/
def EvolutionGraph.edgeValid (g : EvolutionGraph) (e : LineageEdge) : Bool :=
  match g.findNode? e.fromId, g.findNode? e.toId with
  | some u, some v =>
      ((v.parentId? == some u.nodeId) || (v.secondaryParentId? == some u.nodeId)) &&
      decide (u.generation < v.generation) &&
      (e.step.boundary.kernelDigestBefore == u.kernelDigest) &&
      (e.step.boundary.kernelDigestAfter == v.kernelDigest) &&
      (e.step.floorBefore == u.floor) &&
      (e.step.floorAfter == v.floor) &&
      (adjudicateEvolution e.step == .improved)
  | _, _ => false

/-- Every edge in the evolution graph is kernel-certified. -/
def EvolutionGraph.allEdgesCertified (g : EvolutionGraph) : Bool :=
  g.edges.all fun e => g.edgeValid e

/-! ## 2. Constructive Evolution Graph Soundness Theorems -/

/-- **Single-Edge Soundness**: any kernel-certified lineage edge from `u` to `v`
preserves the immutable kernel digest identically and monotonically strengthens
the JSON-POO prototype floor (`u.floor ≤ v.floor`). -/
theorem edgeValid_preserves_kernel_and_floor
    (g : EvolutionGraph) (e : LineageEdge) (u v : LineageNode)
    (hU : g.findNode? e.fromId = some u)
    (hV : g.findNode? e.toId = some v)
    (hValid : g.edgeValid e = true) :
    v.kernelDigest = u.kernelDigest ∧ u.floor.monotoneLe v.floor = true := by
  unfold EvolutionGraph.edgeValid at hValid
  rw [hU, hV] at hValid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨⟨_, _⟩, hDigBefore⟩, hDigAfter⟩, hFlBefore⟩, hFlAfter⟩, hImp⟩
  have ⟨hIntact, hMono, _, _, _⟩ := adjudicateEvolution_improved_guarantees e.step hImp
  have hDigEq : e.step.boundary.kernelDigestBefore = e.step.boundary.kernelDigestAfter := by
    unfold KernelBoundary.isIntact at hIntact
    simp only [Bool.and_eq_true, beq_iff_eq] at hIntact
    exact hIntact.1.2
  refine ⟨?_, ?_⟩
  · rw [← hDigAfter, ← hDigEq, hDigBefore]
  · rw [← hFlBefore, ← hFlAfter]
    exact hMono

/-- Certified path relation inside an `EvolutionGraph` from `start` to `finish`. -/
inductive CertifiedLineagePath (g : EvolutionGraph) : LineageNode → LineageNode → Prop where
  | refl (n : LineageNode) : CertifiedLineagePath g n n
  | step (u v w : LineageNode) (e : LineageEdge)
      (hU : g.findNode? e.fromId = some u)
      (hV : g.findNode? e.toId = some v)
      (hValid : g.edgeValid e = true)
      (hRest : CertifiedLineagePath g v w) :
      CertifiedLineagePath g u w

/-- **Multi-Hop Lineage Monotonicity Theorem**: along ANY certified path
`root →* leaf` in an `EvolutionGraph`, the immutable kernel digest is preserved
identically and the JSON-POO prototype floor strengthens monotonically
(`root.floor ≤ leaf.floor`). -/
theorem lineagePath_monotone (g : EvolutionGraph) {u w : LineageNode}
    (hPath : CertifiedLineagePath g u w) :
    w.kernelDigest = u.kernelDigest ∧ u.floor.monotoneLe w.floor = true := by
  induction hPath with
  | refl n =>
      exact ⟨rfl, GenerationFloor.monotoneLe_refl n.floor⟩
  | step u v w e hU hV hValid _ ih =>
      have ⟨hDigUV, hMonoUV⟩ := edgeValid_preserves_kernel_and_floor g e u v hU hV hValid
      have ⟨hDigVW, hMonoVW⟩ := ih
      exact ⟨hDigVW.trans hDigUV, GenerationFloor.monotoneLe_trans hMonoUV hMonoVW⟩

/-! ## 3. Kernel-Guarded Edge Admission (`admitEdge`) -/

/-- Outcome of proposing one `(childNode, edge)` extension to an
`EvolutionGraph` from an external reasoning engine or agent runtime. -/
inductive AdmissionResult where
  | admitted (updatedGraph : EvolutionGraph)
  | rejected (verdict : EvolutionVerdict) (reason : String)

/-- Attempt to admit one candidate lineage extension `(child, edge)` into `g`.
Rejects duplicate IDs, missing parents, mismatched digests/floors, kernel
tampering, floor weakening, archive regressions, and vacuous churn. -/
def EvolutionGraph.admitEdge (g : EvolutionGraph) (child : LineageNode) (e : LineageEdge) :
    AdmissionResult :=
  match g.findNode? e.fromId with
  | none => .rejected .regressed s!"missing parent lineage node '{e.fromId}'"
  | some parent =>
      if (g.findNode? child.nodeId).isSome then
        .rejected .unchanged s!"duplicate lineage node '{child.nodeId}'"
      else
        let v := adjudicateEvolution e.step
        if v != .improved then
          .rejected v s!"evolution ratchet rejected edge to '{child.nodeId}' with verdict '{v.label}'"
        else if e.toId != child.nodeId ||
            child.parentId? != some parent.nodeId ||
            !(parent.generation < child.generation) ||
            e.step.boundary.kernelDigestBefore != parent.kernelDigest ||
            e.step.boundary.kernelDigestAfter != child.kernelDigest ||
            e.step.floorBefore != parent.floor ||
            e.step.floorAfter != child.floor then
          .rejected .regressed s!"lineage metadata mismatch for edge to '{child.nodeId}'"
        else
          .admitted
            { g with
              nodes := g.nodes ++ [child]
              edges := g.edges ++ [e] }

/-- **Kernel Admission Guard Theorem**: whenever `adjudicateEvolution e.step ≠ .improved`
(e.g. `.kernelTampered`, `.weakened`, `.regressed`, or `.unchanged`),
`admitEdge` NEVER admits the extension into the `EvolutionGraph`. -/
theorem admitEdge_rejects_non_improved
    (g : EvolutionGraph) (child : LineageNode) (e : LineageEdge)
    (hNotImp : adjudicateEvolution e.step ≠ .improved) :
    ∀ g', g.admitEdge child e ≠ .admitted g' := by
  intro g' hAdm
  unfold EvolutionGraph.admitEdge at hAdm
  cases hPar : g.findNode? e.fromId with
  | none => rw [hPar] at hAdm; cases hAdm
  | some parent =>
      rw [hPar] at hAdm
      dsimp only at hAdm
      split at hAdm
      · cases hAdm
      · have hNe : (adjudicateEvolution e.step != .improved) = true := by
          simp [bne_iff_ne, hNotImp]
        simp [hNe] at hAdm

/-! ## 4. Frontier Projection & Canonical JSON Graph Export -/

/-- Return the leaf frontier nodes (nodes with no outgoing edges) so external
reasoning engines can choose where to branch next. -/
def EvolutionGraph.frontierNodes (g : EvolutionGraph) : List LineageNode :=
  g.nodes.filter fun n => !(g.edges.any fun e => e.fromId == n.nodeId)

/-- Canonical `"leanpoo.evolution-graph.v1"` JSON representation for external
reasoning engines, Quint schedulers, and agent runtimes. -/
def EvolutionGraph.toJson (g : EvolutionGraph) : Json :=
  Json.mkObj
    [ ("schema", .str "leanpoo.evolution-graph.v1"),
      ("rootId", .str g.rootId),
      ("nodeCount", Lean.toJson g.nodes.length),
      ("edgeCount", Lean.toJson g.edges.length),
      ("allEdgesCertified", Lean.toJson g.allEdgesCertified),
      ("frontierIds", .arr (g.frontierNodes.map fun n => Json.str n.nodeId).toArray),
      ("nodes", .arr (g.nodes.map fun n =>
        let baseFields :=
          [ ("nodeId", .str n.nodeId),
            ("parentId", match n.parentId? with | some p => .str p | none => .null),
            ("generation", Lean.toJson n.generation),
            ("reasoningTraceId", .str n.reasoningTraceId),
            ("kernelDigest", .str n.kernelDigest),
            ("floor", n.floor.toJson),
            ("overlayPatch", n.overlayPatch),
            ("archive", .arr (n.archive.map ArchiveRecord.toJson).toArray),
            ("minDepth", Lean.toJson n.floor.minDepth),
            ("minExpanded", Lean.toJson n.floor.minExpanded),
            ("minHeldOut", Lean.toJson n.floor.minHeldOut),
            ("requiredPrototypes", .arr (n.floor.requiredPrototypes.map Json.str).toArray),
            ("archiveSize", Lean.toJson n.archive.length) ]
        let fields :=
          match n.secondaryParentId? with
          | some sp => baseFields ++ [("secondaryParentId", .str sp)]
          | none => baseFields
        Json.mkObj fields).toArray),
      ("edges", .arr (g.edges.map fun e =>
        Json.mkObj
          [ ("fromId", .str e.fromId),
            ("toId", .str e.toId),
            ("rationale", .str e.rationale),
            ("valid", Lean.toJson (g.edgeValid e)),
            ("step", e.step.toJson) ]).toArray) ]

end LeanPoo.Evolution
