/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Top-Level `LeanPoo.Evolution` Umbrella Module.

  Peer core module to `LeanPoo.Challenge`, `LeanPoo.Business`, `LeanPoo.Quint`,
  and `LeanPoo.Verification`, exposing the pure Evolution Graph interface for
  external reasoning engines and agent runtimes (which own loop execution and
  stopping policies):
  - `LeanPoo.Evolution.Ratchet`: immutable `KernelBoundary`, monotonic
    JSON-POO `GenerationFloor`, append-only certified defect archive, and
    multi-round inductive ratchet soundness (`evolutionChain_monotone`).
  - `LeanPoo.Evolution.Graph`: pure `EvolutionGraph` lineage DAG interface
    (`LineageNode`, `LineageEdge`, `admitEdge`, `frontierNodes`,
    `"leanpoo.evolution-graph.v1"`) and multi-hop path monotonicity
    (`lineagePath_monotone`).
  - `LeanPoo.Evolution.OverlayBridge`: C4 `jsonCheckedMergeE` to `EvolutionStep`
    bridge (`extractGenerationFloorE`, `evaluateOverlayTransition`,
    `admitOverlayEdge`) with kernel non-bypassability proofs.
  - `LeanPoo.Evolution.JsonCodec`: pure open JSON decoders for steps, C4 overlay
    probes, and complete `EvolutionGraph` payloads.
  - `LeanPoo.Evolution.Frontier`: join-semilattice branch recombination
    (`GenerationFloor.join`, `admitCrossoverEdge`) and fail-closed certified
    multi-axis Pareto frontier (`certifiedParetoFrontier`).
  - `LeanPoo.Evolution.PrototypeExtension`: homomorphic multi-delta C4 overlay
    chains (`composeOverlayChainE`, `evaluateOverlayChainTransition`) and
    concrete dual-parent C4 overlay crossover (`evaluateOverlayCrossover`,
    `admitOverlayCrossoverEdge`).
  - `LeanPoo.Evolution.AdaptiveRegistry`: monotonic dynamic C3/C4
    `PrototypeRegistry` (`registerPrototypeE`, `materializePrototypeE`,
    `evaluateRegistryOverlayTransition`, `admitRegistryExtensionEdge`) with
    sealed-prototype immutability, C4 refinement soundness, and ancestry
    non-bypassability theorems.
  - `LeanPoo.Evolution.VariantAlgebra`: ancestry-locked parametric `$variants`
    sweep expansion (`expandRegistryVariantsE`) and dual-parent C3/C4 registry
    diamond crossover (`evaluateRegistryCrossover`,
    `admitRegistryCrossoverEdge`).
  - `LeanPoo.Evolution.SweepAdmission`: atomic multi-branch `$variants` graph
    admission (`admitRegistryVariantSweep`), monotonic prototype sealing
    (`sealRegistryPrototypeE`), and lossless registry reflection
    (`registrySummaryJson`).
  - `LeanPoo.Evolution.LineageAudit`: monotonic registry refinement preorder
    (`registryRefines`, `diffRegistriesJson`) and tamper-evident provenance
    certificates (`LineageCertificate`, `extractLineageCertificateE`).
  - `LeanPoo.Evolution.ReasoningProtocol`: open declarative proposal and
    structured feedback protocol (`"leanpoo.reasoning-proposal.v1"`,
    `"leanpoo.reasoning-feedback.v1"`, `FeedbackCode`, `applyReasoningProposal`)
    with constructive transactional rollback and unconditional refinement
    theorems for external AI agentic labs, KONT, and AMRR runtimes.
  - `LeanPoo.Evolution.Transaction`: open multi-proposal transactional batch
    execution (`.atomic` rollback vs `.bestEffort` per-step ledger) and
    deterministic trajectory replay certification (`"leanpoo.reasoning-batch.v1"`,
    `applyProposalBatch`, `verifyTrajectoryReplayE`).
  - `LeanPoo.Evolution.Checkpoint`: keyless 128-bit digest-bound checkpoints
    (`"leanpoo.evolution-checkpoint.v1"`, `createCheckpointE`,
    `verifyCheckpointE`, `replayFromCheckpointE`) for offline-verifiable
    cross-session continuity across external AI agentic labs, KONT, and AMRR.
  - `LeanPoo.Evolution.Reconciliation`: kernel-certified checkpoint diffing
    (`"leanpoo.checkpoint-diff.v1"`, `diffCheckpointsE`) and conflict-free
    multi-branch federated reconciliation (`reconcileRegistriesE`,
    `reconcileGraphsE`, `reconcileCheckpointsE`) with constructive joint
    refinement theorems.
  - `LeanPoo.Evolution.ReleaseGate`: proved declarative release-gate decision
    policy (`"leanpoo.release-policy.v1"`, `"leanpoo.release-verdict.v1"`,
    `evaluateReleaseGateE`, `reconcileAndGateE`) with constructive Lean 4
    soundness, kernel-pinning, seal-enforcement, and baseline non-regression
    theorems.
-/

import LeanPoo.Evolution.Ratchet
import LeanPoo.Evolution.Graph
import LeanPoo.Evolution.OverlayBridge
import LeanPoo.Evolution.JsonCodec
import LeanPoo.Evolution.Frontier
import LeanPoo.Evolution.PrototypeExtension
import LeanPoo.Evolution.AdaptiveRegistry
import LeanPoo.Evolution.VariantAlgebra
import LeanPoo.Evolution.SweepAdmission
import LeanPoo.Evolution.LineageAudit
import LeanPoo.Evolution.ReasoningProtocol
import LeanPoo.Evolution.Transaction
import LeanPoo.Evolution.Checkpoint
import LeanPoo.Evolution.Reconciliation
import LeanPoo.Evolution.ReleaseGate
