/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Tests for `LeanPoo.Evolution.Transaction` — open multi-proposal transactional
  sessions (`.atomic` rollback vs `.bestEffort` per-step ledger), deterministic
  trajectory replay certification (`verifyTrajectoryReplayE`), C11/JSON FFI
  roundtrip (`exportEvolutionApplyProposalBatch`), and axiom audit (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Evolution.Transaction
import LeanPoo.FFI.EvolutionExports

open Lean
open LeanPoo.Evolution
open LeanPoo.FFI

namespace Tests.EvolutionTransaction

private def baseProto : Json :=
  Json.mkObj
    [ ("maxDepth", Lean.toJson (12 : Nat)),
      ("maxExpanded", Lean.toJson (128 : Nat)),
      ("minHeldOut", Lean.toJson (4 : Nat)),
      ("prototypes", .arr #[.str "conservation"]) ]

private def mixinProto : Json :=
  Json.mkObj
    [ ("minHeldOut", Lean.toJson (5 : Nat)),
      ("prototypes", .arr #[.str "conservation", .str "ancestry-lock"]) ]

private def rootFloor : GenerationFloor :=
  { minDepth := 12,
    minExpanded := 128,
    minHeldOut := 4,
    requiredPrototypes := ["conservation"] }

private def rootGraph : EvolutionGraph :=
  { rootId := "root",
    nodes :=
      [ { nodeId := "root",
          generation := 0,
          kernelDigest := "sha256:tx-kernel-v1",
          floor := rootFloor } ],
    edges := [] }

private def baseReg : PrototypeRegistry :=
  match registerPrototypeE PrototypeRegistry.empty "base" baseProto true "init" with
  | .ok r1 =>
      match registerPrototypeE r1 "mixin" mixinProto true "init" with
      | .ok r2 => r2
      | .error _ => r1
  | .error _ => PrototypeRegistry.empty

private def propRegisterCand : ReasoningProposal :=
  { schema := reasoningProposalSchema,
    reasoningTraceId := "trace-tx-1",
    rationale := "register staging prototype",
    operation := .registerPrototype "staging-proto"
      (Json.mkObj [("extends", .str "base"), ("maxDepth", Lean.toJson (16 : Nat))]) false }

private def propSealCand : ReasoningProposal :=
  { schema := reasoningProposalSchema,
    reasoningTraceId := "trace-tx-2",
    rationale := "seal staging prototype",
    operation := .sealPrototype "staging-proto" }

private def propAdmitEdge : ReasoningProposal :=
  { schema := reasoningProposalSchema,
    reasoningTraceId := "trace-tx-3",
    rationale := "admit C3/C4 child edge",
    operation := .admitRegistryEdge "root" "child-1" "base" "child-proto"
      (Json.mkObj
        [ ("extends", .arr #[.str "base", .str "mixin"]),
          ("maxDepth", Lean.toJson (18 : Nat)),
          ("maxExpanded", Lean.toJson (256 : Nat)),
          ("minHeldOut", Lean.toJson (6 : Nat)) ])
      (Json.mkObj
        [ ("maxDepth", Lean.toJson (18 : Nat)),
          ("maxExpanded", Lean.toJson (256 : Nat)),
          ("minHeldOut", Lean.toJson (6 : Nat)) ])
      true
      [{ defectId := "d-tx-1", kernelCertified := true, eliminatedAfter := true }]
      0 }

private def propSealedAttack : ReasoningProposal :=
  { schema := reasoningProposalSchema,
    reasoningTraceId := "trace-tx-attack",
    rationale := "attempt to overwrite sealed base",
    operation := .registerPrototype "base" (Json.mkObj [("maxDepth", Lean.toJson (1 : Nat))]) false }

private def strHas (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

-- 1. Atomic batch commits all 3 valid proposals and emits LineageCertificate + registryRefines
#guard
  let batch : ProposalBatch :=
    { sessionId := "sess-atomic-ok",
      mode := .atomic,
      proposals := [propRegisterCand, propSealCand, propAdmitEdge] }
  let (out, gF, regF) := applyProposalBatch rootGraph baseReg batch "tx-test"
  out.committed &&
    out.appliedCount == 3 &&
    out.rejectedCount == 0 &&
    out.feedbacks.length == 3 &&
    out.certificate?.isSome &&
    out.nextContext?.isSome &&
    gF.nodes.length == 2 &&
    registryRefines baseReg regF

-- 2. Atomic batch rolls back ALL prior steps when step 3 attempts sealed overwrite
#guard
  let batch : ProposalBatch :=
    { sessionId := "sess-atomic-rollback",
      mode := .atomic,
      proposals := [propRegisterCand, propSealCand, propSealedAttack] }
  let (out, gF, regF) := applyProposalBatch rootGraph baseReg batch "tx-test"
  !out.committed &&
    out.appliedCount == 0 &&
    out.rejectedCount == 1 &&
    out.feedbacks.length == 3 &&
    (out.feedbacks.reverse.head?.map (·.code) == some .sealedViolation) &&
    gF.toJson.compress == rootGraph.toJson.compress &&
    regF.toJson.compress == baseReg.toJson.compress

-- 3. Best-effort batch admits lawful proposals and logs exact FeedbackCode for unlawful step
#guard
  let batch : ProposalBatch :=
    { sessionId := "sess-best-effort",
      mode := .bestEffort,
      proposals := [propRegisterCand, propSealedAttack, propSealCand, propAdmitEdge] }
  let (out, gF, regF) := applyProposalBatch rootGraph baseReg batch "tx-test"
  out.committed &&
    out.appliedCount == 3 &&
    out.rejectedCount == 1 &&
    out.feedbacks.length == 4 &&
    gF.nodes.length == 2 &&
    registryRefines baseReg regF

-- 4. Wrong batch schema fails closed with exact rollback
#guard
  let badBatch : ProposalBatch :=
    { schema := "leanpoo.reasoning-batch.v999",
      sessionId := "sess-bad-schema",
      mode := .atomic,
      proposals := [propRegisterCand] }
  let (out, gF, regF) := applyProposalBatch rootGraph baseReg badBatch "tx-test"
  !out.committed &&
    (out.feedbacks.head?.map (·.code) == some .invalidSchema) &&
    gF.toJson.compress == rootGraph.toJson.compress &&
    regF.toJson.compress == baseReg.toJson.compress

-- 5. Deterministic trajectory replay succeeds on lawful AMRR/KONT trajectory
#guard
  match verifyTrajectoryReplayE rootGraph baseReg "amrr-traj-ok"
          [propRegisterCand, propSealCand, propAdmitEdge] "replay" with
  | .ok (out, gF, regF) =>
      out.committed && out.appliedCount == 3 && gF.edges.length == 1 && registryRefines baseReg regF
  | .error _ => false

-- 6. Deterministic trajectory replay fails closed on tampered trajectory
#guard
  match verifyTrajectoryReplayE rootGraph baseReg "amrr-traj-tampered"
          [propRegisterCand, propSealedAttack] "replay" with
  | .ok _ => false
  | .error msg => strHas msg "sealed-violation" && strHas msg "trace-tx-attack"

-- 7. Lossless ProposalBatch JSON codec roundtrip
#guard
  let batch : ProposalBatch :=
    { sessionId := "sess-codec",
      mode := .bestEffort,
      proposals := [propRegisterCand, propSealCand] }
  match decodeProposalBatchE batch.toJson "codec" with
  | .ok b2 =>
      b2.schema == proposalBatchSchema &&
      b2.sessionId == "sess-codec" &&
      b2.mode == .bestEffort &&
      b2.proposals.length == 2
  | .error _ => false

-- 8. Direct Lean FFI JSON roundtrip via `exportEvolutionApplyProposalBatch`
#guard
  let batch : ProposalBatch :=
    { sessionId := "sess-ffi-atomic",
      mode := .atomic,
      proposals := [propRegisterCand, propSealCand, propAdmitEdge] }
  let req := Json.mkObj
    [ ("graph", rootGraph.toJson),
      ("registry", baseReg.toJson),
      ("batch", batch.toJson) ]
  match Json.parse (exportEvolutionApplyProposalBatch req.compress) with
  | .ok resp =>
      match resp.getObjValAs? Bool "ok", resp.getObjValAs? Bool "committed",
            resp.getObjValAs? Nat "appliedCount", resp.getObjValAs? Nat "rejectedCount" with
      | .ok true, .ok true, .ok 3, .ok 0 => true
      | _, _, _, _ => false
  | .error _ => false

-- 9. Axiom audit for all constructive theorems (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`)
#print axioms LeanPoo.Evolution.runAtomicProposals_refines
#print axioms LeanPoo.Evolution.runBestEffortProposals_refines
#print axioms LeanPoo.Evolution.applyProposalBatch_rejects_wrong_schema
#print axioms LeanPoo.Evolution.applyProposalBatch_atomic_rollback_on_reject
#print axioms LeanPoo.Evolution.applyProposalBatch_refines_registry
#print axioms LeanPoo.Evolution.applyProposalBatch_empty_preserves_state
#print axioms LeanPoo.Evolution.verifyTrajectoryReplayE_refines_registry

end Tests.EvolutionTransaction
