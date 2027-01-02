/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verification Suite for `LeanPoo.Evolution.Checkpoint` and
  `LeanPoo.FFI.EvolutionCheckpointExports`.
-/

import LeanPoo.Evolution.Checkpoint
import LeanPoo.FFI.EvolutionCheckpointExports

namespace Tests.EvolutionCheckpoint

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def sampleFloor : GenerationFloor :=
  { minDepth := 4
    minExpanded := 32
    minHeldOut := 2
    requiredPrototypes := ["base-policy"] }

private def sampleRoot : LineageNode :=
  { nodeId := "root"
    generation := 0
    reasoningTraceId := "trace-root"
    kernelDigest := "kernel-sha256-cp-v1"
    floor := sampleFloor
    overlayPatch := Json.mkObj []
    archive := [] }

private def sampleGraph : EvolutionGraph :=
  { rootId := "root", nodes := [sampleRoot], edges := [] }

private def sampleBaseProto : Json :=
  Json.mkObj
    [ ("maxDepth", .num 4),
      ("maxExpanded", .num 32),
      ("minHeldOut", .num 2),
      ("$sealed", .arr #[.str "minHeldOut"]),
      ("prototypes+", .arr #[.str "base-policy"]) ]

private def sampleRegistry : PrototypeRegistry :=
  { entries := [("base-policy", sampleBaseProto)],
    sealedPrototypes := ["base-policy"] }

private def propRegister : ReasoningProposal :=
  { schema := reasoningProposalSchema
    reasoningTraceId := "trace-cp-1"
    operation := .registerPrototype
      "cp-proto-1"
      (Json.mkObj [("extends", .str "base-policy"), ("maxDepth", .num 12)])
      false }

private def propSeal : ReasoningProposal :=
  { schema := reasoningProposalSchema
    reasoningTraceId := "trace-cp-2"
    operation := .sealPrototype "cp-proto-1" }

private def propSealedAttack : ReasoningProposal :=
  { schema := reasoningProposalSchema
    reasoningTraceId := "trace-cp-attack"
    operation := .registerPrototype
      "base-policy"
      (Json.mkObj [("maxDepth", .num 1)])
      false }

/-! ## 1. Create, Verify & JSON Roundtrip -/

#guard
  match createCheckpointE "cp-0" "sess-0" sampleGraph sampleRegistry "test.create" with
  | .error _ => false
  | .ok cp =>
      match decodeEvolutionCheckpointE cp.toJson "test.decode" with
      | .error _ => false
      | .ok cp2 =>
          match verifyCheckpointE cp2 "test.verify" with
          | .error _ => false
          | .ok cert =>
              cp.schema == evolutionCheckpointSchema &&
              cp.checkpointDigest.length == 32 &&
              cp.checkpointDigest == cp2.checkpointDigest &&
              cert.kernelDigest == "kernel-sha256-cp-v1" &&
              cert.allEdgesCertified

/-! ## 2. Fail-Closed Tampered Digest Rejection -/

#guard
  match createCheckpointE "cp-0" "sess-0" sampleGraph sampleRegistry "test.create" with
  | .error _ => false
  | .ok cp =>
      let tampered : EvolutionCheckpoint := { cp with checkpointDigest := "00000000000000000000000000000000" }
      !(verifyCheckpointE tampered "test.tamper").isOk

/-! ## 3. Fail-Closed Tampered Registry (Forged Memory Attack) -/

#guard
  match createCheckpointE "cp-0" "sess-0" sampleGraph sampleRegistry "test.create" with
  | .error _ => false
  | .ok cp =>
      let forgedReg : PrototypeRegistry := { cp.registry with sealedPrototypes := [] }
      let forged : EvolutionCheckpoint := { cp with registry := forgedReg }
      !(verifyCheckpointE forged "test.forged").isOk

/-! ## 4. Fail-Closed Wrong Schema Rejection -/

#guard
  match createCheckpointE "cp-0" "sess-0" sampleGraph sampleRegistry "test.create" with
  | .error _ => false
  | .ok cp =>
      let badSchema : EvolutionCheckpoint := { cp with schema := "forged.schema.v0" }
      !(verifyCheckpointE badSchema "test.schema").isOk

/-! ## 5. Cross-Session Trajectory Replay from Checkpoint -/

#guard
  match createCheckpointE "cp-0" "sess-0" sampleGraph sampleRegistry "test.create" with
  | .error _ => false
  | .ok cp0 =>
      match replayFromCheckpointE cp0 "cp-1" "sess-1" [propRegister, propSeal] "test.replay" with
      | .error _ => false
      | .ok (out, cp1) =>
          out.committed &&
          out.appliedCount == 2 &&
          out.rejectedCount == 0 &&
          cp1.checkpointId == "cp-1" &&
          cp1.sessionId == "sess-1" &&
          cp1.kernelDigest == cp0.kernelDigest &&
          cp1.checkpointDigest != cp0.checkpointDigest &&
          registryRefines cp0.registry cp1.registry &&
          cp1.registry.isSealed "cp-proto-1" &&
          (verifyCheckpointE cp1 "test.verify-next").isOk

/-! ## 6. Cross-Session Replay Rejects Sealed-Overwrite Attack -/

#guard
  match createCheckpointE "cp-0" "sess-0" sampleGraph sampleRegistry "test.create" with
  | .error _ => false
  | .ok cp0 =>
      !(replayFromCheckpointE cp0 "cp-bad" "sess-bad" [propRegister, propSealedAttack] "test.bad").isOk

/-! ## 7. FFI Verify-Trajectory-Replay & Checkpoint JSON Roundtrip -/

#guard
  let createReq := Json.mkObj
    [ ("action", .str "create"),
      ("checkpointId", .str "ffi-cp-0"),
      ("sessionId", .str "ffi-sess-0"),
      ("graph", sampleGraph.toJson),
      ("registry", sampleRegistry.toJson) ]
  match Json.parse (exportEvolutionCheckpoint createReq.compress) with
  | .error _ => false
  | .ok createResp =>
      match createResp.getObjVal? "ok", createResp.getObjVal? "checkpoint" with
      | .ok (.bool true), .ok cpJson =>
          let replayReq := Json.mkObj
            [ ("action", .str "replay"),
              ("checkpoint", cpJson),
              ("nextCheckpointId", .str "ffi-cp-1"),
              ("nextSessionId", .str "ffi-sess-1"),
              ("proposals", .arr #[encodeReasoningProposalJson propRegister, encodeReasoningProposalJson propSeal]) ]
          match Json.parse (exportEvolutionCheckpoint replayReq.compress) with
          | .error _ => false
          | .ok repResp =>
              match repResp.getObjVal? "ok", repResp.getObjVal? "committed", repResp.getObjVal? "checkpoint" with
              | .ok (.bool true), .ok (.bool true), .ok cp1Json =>
                  let verReq := Json.mkObj [("action", .str "verify"), ("checkpoint", cp1Json)]
                  match Json.parse (exportEvolutionCheckpoint verReq.compress) with
                  | .ok verResp =>
                      match verResp.getObjVal? "ok", verResp.getObjVal? "valid" with
                      | .ok (.bool true), .ok (.bool true) => true
                      | _, _ => false
                  | .error _ => false
              | _, _, _ => false
      | _, _ => false

#guard
  let req := Json.mkObj
    [ ("graph", sampleGraph.toJson),
      ("registry", sampleRegistry.toJson),
      ("sessionId", .str "ffi-traj-1"),
      ("proposals", .arr #[encodeReasoningProposalJson propRegister, encodeReasoningProposalJson propSeal]) ]
  match Json.parse (exportEvolutionVerifyTrajectoryReplay req.compress) with
  | .ok resp =>
      match resp.getObjVal? "ok", resp.getObjVal? "committed", resp.getObjVal? "appliedCount" with
      | .ok (.bool true), .ok (.bool true), .ok v =>
          match v.getNat? with
          | .ok 2 => true
          | _ => false
      | _, _, _ => false
  | .error _ => false

/-! ## 8. Kernel Axiom Hygiene Audit -/

#print axioms LeanPoo.Evolution.createCheckpointE_sound
#print axioms LeanPoo.Evolution.createCheckpointE_verifies
#print axioms LeanPoo.Evolution.verifyCheckpointE_rejects_wrong_schema
#print axioms LeanPoo.Evolution.verifyCheckpointE_rejects_tampered_digest
#print axioms LeanPoo.Evolution.verifyCheckpointE_rejects_uncertified_graph
#print axioms LeanPoo.Evolution.replayFromCheckpointE_refines_and_certifies

end Tests.EvolutionCheckpoint
