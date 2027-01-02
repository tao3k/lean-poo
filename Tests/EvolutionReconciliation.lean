/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verification Suite for `LeanPoo.Evolution.Reconciliation` and the 22nd/23rd
  Evolution C11/JSON FFI exports (`leanpoo_ffi_evolution_diff_checkpoints`,
  `leanpoo_ffi_evolution_reconcile_checkpoints`).
-/

import LeanPoo.Evolution.Reconciliation
import LeanPoo.FFI.EvolutionCheckpointExports

namespace Tests.EvolutionReconciliation

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def sampleFloor : GenerationFloor :=
  { minDepth := 4
    minExpanded := 32
    minHeldOut := 2
    requiredPrototypes := ["base-policy"] }

private def sampleRoot (kDigest : String := "kernel-sha256-rec-v1") : LineageNode :=
  { nodeId := "root"
    generation := 0
    reasoningTraceId := "trace-root"
    kernelDigest := kDigest
    floor := sampleFloor
    overlayPatch := Json.mkObj []
    archive := [] }

private def sampleGraph (kDigest : String := "kernel-sha256-rec-v1") : EvolutionGraph :=
  { rootId := "root", nodes := [sampleRoot kDigest], edges := [] }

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

private def propBranchA : ReasoningProposal :=
  { schema := reasoningProposalSchema
    reasoningTraceId := "trace-branch-a"
    operation := .registerPrototype
      "branch-a-proto"
      (Json.mkObj [("extends", .str "base-policy"), ("maxDepth", .num 12)])
      true }

private def propBranchB : ReasoningProposal :=
  { schema := reasoningProposalSchema
    reasoningTraceId := "trace-branch-b"
    operation := .registerPrototype
      "branch-b-proto"
      (Json.mkObj [("extends", .str "base-policy"), ("maxDepth", .num 16)])
      true }

private def propConflictB : ReasoningProposal :=
  { schema := reasoningProposalSchema
    reasoningTraceId := "trace-conflict-b"
    operation := .registerPrototype
      "branch-a-proto"
      (Json.mkObj [("extends", .str "base-policy"), ("maxDepth", .num 99)])
      true }

/-! ## 1. Kernel-Certified Checkpoint Diff -/

#guard
  match createCheckpointE "cp-0" "sess-0" (sampleGraph) sampleRegistry "test.c0" with
  | .error _ => false
  | .ok cp0 =>
      match replayFromCheckpointE cp0 "cp-a" "sess-a" [propBranchA] "test.a" with
      | .error _ => false
      | .ok (_, cpA) =>
          match diffCheckpointsE cp0 cpA "test.diff" with
          | .error _ => false
          | .ok d =>
              d.schema == checkpointDiffSchema &&
              d.sameKernel &&
              d.refines &&
              d.addedPrototypes == ["branch-a-proto"] &&
              d.newlySealedPrototypes == ["branch-a-proto"] &&
              d.brokenSeals.isEmpty &&
              d.beforeCheckpointDigest == cp0.checkpointDigest &&
              d.afterCheckpointDigest == cpA.checkpointDigest

/-! ## 2. Diff Rejects Kernel-Digest Mismatch -/

#guard
  match createCheckpointE "cp-k1" "sess-k1" (sampleGraph "kernel-v1") sampleRegistry "test.k1",
        createCheckpointE "cp-k2" "sess-k2" (sampleGraph "kernel-v2") sampleRegistry "test.k2" with
  | .ok cp1, .ok cp2 => !(diffCheckpointsE cp1 cp2 "test.kdiff").isOk
  | _, _ => false

/-! ## 3. Conflict-Free Multi-Branch Reconciliation Refines Both Parents -/

#guard
  match createCheckpointE "cp-0" "sess-0" (sampleGraph) sampleRegistry "test.c0" with
  | .error _ => false
  | .ok cp0 =>
      match replayFromCheckpointE cp0 "cp-a" "sess-a" [propBranchA] "test.a",
            replayFromCheckpointE cp0 "cp-b" "sess-b" [propBranchB] "test.b" with
      | .ok (_, cpA), .ok (_, cpB) =>
          match reconcileCheckpointsE cpA cpB "cp-merged" "sess-merged" "test.merge" with
          | .error _ => false
          | .ok cpM =>
              cpM.checkpointId == "cp-merged" &&
              cpM.kernelDigest == cp0.kernelDigest &&
              registryRefines cpA.registry cpM.registry &&
              registryRefines cpB.registry cpM.registry &&
              cpM.registry.isSealed "branch-a-proto" &&
              cpM.registry.isSealed "branch-b-proto" &&
              (verifyCheckpointE cpM "test.verify-merged").isOk
      | _, _ => false

/-! ## 4. Fail-Closed Conflict Rejection on Divergent Prototype Definition -/

#guard
  match createCheckpointE "cp-0" "sess-0" (sampleGraph) sampleRegistry "test.c0" with
  | .error _ => false
  | .ok cp0 =>
      match replayFromCheckpointE cp0 "cp-a" "sess-a" [propBranchA] "test.a",
            replayFromCheckpointE cp0 "cp-c" "sess-c" [propConflictB] "test.c" with
      | .ok (_, cpA), .ok (_, cpC) =>
          !(reconcileCheckpointsE cpA cpC "cp-bad-merge" "sess-bad" "test.conflict").isOk
      | _, _ => false

/-! ## 5. Fail-Closed Reconciliation Rejection on Kernel Mismatch -/

#guard
  match createCheckpointE "cp-k1" "sess-k1" (sampleGraph "kernel-v1") sampleRegistry "test.k1",
        createCheckpointE "cp-k2" "sess-k2" (sampleGraph "kernel-v2") sampleRegistry "test.k2" with
  | .ok cp1, .ok cp2 =>
      !(reconcileCheckpointsE cp1 cp2 "cp-km" "sess-km" "test.km").isOk
  | _, _ => false

/-! ## 6. FFI Diff & Reconcile JSON Roundtrips (22nd & 23rd Exports) -/

#guard
  match createCheckpointE "cp-0" "sess-0" (sampleGraph) sampleRegistry "test.c0" with
  | .error _ => false
  | .ok cp0 =>
      match replayFromCheckpointE cp0 "cp-a" "sess-a" [propBranchA] "test.a",
            replayFromCheckpointE cp0 "cp-b" "sess-b" [propBranchB] "test.b" with
      | .ok (_, cpA), .ok (_, cpB) =>
          let diffReq := Json.mkObj [("before", cp0.toJson), ("after", cpA.toJson)]
          let recReq := Json.mkObj
            [ ("left", cpA.toJson),
              ("right", cpB.toJson),
              ("mergedCheckpointId", .str "ffi-cp-merged"),
              ("mergedSessionId", .str "ffi-sess-merged") ]
          let diffOk :=
            match Json.parse (exportEvolutionDiffCheckpoints diffReq.compress) with
            | .ok r =>
                match r.getObjVal? "ok", r.getObjVal? "sameKernel", r.getObjVal? "refines" with
                | .ok (.bool true), .ok (.bool true), .ok (.bool true) => true
                | _, _, _ => false
            | .error _ => false
          let recOk :=
            match Json.parse (exportEvolutionReconcileCheckpoints recReq.compress) with
            | .ok r =>
                match r.getObjVal? "ok", r.getObjVal? "checkpoint" with
                | .ok (.bool true), .ok cpJson =>
                    let verReq := Json.mkObj [("action", .str "verify"), ("checkpoint", cpJson)]
                    match Json.parse (exportEvolutionCheckpoint verReq.compress) with
                    | .ok vr =>
                        match vr.getObjVal? "ok", vr.getObjVal? "valid" with
                        | .ok (.bool true), .ok (.bool true) => true
                        | _, _ => false
                    | .error _ => false
                | _, _ => false
            | .error _ => false
          diffOk && recOk
      | _, _ => false

/-! ## 7. Kernel Axiom Hygiene Audit -/

#print axioms LeanPoo.Evolution.diffCheckpointsE_rejects_kernel_mismatch
#print axioms LeanPoo.Evolution.diffCheckpointsE_refines_iff_no_broken_seals
#print axioms LeanPoo.Evolution.mergeRegistryEntriesE_preserves_base
#print axioms LeanPoo.Evolution.reconcileRegistriesE_refines_both
#print axioms LeanPoo.Evolution.reconcileCheckpointsE_rejects_kernel_mismatch
#print axioms LeanPoo.Evolution.reconcileCheckpointsE_refines_both
#print axioms LeanPoo.Evolution.reconcileCheckpointsE_verifies

end Tests.EvolutionReconciliation
