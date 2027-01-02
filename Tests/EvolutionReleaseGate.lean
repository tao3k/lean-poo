/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verification Suite for `LeanPoo.Evolution.ReleaseGate` and the 24th/25th
  Evolution C11/JSON FFI exports (`leanpoo_ffi_evolution_evaluate_release_gate`,
  `leanpoo_ffi_evolution_reconcile_and_gate`).
-/

import LeanPoo.Evolution.ReleaseGate
import LeanPoo.FFI.EvolutionCheckpointExports

namespace Tests.EvolutionReleaseGate

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def sampleFloor : GenerationFloor :=
  { minDepth := 4
    minExpanded := 32
    minHeldOut := 2
    requiredPrototypes := ["base-policy"] }

private def sampleRoot (kDigest : String := "kernel-sha256-gate-v1") : LineageNode :=
  { nodeId := "root"
    generation := 0
    reasoningTraceId := "trace-root"
    kernelDigest := kDigest
    floor := sampleFloor
    overlayPatch := Json.mkObj []
    archive := [] }

private def sampleGraph (kDigest : String := "kernel-sha256-gate-v1") : EvolutionGraph :=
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
    reasoningTraceId := "trace-gate-branch-a"
    operation := .registerPrototype
      "gate-proto-a"
      (Json.mkObj [("extends", .str "base-policy"), ("maxDepth", .num 12)])
      true }

private def propBranchB : ReasoningProposal :=
  { schema := reasoningProposalSchema
    reasoningTraceId := "trace-gate-branch-b"
    operation := .registerPrototype
      "gate-proto-b"
      (Json.mkObj [("extends", .str "base-policy"), ("maxDepth", .num 16)])
      true }

private def strictPolicy (kDigest : String := "kernel-sha256-gate-v1") : ReleasePolicy :=
  { schema := releasePolicySchema
    expectedKernelDigest? := some kDigest
    minNodeCount := 1
    minEdgeCount := 0
    requiredSealedPrototypes := ["base-policy", "gate-proto-a", "gate-proto-b"]
    requiredFloor? := some sampleFloor
    requireNonRegression := true }

/-! ## 1. Policy Codec Lossless Roundtrip -/

#guard
  match decodeReleasePolicyE (strictPolicy).toJson "test.policy" with
  | .error _ => false
  | .ok p => p == strictPolicy

/-! ## 2. Atomic Reconcile-and-Gate Admits Certified Multi-Branch Merge -/

#guard
  match createCheckpointE "cp-0" "sess-0" (sampleGraph) sampleRegistry "test.c0" with
  | .error _ => false
  | .ok cp0 =>
      match replayFromCheckpointE cp0 "cp-a" "sess-a" [propBranchA] "test.a",
            replayFromCheckpointE cp0 "cp-b" "sess-b" [propBranchB] "test.b" with
      | .ok (_, cpA), .ok (_, cpB) =>
          match reconcileAndGateE (strictPolicy) cpA cpB "cp-rel" "sess-rel" (some cp0) "test.rag" with
          | .error _ => false
          | .ok (cpM, v) =>
              v.schema == releaseVerdictSchema &&
              v.admitted &&
              v.violations.isEmpty &&
              v.kernelDigest == cp0.kernelDigest &&
              cpM.checkpointId == "cp-rel" &&
              match v.baselineDiff? with
              | some d => d.refines && d.brokenSeals.isEmpty
              | none => false
      | _, _ => false

/-! ## 3. Gate Rejects Missing Required Sealed Prototype & Kernel Mismatch -/

#guard
  match createCheckpointE "cp-0" "sess-0" (sampleGraph) sampleRegistry "test.c0" with
  | .error _ => false
  | .ok cp0 =>
      match evaluateReleaseGateE (strictPolicy) cp0 (some cp0) "test.deny" with
      | .error _ => false
      | .ok v => !v.admitted && v.violations.length == 2

#guard
  match createCheckpointE "cp-0" "sess-0" (sampleGraph) sampleRegistry "test.c0" with
  | .error _ => false
  | .ok cp0 =>
      match evaluateReleaseGateE (strictPolicy "kernel-other") cp0 none "test.kdeny" with
      | .error _ => false
      | .ok v => !v.admitted && v.violations.length == 3

/-! ## 4. Fail-Closed Error on Tampered Checkpoint Digest -/

#guard
  match createCheckpointE "cp-0" "sess-0" (sampleGraph) sampleRegistry "test.c0" with
  | .error _ => false
  | .ok cp0 =>
      let tampered := { cp0 with checkpointDigest := "00000000000000000000000000000000" }
      !(evaluateReleaseGateE (strictPolicy) tampered none "test.tamper").isOk

/-! ## 5. FFI Release Gate & Atomic Reconcile-and-Gate Roundtrips (24th & 25th Exports) -/

#guard
  match createCheckpointE "cp-0" "sess-0" (sampleGraph) sampleRegistry "test.c0" with
  | .error _ => false
  | .ok cp0 =>
      match replayFromCheckpointE cp0 "cp-a" "sess-a" [propBranchA] "test.a",
            replayFromCheckpointE cp0 "cp-b" "sess-b" [propBranchB] "test.b" with
      | .ok (_, cpA), .ok (_, cpB) =>
          let ragReq := Json.mkObj
            [ ("policy", (strictPolicy).toJson),
              ("left", cpA.toJson),
              ("right", cpB.toJson),
              ("mergedCheckpointId", .str "ffi-cp-rel"),
              ("mergedSessionId", .str "ffi-sess-rel"),
              ("baseline", cp0.toJson) ]
          match Json.parse (exportEvolutionReconcileAndGate ragReq.compress) with
          | .error _ => false
          | .ok r =>
              match r.getObjVal? "ok", r.getObjVal? "admitted", r.getObjVal? "checkpoint" with
              | .ok (.bool true), .ok (.bool true), .ok cpJson =>
                  let gateReq := Json.mkObj
                    [ ("policy", (strictPolicy).toJson),
                      ("checkpoint", cpJson),
                      ("baseline", cp0.toJson) ]
                  match Json.parse (exportEvolutionEvaluateReleaseGate gateReq.compress) with
                  | .ok gr =>
                      match gr.getObjVal? "ok", gr.getObjVal? "admitted" with
                      | .ok (.bool true), .ok (.bool true) => true
                      | _, _ => false
                  | .error _ => false
              | _, _, _ => false
      | _, _ => false

/-! ## 5b. Canonical Summary Invariance Under Out-of-Order Prototype JSON Roundtrip -/

#guard
  let propBeforeBase : ReasoningProposal :=
    { schema := reasoningProposalSchema
      reasoningTraceId := "trace-out-of-order"
      operation := .registerPrototype
        "aaa-lexicographically-first"
        (Json.mkObj [("extends", .str "base-policy"), ("maxDepth", .num 14)])
        true }
  match createCheckpointE "cp-ord-0" "sess-ord-0" (sampleGraph) sampleRegistry "test.ord0" with
  | .error _ => false
  | .ok cp0 =>
      match replayFromCheckpointE cp0 "cp-ord-1" "sess-ord-1" [propBeforeBase] "test.ord1" with
      | .error _ => false
      | .ok (_, cp1) =>
          let diffReq := Json.mkObj [("before", cp0.toJson), ("after", cp1.toJson)]
          match Json.parse (exportEvolutionDiffCheckpoints diffReq.compress) with
          | .ok r =>
              match r.getObjVal? "ok", r.getObjVal? "refines" with
              | .ok (.bool true), .ok (.bool true) => true
              | _, _ => false
          | .error _ => false

/-! ## 6. Kernel Axiom Hygiene Audit -/

#print axioms LeanPoo.Evolution.evaluateReleaseGateE_rejects_unverified_checkpoint
#print axioms LeanPoo.Evolution.evaluateReleaseGateE_admitted_iff_no_violations
#print axioms LeanPoo.Evolution.evaluateReleaseGateE_admitted_implies_verified_and_certified
#print axioms LeanPoo.Evolution.evaluateReleaseGateE_admitted_implies_kernel_match
#print axioms LeanPoo.Evolution.evaluateReleaseGateE_admitted_implies_required_sealed
#print axioms LeanPoo.Evolution.evaluateReleaseGateE_admitted_with_baseline_implies_refines
#print axioms LeanPoo.Evolution.reconcileAndGateE_admitted_refines_both

end Tests.EvolutionReleaseGate
