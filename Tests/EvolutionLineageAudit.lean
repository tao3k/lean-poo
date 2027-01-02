/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Executable Verification & Axiom Audit for `LeanPoo.Evolution.LineageAudit`.
-/

import LeanPoo.Evolution
import LeanPoo.FFI.EvolutionExports

namespace Tests.EvolutionLineageAudit

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def basePolicyJson : Json :=
  Json.mkObj
    [ ("maxDepth", Lean.toJson (6 : Nat)),
      ("maxExpanded", Lean.toJson (32 : Nat)),
      ("minHeldOut", Lean.toJson (2 : Nat)),
      ("prototypes", .arr #[.str "core-invariant"]),
      ("$contracts", Json.mkObj
        [ ("maxDepth", Json.mkObj [("$min", Lean.toJson (6 : Nat))]),
          ("maxExpanded", Json.mkObj [("$min", Lean.toJson (32 : Nat))]),
          ("minHeldOut", Json.mkObj [("$min", Lean.toJson (2 : Nat))]),
          ("prototypes", Json.mkObj [("$appendOnly", .bool true)]) ]) ]

private def regBase : PrototypeRegistry :=
  match registerPrototypeE PrototypeRegistry.empty "base-policy" basePolicyJson true with
  | .ok r => r
  | .error _ => PrototypeRegistry.empty

private def regMixin : PrototypeRegistry :=
  let mixinJson :=
    Json.mkObj
      [ ("extends", .str "base-policy"),
        ("maxDepth", Lean.toJson (8 : Nat)),
        ("maxExpanded", Lean.toJson (64 : Nat)),
        ("minHeldOut", Lean.toJson (3 : Nat)),
        ("prototypes+", .arr #[.str "mixin-probe"]) ]
  match registerPrototypeE regBase "mixin-policy" mixinJson false with
  | .ok r => r
  | .error _ => regBase

private def regSealed : PrototypeRegistry :=
  match sealRegistryPrototypeE regMixin "mixin-policy" with
  | .ok r => r
  | .error _ => regMixin

private def rootGraph : EvolutionGraph :=
  { rootId := "root"
    nodes :=
      [ { nodeId := "root"
          generation := 0
          kernelDigest := "sha256:lineage-audit-kernel"
          floor :=
            { minDepth := 6
              minExpanded := 32
              minHeldOut := 2
              requiredPrototypes := ["core-invariant"] } } ]
    edges := [] }

private def sweepFamilySpec : Json :=
  Json.mkObj
    [ ("extends", .str "mixin-policy"),
      ("$variants", .arr
        #[ Json.mkObj
            [ ("maxDepth", Lean.toJson (12 : Nat)),
              ("maxExpanded", Lean.toJson (128 : Nat)),
              ("minHeldOut", Lean.toJson (4 : Nat)),
              ("prototypes+", .arr #[.str "sweep-a"]) ],
           Json.mkObj
            [ ("maxDepth", Lean.toJson (16 : Nat)),
              ("maxExpanded", Lean.toJson (256 : Nat)),
              ("minHeldOut", Lean.toJson (5 : Nat)),
              ("prototypes+", .arr #[.str "sweep-b"]) ] ]) ]

private def sweepBindings : List SweepVariantBinding :=
  [ { childId := "child-a"
      protoName := "proto-a"
      reasoningTraceId := "trace-a"
      rationale := "lineage audit branch a"
      sealVariant := true
      newlyDiscovered := [{ defectId := "d-a", kernelCertified := true, eliminatedAfter := true }] },
    { childId := "child-b"
      protoName := "proto-b"
      reasoningTraceId := "trace-b"
      rationale := "lineage audit branch b"
      sealVariant := false
      newlyDiscovered := [{ defectId := "d-b", kernelCertified := true, eliminatedAfter := true }] } ]

-- 1. Monotonic registry refinement across registration, sealing, and atomic sweep
#guard registryRefines regBase regBase == true
#guard registryRefines regBase regMixin == true
#guard registryRefines regMixin regSealed == true
#guard registryRefines regBase regSealed == true
#guard (brokenSeals regBase regSealed).isEmpty == true

-- 2. Tampered registry breaking a seal is caught deterministically
private def tamperedReg : PrototypeRegistry :=
  { entries := [("base-policy", Json.mkObj [("maxDepth", Lean.toJson (1 : Nat))])]
    sealedPrototypes := ["base-policy"] }

#guard registryRefines regSealed tamperedReg == false
#guard (brokenSeals regSealed tamperedReg).length == 2

-- 3. Atomic sweep produces refining registry & tamper-evident lineage certificate
#guard
  match rootGraph.admitRegistryVariantSweep regSealed "root" "base-policy"
          sweepFamilySpec sweepBindings with
  | .ok res =>
      registryRefines regSealed res.registry &&
      match extractLineageCertificateE res.graph res.registry with
      | .ok cert =>
          cert.schema == "leanpoo.evolution-certificate.v1" &&
          cert.allEdgesCertified &&
          cert.nodeCount == 3 &&
          cert.edgeCount == 2 &&
          cert.kernelDigest == "sha256:lineage-audit-kernel"
      | .error _ => false
  | .error _ => false

-- 4. Kernel digest drift rejected by extractLineageCertificateE
#guard
  match rootGraph.admitRegistryVariantSweep regSealed "root" "base-policy"
          sweepFamilySpec sweepBindings with
  | .ok res =>
      let driftedNodes := res.graph.nodes.map fun n =>
        if n.nodeId == "child-a" then { n with kernelDigest := "sha256:drifted" } else n
      let driftedGraph : EvolutionGraph := { res.graph with nodes := driftedNodes }
      !(extractLineageCertificateE driftedGraph res.registry).isOk
  | .error _ => false

-- 5. FFI roundtrips for verify_registry_refinement and lineage_certificate
#guard
  match rootGraph.admitRegistryVariantSweep regSealed "root" "base-policy"
          sweepFamilySpec sweepBindings with
  | .ok res =>
      let refReq := Json.mkObj [("before", regSealed.toJson), ("after", res.registry.toJson)]
      let refResp := exportEvolutionVerifyRegistryRefinement refReq.compress
      let certReq := Json.mkObj [("graph", res.graph.toJson), ("registry", res.registry.toJson)]
      let certResp := exportEvolutionLineageCertificate certReq.compress
      let rctxResp := exportEvolutionReasoningContext certReq.compress
      match Json.parse refResp, Json.parse certResp, Json.parse rctxResp with
      | .ok rj, .ok cj, .ok rctxj =>
          (rj.getObjValAs? Bool "ok").toOption == some true &&
          (rj.getObjValAs? Bool "refines").toOption == some true &&
          (cj.getObjValAs? Bool "ok").toOption == some true &&
          (rctxj.getObjValAs? Bool "ok").toOption == some true
      | _, _, _ => false
  | .error _ => false

-- 6. Zero-sorryAx, zero-native_decide axiom audit on all LineageAudit theorems
#print axioms LeanPoo.Evolution.brokenSeals_empty_iff_refines
#print axioms LeanPoo.Evolution.registryRefines_refl
#print axioms LeanPoo.Evolution.registryRefines_trans
#print axioms LeanPoo.Evolution.sealRegistryPrototypeE_refines
#print axioms LeanPoo.Evolution.registerPrototypeE_refines
#print axioms LeanPoo.Evolution.admitSweepChildrenE_refines
#print axioms LeanPoo.Evolution.admitRegistryVariantSweep_refines
#print axioms LeanPoo.Evolution.extractLineageCertificateE_rejects_uncertified
#print axioms LeanPoo.Evolution.extractLineageCertificateE_rejects_kernel_drift
#print axioms LeanPoo.Evolution.extractLineageCertificateE_sound
#print axioms LeanPoo.Evolution.reasoningEvolutionContextE_rejects_uncertified

end Tests.EvolutionLineageAudit
