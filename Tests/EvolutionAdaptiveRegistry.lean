/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Executable & Kernel-Axiom Verification for `LeanPoo.Evolution.AdaptiveRegistry`
  and `LeanPoo.FFI.EvolutionExports` dynamic prototype registry FFI entrypoints.
-/

import LeanPoo.Evolution.AdaptiveRegistry
import LeanPoo.FFI.EvolutionExports

namespace Tests.EvolutionAdaptiveRegistry

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def basePolicyDef : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[.str "kernelDigest"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Json.mkObj [("maxDepth", .num 4), ("maxExpanded", .num 64), ("minHeldOut", .num 2)]),
      ("kernelDigest", .str "sha256:registry-kernel"),
      ("maxDepth", .num 4),
      ("maxExpanded", .num 64),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "core-refutation"]) ]

private def mixinA : Json :=
  Json.mkObj
    [ ("extends", .str "base-policy"),
      ("maxDepth", .num 8),
      ("prototypes+", .arr #[.str "inductive-ctrex"]) ]

private def mixinB : Json :=
  Json.mkObj
    [ ("extends", .str "base-policy"),
      ("maxExpanded", .num 256),
      ("minHeldOut", .num 4),
      ("prototypes+", .arr #[.str "replay-oracle"]) ]

private def diamondCandidate : Json :=
  Json.mkObj
    [ ("extends", .arr #[.str "mixin-a", .str "mixin-b"]),
      ("maxDepth", .num 10),
      ("prototypes+", .arr #[.str "novel-synthesized-probe"]) ]

private def seedRegistry : PrototypeRegistry :=
  { entries := [("base-policy", basePolicyDef)],
    sealedPrototypes := ["base-policy"] }

-- 1. Registering new mixins and materializing a diamond C3 prototype succeeds
#guard
  match registerPrototypeE seedRegistry "mixin-a" mixinA false with
  | .error _ => false
  | .ok r1 =>
      match registerPrototypeE r1 "mixin-b" mixinB false with
      | .error _ => false
      | .ok r2 =>
          match registerPrototypeE r2 "diamond-probe" diamondCandidate true with
          | .error _ => false
          | .ok r3 =>
              match materializePrototypeE r3 "diamond-probe" with
              | .error _ => false
              | .ok mat =>
                  match extractGenerationFloorE mat with
                  | .error _ => false
                  | .ok fl =>
                      fl.minDepth == 10 &&
                      fl.minExpanded == 256 &&
                      fl.minHeldOut == 4 &&
                      fl.requiredPrototypes.contains "core-refutation" &&
                      fl.requiredPrototypes.contains "inductive-ctrex" &&
                      fl.requiredPrototypes.contains "replay-oracle" &&
                      fl.requiredPrototypes.contains "novel-synthesized-probe" &&
                      r3.isSealed "diamond-probe"

-- 2. Overwriting a sealed base prototype fails closed
#guard
  let evil := Json.mkObj [("maxDepth", .num 99)]
  !(registerPrototypeE seedRegistry "base-policy" evil false).isOk

-- 3. Refining an existing non-sealed prototype with a C4 `$min` weakening fails closed
#guard
  let strictMixin := Json.mkObj
    [ ("$min", Json.mkObj [("maxDepth", .num 8)]),
      ("maxDepth", .num 8) ]
  let weakenedRefine := Json.mkObj [("maxDepth", .num 2)]
  match registerPrototypeE seedRegistry "strict-mixin" strictMixin false with
  | .error _ => false
  | .ok r1 => !(registerPrototypeE r1 "strict-mixin" weakenedRefine false).isOk

-- 4. Cyclic `extends` fails closed during materialization
#guard
  let cycA := Json.mkObj [("extends", .str "cyc-b")]
  let cycB := Json.mkObj [("extends", .str "cyc-a")]
  match registerPrototypeE seedRegistry "cyc-a" cycA false with
  | .error _ => false
  | .ok r1 =>
      match registerPrototypeE r1 "cyc-b" cycB false with
      | .error _ => false
      | .ok r2 => !(materializePrototypeE r2 "cyc-a").isOk

-- 5. Omitting `base-policy` from C3 ancestry fails closed as `.kernelTampered`
#guard
  let rogue := Json.mkObj
    [ ("maxDepth", .num 99),
      ("maxExpanded", .num 999),
      ("minHeldOut", .num 9),
      ("prototypes", .arr #[.str "core-refutation", .str "rogue-bypass"]) ]
  let res := evaluateRegistryOverlayTransition seedRegistry "base-policy" "rogue-proto" rogue
    (Json.mkObj []) false "sha256:registry-kernel" 1 []
    [{ defectId := "w-rogue", kernelCertified := true, eliminatedAfter := true }]
  res.verdict == .kernelTampered && res.registry?.isNone

-- 6. End-to-end `EvolutionGraph.admitRegistryExtensionEdge` + FFI JSON roundtrips
private def baseFloor : GenerationFloor :=
  { minDepth := 4, minExpanded := 64, minHeldOut := 2, requiredPrototypes := ["core-refutation"] }

private def rootGraph : EvolutionGraph :=
  { rootId := "root"
    nodes :=
      [ { nodeId := "root"
          parentId? := none
          generation := 0
          reasoningTraceId := "trace-0"
          kernelDigest := "sha256:registry-kernel"
          floor := baseFloor
          overlayPatch := Json.mkObj []
          archive := [] } ]
    edges := [] }

#guard
  match registerPrototypeE seedRegistry "mixin-a" mixinA false with
  | .error _ => false
  | .ok r1 =>
      match registerPrototypeE r1 "mixin-b" mixinB false with
      | .error _ => false
      | .ok r2 =>
          let w1 : ArchiveRecord :=
            { defectId := "w-diamond-1", kernelCertified := true, eliminatedAfter := true }
          match rootGraph.admitRegistryExtensionEdge r2 "root" "gen1-diamond" "trace-1"
              "register diamond prototype" "base-policy" "diamond-probe" diamondCandidate
              (Json.mkObj [("minHeldOut", .num 6)]) true [w1] 0 with
          | (.admitted g1, some r3) =>
              g1.allEdgesCertified &&
              g1.edges.length == 1 &&
              r3.isSealed "diamond-probe" &&
              (match decodePrototypeRegistryE r3.toJson with
               | .ok rDec => rDec.entries.length == r3.entries.length && rDec.isSealed "diamond-probe"
               | .error _ => false)
          | _ => false

-- 7. FFI JSON endpoints (`evolutionRegisterPrototypeJson`, `evolutionMaterializePrototypeJson`, `evolutionAdmitRegistryEdgeJson`)
#guard
  let regReq := Json.mkObj
    [ ("registry", seedRegistry.toJson),
      ("name", .str "mixin-a"),
      ("prototype", mixinA),
      ("sealAfter", .bool false) ]
  let regOut := evolutionRegisterPrototypeJson regReq
  match regOut.getObjValAs? Bool "ok", regOut.getObjVal? "registry" with
  | .ok true, .ok r1Json =>
      let matReq := Json.mkObj
        [ ("registry", r1Json),
          ("name", .str "mixin-a"),
          ("overlayPatch", Json.mkObj [("minHeldOut", .num 5)]) ]
      let matOut := evolutionMaterializePrototypeJson matReq
      let admitReq := Json.mkObj
        [ ("graph", rootGraph.toJson),
          ("registry", r1Json),
          ("parentId", .str "root"),
          ("childId", .str "gen1-ffi"),
          ("reasoningTraceId", .str "trace-ffi-1"),
          ("rationale", .str "dynamic prototype registration over FFI"),
          ("basePrototype", .str "base-policy"),
          ("candidatePrototype", .str "mixin-b"),
          ("candidateDefinition", mixinB),
          ("sealCandidate", .bool true),
          ("newlyDiscovered", .arr #[Json.mkObj
            [ ("defectId", .str "w-ffi-reg"),
              ("kernelCertified", .bool true),
              ("eliminatedAfter", .bool true) ]]) ]
      let admitOut := evolutionAdmitRegistryEdgeJson admitReq
      match matOut.getObjValAs? Bool "ok", admitOut.getObjValAs? Bool "ok",
            admitOut.getObjValAs? Bool "admitted", admitOut.getObjVal? "graph" with
      | .ok true, .ok true, .ok true, .ok g1Json =>
          let verifyOut := evolutionVerifyGraphJson g1Json
          match verifyOut.getObjValAs? Bool "ok", verifyOut.getObjValAs? Bool "allEdgesCertified" with
          | .ok true, .ok true => true
          | _, _ => false
      | _, _, _, _ => false
  | _, _ => false

-- Axiom audit: strictly standard Lean 4 kernel axioms only (`0 sorryAx`, `0 Lean.ofReduceBool`)
#print axioms LeanPoo.Evolution.registerPrototypeE_rejects_empty_name
#print axioms LeanPoo.Evolution.registerPrototypeE_rejects_sealed_overwrite
#print axioms LeanPoo.Evolution.registerPrototypeE_rejects_c4_weakening
#print axioms LeanPoo.Evolution.registerPrototypeE_preserves_sealed_members
#print axioms LeanPoo.Evolution.registerPrototypeE_preserves_unrelated_entry
#print axioms LeanPoo.Evolution.materializePrototypeE_rejects_unknown
#print axioms LeanPoo.Evolution.evaluateRegistryOverlayTransition_rejects_registration_failure
#print axioms LeanPoo.Evolution.evaluateRegistryOverlayTransition_rejects_missing_ancestor
#print axioms LeanPoo.Evolution.evaluateRegistryOverlayTransition_improved_sound
#print axioms LeanPoo.Evolution.admitRegistryExtensionEdge_rejects_registration_failure
#print axioms LeanPoo.Evolution.admitRegistryExtensionEdge_preserves_kernel

end Tests.EvolutionAdaptiveRegistry
