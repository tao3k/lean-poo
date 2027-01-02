/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Tests & Axiom Audit for `LeanPoo.Evolution.VariantAlgebra` and its
  Zero-CLI FFI exports (`expandRegistryVariantsE`, `evaluateRegistryCrossover`,
  `admitRegistryCrossoverEdge`, `exportEvolutionExpandVariants`,
  `exportEvolutionAdmitRegistryCrossover`).
-/

import LeanPoo.Evolution.VariantAlgebra
import LeanPoo.FFI.EvolutionExports

namespace LeanPoo.Tests.EvolutionVariantAlgebra

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def basePolicy : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[.str "kernelDigest"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Json.mkObj [("maxDepth", .num 4), ("maxExpanded", .num 64), ("minHeldOut", .num 2)]),
      ("kernelDigest", .str "sha256:variant-algebra-kernel"),
      ("maxDepth", .num 4),
      ("maxExpanded", .num 64),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "core-refutation"]) ]

private def branchADef : Json :=
  Json.mkObj
    [ ("extends", .str "base-policy"),
      ("maxDepth", .num 10),
      ("minHeldOut", .num 4),
      ("prototypes+", .arr #[.str "branch-a-probe"]) ]

private def branchBDef : Json :=
  Json.mkObj
    [ ("extends", .str "base-policy"),
      ("maxDepth", .num 6),
      ("maxExpanded", .num 256),
      ("minHeldOut", .num 3),
      ("prototypes+", .arr #[.str "branch-b-probe"]) ]

private def seedRegistry : PrototypeRegistry :=
  match registerPrototypeE PrototypeRegistry.empty "base-policy" basePolicy true with
  | .error _ => PrototypeRegistry.empty
  | .ok r1 =>
      match registerPrototypeE r1 "branch-a" branchADef true with
      | .error _ => r1
      | .ok r2 =>
          match registerPrototypeE r2 "branch-b" branchBDef true with
          | .error _ => r2
          | .ok r3 => r3

/-! ## 1. Ancestry-Locked Parametric `$variants` Sweep -/

private def validSweepSpec : Json :=
  Json.mkObj
    [ ("extends", .str "branch-a"),
      ("$variants", .arr #[
        Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 128), ("minHeldOut", .num 5),
                    ("prototypes+", .arr #[.str "sweep-low"])],
        Json.mkObj [("maxDepth", .num 16), ("maxExpanded", .num 256), ("minHeldOut", .num 6),
                    ("prototypes+", .arr #[.str "sweep-high"])]
      ]) ]

private def missingAncestorSweepSpec : Json :=
  Json.mkObj
    [ ("$variants", .arr #[
        Json.mkObj [("maxDepth", .num 20), ("maxExpanded", .num 512), ("minHeldOut", .num 8),
                    ("prototypes", .arr #[.str "rogue"])]
      ]) ]

private def weakeningVariantSweepSpec : Json :=
  Json.mkObj
    [ ("extends", .str "branch-a"),
      ("$variants", .arr #[
        Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 128), ("minHeldOut", .num 5)],
        Json.mkObj [("maxDepth", .num 2), ("maxExpanded", .num 128), ("minHeldOut", .num 5)]
      ]) ]

#guard
  match expandRegistryVariantsE seedRegistry "base-policy" validSweepSpec with
  | .ok res =>
      res.ancestorOrder.contains "base-policy" &&
      res.variants.length == 2 &&
      (res.variants.all fun v => res.baseFloor.monotoneLe v.floor)
  | .error _ => false

#guard !(expandRegistryVariantsE seedRegistry "base-policy" missingAncestorSweepSpec).isOk
#guard !(expandRegistryVariantsE seedRegistry "base-policy" weakeningVariantSweepSpec).isOk

/-! ## 2. Dual-Parent Registry Diamond Crossover & Graph Admission -/

private def rootGraph : EvolutionGraph :=
  let baseF : GenerationFloor :=
    { minDepth := 4, minExpanded := 64, minHeldOut := 2, requiredPrototypes := ["core-refutation"] }
  let g0 : EvolutionGraph :=
    { rootId := "root"
      nodes :=
        [ { nodeId := "root"
            parentId? := none
            generation := 0
            reasoningTraceId := "trace-0"
            kernelDigest := "sha256:variant-algebra-kernel"
            floor := baseF
            overlayPatch := Json.mkObj []
            archive := [] } ]
      edges := [] }
  let fA : GenerationFloor :=
    { minDepth := 10, minExpanded := 64, minHeldOut := 4, requiredPrototypes := ["core-refutation", "branch-a-probe"] }
  let fB : GenerationFloor :=
    { minDepth := 6, minExpanded := 256, minHeldOut := 3, requiredPrototypes := ["core-refutation", "branch-b-probe"] }
  let nA : LineageNode :=
    { nodeId := "node-a", parentId? := some "root", generation := 1, reasoningTraceId := "trace-a",
      kernelDigest := "sha256:variant-algebra-kernel", floor := fA, overlayPatch := branchADef,
      archive := [{ defectId := "d-a", kernelCertified := true, eliminatedAfter := true }] }
  let eA : LineageEdge :=
    { fromId := "root", toId := "node-a", rationale := "branch A"
      step := { generation := 1
                boundary := { kernelDigestBefore := "sha256:variant-algebra-kernel"
                              kernelDigestAfter := "sha256:variant-algebra-kernel"
                              sealedConstraintsPreserved := true }
                floorBefore := baseF, floorAfter := fA, priorArchive := []
                newlyDiscovered := nA.archive, newlyRepairedCount := 0 } }
  let nB : LineageNode :=
    { nodeId := "node-b", parentId? := some "root", generation := 1, reasoningTraceId := "trace-b",
      kernelDigest := "sha256:variant-algebra-kernel", floor := fB, overlayPatch := branchBDef,
      archive := [{ defectId := "d-b", kernelCertified := true, eliminatedAfter := true }] }
  let eB : LineageEdge :=
    { fromId := "root", toId := "node-b", rationale := "branch B"
      step := { generation := 1
                boundary := { kernelDigestBefore := "sha256:variant-algebra-kernel"
                              kernelDigestAfter := "sha256:variant-algebra-kernel"
                              sealedConstraintsPreserved := true }
                floorBefore := baseF, floorAfter := fB, priorArchive := []
                newlyDiscovered := nB.archive, newlyRepairedCount := 0 } }
  match g0.admitEdge nA eA with
  | .admitted g1 =>
      match g1.admitEdge nB eB with
      | .admitted g2 => g2
      | .rejected _ _ => g1
  | .rejected _ _ => g0

private def bypassChildDef : Json :=
  Json.mkObj
    [ ("extends", .str "branch-a"),
      ("maxDepth", .num 14),
      ("maxExpanded", .num 512),
      ("minHeldOut", .num 6) ]

private def validDiamondDef : Json :=
  Json.mkObj
    [ ("extends", .arr #[.str "branch-a", .str "branch-b"]),
      ("maxDepth", .num 14),
      ("maxExpanded", .num 512),
      ("minHeldOut", .num 6),
      ("prototypes+", .arr #[.str "diamond-probe"]) ]

#guard
  match rootGraph.admitRegistryCrossoverEdge seedRegistry "node-a" "node-b" "node-bad"
      "trace-bad" "missing parentB" "branch-a" "branch-b" "bad-child" bypassChildDef with
  | (.rejected .kernelTampered _, none) => true
  | _ => false

#guard
  match rootGraph.admitRegistryCrossoverEdge seedRegistry "node-a" "node-b" "node-diamond"
      "trace-diamond" "certified diamond crossover" "branch-a" "branch-b" "diamond-child"
      validDiamondDef (Json.mkObj [("maxDepth", .num 16)]) true
      [{ defectId := "d-diamond", kernelCertified := true, eliminatedAfter := true }] 0 with
  | (.admitted g', some reg') =>
      g'.allEdgesCertified && g'.nodes.length == 4 && g'.edges.length == 4 &&
      reg'.isSealed "diamond-child"
  | _ => false

/-! ## 3. Zero-CLI FFI Roundtrips -/

#guard
  let req := Json.mkObj
    [ ("registry", seedRegistry.toJson),
      ("basePrototype", .str "base-policy"),
      ("familySpec", validSweepSpec) ]
  ((exportEvolutionExpandVariants req.compress).splitOn "\"variantCount\":2").length > 1

#guard
  let req := Json.mkObj
    [ ("graph", rootGraph.toJson),
      ("registry", seedRegistry.toJson),
      ("parentAId", .str "node-a"),
      ("parentBId", .str "node-b"),
      ("childId", .str "node-ffi-diamond"),
      ("reasoningTraceId", .str "trace-ffi"),
      ("rationale", .str "ffi diamond crossover"),
      ("parentPrototypeA", .str "branch-a"),
      ("parentPrototypeB", .str "branch-b"),
      ("childPrototype", .str "ffi-diamond-proto"),
      ("childDefinition", validDiamondDef),
      ("sealChild", .bool true),
      ("newlyDiscovered", .arr #[
        Json.mkObj [("defectId", .str "d-ffi"), ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]
      ]) ]
  ((exportEvolutionAdmitRegistryCrossover req.compress).splitOn "\"admitted\":true").length > 1

/-! ## 4. Constructive Axiom Audit (0 sorryAx, 0 Lean.ofReduceBool) -/

#print axioms LeanPoo.Evolution.checkVariantsMonotoneE_sound
#print axioms LeanPoo.Evolution.expandRegistryVariantsE_rejects_missing_base
#print axioms LeanPoo.Evolution.expandRegistryVariantsE_rejects_missing_ancestor
#print axioms LeanPoo.Evolution.expandRegistryVariantsE_all_monotone_sound
#print axioms LeanPoo.Evolution.evaluateRegistryCrossover_rejects_registration_failure
#print axioms LeanPoo.Evolution.evaluateRegistryCrossover_rejects_missing_parentA
#print axioms LeanPoo.Evolution.evaluateRegistryCrossover_rejects_missing_parentB
#print axioms LeanPoo.Evolution.evaluateRegistryCrossover_improved_sound
#print axioms LeanPoo.Evolution.EvolutionGraph.admitRegistryCrossoverEdge_rejects_registration_failure
#print axioms LeanPoo.Evolution.EvolutionGraph.admitRegistryCrossoverEdge_rejects_kernel_mismatch
#print axioms LeanPoo.Evolution.EvolutionGraph.admitRegistryCrossoverEdge_preserves_kernel

end LeanPoo.Tests.EvolutionVariantAlgebra
