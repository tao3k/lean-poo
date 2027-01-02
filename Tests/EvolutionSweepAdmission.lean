/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Unit & Kernel-Soundness Tests for `LeanPoo.Evolution.SweepAdmission` and
  `LeanPoo.FFI.EvolutionExports` (atomic `$variants` graph admission,
  monotonic prototype sealing, and lossless registry introspection).
-/

import LeanPoo.Evolution.SweepAdmission
import LeanPoo.FFI.EvolutionExports

namespace Tests.EvolutionSweepAdmission

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def basePolicy : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[.str "kernelDigest"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Json.mkObj [("maxDepth", .num 4), ("maxExpanded", .num 64), ("minHeldOut", .num 2)]),
      ("kernelDigest", .str "sha256:sweep-admit-kernel"),
      ("maxDepth", .num 4),
      ("maxExpanded", .num 64),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "core-refutation"]) ]

private def seedReg : PrototypeRegistry :=
  { entries :=
      [ ("base-policy", basePolicy),
        ("stage-mixin", Json.mkObj
          [ ("extends", .str "base-policy"),
            ("maxDepth", .num 8),
            ("minHeldOut", .num 4),
            ("prototypes+", .arr #[.str "stage-probe"]) ]) ]
    sealedPrototypes := ["base-policy"] }

private def rootFloor : GenerationFloor :=
  { minDepth := 4
    minExpanded := 64
    minHeldOut := 2
    requiredPrototypes := ["core-refutation"] }

private def rootGraph : EvolutionGraph :=
  { rootId := "root"
    nodes :=
      [ { nodeId := "root"
          generation := 0
          reasoningTraceId := "trace-0"
          kernelDigest := "sha256:sweep-admit-kernel"
          floor := rootFloor } ]
    edges := [] }

/-! ## 1. Monotonic Prototype Sealing & Registry Introspection -/

#guard
  match sealRegistryPrototypeE seedReg "missing-proto" with
  | .error _ => true
  | .ok _ => false

#guard
  match sealRegistryPrototypeE seedReg "stage-mixin" with
  | .ok reg' =>
      reg'.isSealed "base-policy" &&
      reg'.isSealed "stage-mixin" &&
      match registerPrototypeE reg' "stage-mixin" (Json.mkObj [("maxDepth", .num 99)]) false with
      | .error _ => true
      | .ok _ => false
  | .error _ => false

#guard
  let summary := registrySummaryJson seedReg
  (summary.getObjValAs? Nat "entryCount").toOption == some 2 &&
  (summary.getObjValAs? Nat "sealedCount").toOption == some 1 &&
  (summary.getObjValAs? Nat "mutableCount").toOption == some 1

/-! ## 2. Atomic Multi-Branch `$variants` Sweep Admission -/

private def goodFamily : Json :=
  Json.mkObj
    [ ("extends", .str "stage-mixin"),
      ("$variants", .arr
        #[ Json.mkObj
            [ ("maxDepth", .num 12),
              ("maxExpanded", .num 128),
              ("minHeldOut", .num 5),
              ("prototypes+", .arr #[.str "sweep-alpha"]) ],
           Json.mkObj
            [ ("maxDepth", .num 16),
              ("maxExpanded", .num 256),
              ("minHeldOut", .num 6),
              ("prototypes+", .arr #[.str "sweep-beta"]) ] ]) ]

private def goodBindings : List SweepVariantBinding :=
  [ { childId := "sweep-v1"
      protoName := "sweep-alpha-proto"
      reasoningTraceId := "trace-v1"
      rationale := "admit alpha sweep branch"
      sealVariant := true
      newlyDiscovered := [{ defectId := "d-alpha", kernelCertified := true, eliminatedAfter := true }] },
    { childId := "sweep-v2"
      protoName := "sweep-beta-proto"
      reasoningTraceId := "trace-v2"
      rationale := "admit beta sweep branch"
      sealVariant := false
      newlyDiscovered := [{ defectId := "d-beta", kernelCertified := true, eliminatedAfter := true }] } ]

-- Positive atomic admission succeeds, appends 2 nodes + 2 edges, certifies graph, seals alpha
#guard
  match rootGraph.admitRegistryVariantSweep seedReg "root" "base-policy" goodFamily goodBindings with
  | .ok res =>
      res.graph.nodes.length == 3 &&
      res.graph.edges.length == 2 &&
      res.graph.allEdgesCertified &&
      res.registry.isSealed "base-policy" &&
      res.registry.isSealed "sweep-alpha-proto" &&
      !res.registry.isSealed "sweep-beta-proto" &&
      res.admittedChildIds == ["sweep-v1", "sweep-v2"]
  | .error _ => false

-- Negative: single duplicate childId rejects ENTIRE batch atomically
#guard
  let dupBindings : List SweepVariantBinding :=
    [ { childId := "dup-id", protoName := "p1", newlyDiscovered := [{ defectId := "d1", kernelCertified := true, eliminatedAfter := true }] },
      { childId := "dup-id", protoName := "p2", newlyDiscovered := [{ defectId := "d2", kernelCertified := true, eliminatedAfter := true }] } ]
  match rootGraph.admitRegistryVariantSweep seedReg "root" "base-policy" goodFamily dupBindings with
  | .error _ => true
  | .ok _ => false

-- Negative: single sealed prototype overwrite collision rejects ENTIRE batch atomically
#guard
  let sealedCollisionBindings : List SweepVariantBinding :=
    [ { childId := "v1", protoName := "fresh-proto", newlyDiscovered := [{ defectId := "d1", kernelCertified := true, eliminatedAfter := true }] },
      { childId := "v2", protoName := "base-policy", newlyDiscovered := [{ defectId := "d2", kernelCertified := true, eliminatedAfter := true }] } ]
  match rootGraph.admitRegistryVariantSweep seedReg "root" "base-policy" goodFamily sealedCollisionBindings with
  | .error _ => true
  | .ok _ => false

-- Negative: binding count mismatch rejects atomically
#guard
  match rootGraph.admitRegistryVariantSweep seedReg "root" "base-policy" goodFamily (goodBindings.take 1) with
  | .error _ => true
  | .ok _ => false

-- Negative: omitted ancestor in familySpec rejects atomically
#guard
  let rogueFamily : Json :=
    Json.mkObj
      [ ("$variants", .arr
          #[ Json.mkObj [("maxDepth", .num 20), ("maxExpanded", .num 512), ("minHeldOut", .num 8), ("prototypes", .arr #[.str "rogue"])],
             Json.mkObj [("maxDepth", .num 24), ("maxExpanded", .num 512), ("minHeldOut", .num 9), ("prototypes", .arr #[.str "rogue2"])] ]) ]
  match rootGraph.admitRegistryVariantSweep seedReg "root" "base-policy" rogueFamily goodBindings with
  | .error _ => true
  | .ok _ => false

/-! ## 3. FFI JSON Entrypoint Roundtrips -/

#guard
  let req := Json.mkObj
    [ ("registry", seedReg.toJson),
      ("name", .str "stage-mixin") ]
  let resp := exportEvolutionSealRegistryPrototype req.compress
  match Json.parse resp with
  | .ok j =>
      (j.getObjValAs? Bool "ok").toOption == some true &&
      (j.getObjValAs? Nat "sealedCount").toOption == some 2
  | .error _ => false

#guard
  let resp := exportEvolutionRegistrySummary seedReg.toJson.compress
  match Json.parse resp with
  | .ok j =>
      (j.getObjValAs? Bool "ok").toOption == some true &&
      match j.getObjVal? "summary" with
      | .ok s => (s.getObjValAs? Nat "mutableCount").toOption == some 1
      | .error _ => false
  | .error _ => false

#guard
  let req := Json.mkObj
    [ ("graph", rootGraph.toJson),
      ("registry", seedReg.toJson),
      ("parentId", .str "root"),
      ("basePrototype", .str "base-policy"),
      ("familySpec", goodFamily),
      ("bindings", .arr
        #[ Json.mkObj
            [ ("childId", .str "ffi-v1"),
              ("protoName", .str "ffi-p1"),
              ("sealVariant", .bool true),
              ("newlyDiscovered", .arr #[Json.mkObj [("defectId", .str "d-ffi-1"), ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ],
           Json.mkObj
            [ ("childId", .str "ffi-v2"),
              ("protoName", .str "ffi-p2"),
              ("newlyDiscovered", .arr #[Json.mkObj [("defectId", .str "d-ffi-2"), ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ] ]) ]
  let resp := exportEvolutionAdmitRegistrySweep req.compress
  match Json.parse resp with
  | .ok j =>
      (j.getObjValAs? Bool "ok").toOption == some true &&
      (j.getObjValAs? Bool "admitted").toOption == some true &&
      (j.getObjValAs? Nat "admittedCount").toOption == some 2
  | .error _ => false

/-! ## 4. Axiom Cleanliness Audit -/

#print axioms LeanPoo.Evolution.sealRegistryPrototypeE_rejects_unknown
#print axioms LeanPoo.Evolution.sealRegistryPrototypeE_preserves_entries
#print axioms LeanPoo.Evolution.sealRegistryPrototypeE_preserves_sealed_members
#print axioms LeanPoo.Evolution.sealRegistryPrototypeE_contains_sealed
#print axioms LeanPoo.Evolution.registerPrototypeE_preserves_sealed
#print axioms LeanPoo.Evolution.admitSweepChildrenE_counts_and_sealed
#print axioms LeanPoo.Evolution.admitRegistryVariantSweep_rejects_missing_parent
#print axioms LeanPoo.Evolution.admitRegistryVariantSweep_rejects_sweep_failure
#print axioms LeanPoo.Evolution.admitRegistryVariantSweep_rejects_binding_mismatch
#print axioms LeanPoo.Evolution.admitRegistryVariantSweep_sound

end Tests.EvolutionSweepAdmission
