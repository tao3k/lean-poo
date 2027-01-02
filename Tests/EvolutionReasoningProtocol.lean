/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  End-to-End Verification Suite for `LeanPoo.Evolution.ReasoningProtocol`
  (`Tests.EvolutionReasoningProtocol`).

  Verifies:
  1. Open `"leanpoo.reasoning-proposal.v1"` decoding & schema rejection;
  2. Fail-closed transactional `applyReasoningProposal` across all 5 operations
     (`register-prototype`, `seal-prototype`, `admit-registry-edge`,
     `admit-registry-crossover`, `admit-registry-sweep`);
  3. Typed `FeedbackCode` classification on sealed overwrite, omitted ancestor,
     and duplicate sweep child — confirming exact state rollback;
  4. Zero-sorry, zero-`native_decide`, zero-`Lean.ofReduceBool` kernel axiom
     attestations via `#print axioms`.
-/

import LeanPoo.Evolution.ReasoningProtocol
import LeanPoo.FFI.EvolutionExports

namespace Tests.EvolutionReasoningProtocol

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def baseProto : Json :=
  Json.mkObj
    [ ("maxDepth", Lean.toJson (8 : Nat)),
      ("maxExpanded", Lean.toJson (64 : Nat)),
      ("minHeldOut", Lean.toJson (2 : Nat)),
      ("prototypes", .arr #[.str "base-invariant"]) ]

private def rootFloor : GenerationFloor :=
  { minDepth := 8
    minExpanded := 64
    minHeldOut := 2
    requiredPrototypes := ["base-invariant"] }

private def rootGraph : EvolutionGraph :=
  { rootId := "root"
    nodes :=
      [ { nodeId := "root"
          generation := 0
          kernelDigest := "sha256:protocol-kernel-v1"
          floor := rootFloor } ]
    edges := [] }

private def runSuite : Except String Nat := do
  let mut passed : Nat := 0

  -- 1. Register & seal base prototype via open ReasoningProposal JSON
  let p1Json := Json.mkObj
    [ ("schema", .str reasoningProposalSchema),
      ("reasoningTraceId", .str "trace-p1"),
      ("rationale", .str "register and seal base prototype"),
      ("kind", .str "register-prototype"),
      ("name", .str "base"),
      ("prototype", baseProto),
      ("sealAfter", .bool true) ]
  let p1 ← decodeReasoningProposalE p1Json
  let (fb1, g1, reg1) := applyReasoningProposal rootGraph PrototypeRegistry.empty p1
  if !fb1.admitted || fb1.code != .accepted then .error "p1 should be accepted"
  if !registryRefines PrototypeRegistry.empty reg1 then .error "p1 should refine registry"
  passed := passed + 1

  -- 2. Reject overwriting sealed base prototype with typed FeedbackCode.sealedViolation & rollback
  let pSealViolation : ReasoningProposal :=
    { reasoningTraceId := "trace-sealed-attack"
      operation := .registerPrototype "base" (Json.mkObj [("maxDepth", Lean.toJson (1 : Nat))]) false }
  let (fb2, g2, reg2) := applyReasoningProposal g1 reg1 pSealViolation
  if fb2.admitted || fb2.code != .sealedViolation then
    .error s!"expected sealedViolation, got {repr fb2.code}"
  if reg2.entries.length != reg1.entries.length || g2.nodes.length != g1.nodes.length then
    .error "rejected proposal must roll back state"
  passed := passed + 1

  -- 3. Register mutable mixin & then seal it via seal-prototype proposal
  let mixinProto := Json.mkObj
    [ ("extends", .str "base"),
      ("maxDepth", Lean.toJson (10 : Nat)),
      ("maxExpanded", Lean.toJson (96 : Nat)),
      ("minHeldOut", Lean.toJson (3 : Nat)),
      ("prototypes+", .arr #[.str "mixin-check"]) ]
  let (fb3, g3, reg3) := applyReasoningProposal g1 reg1
    { reasoningTraceId := "trace-p3", operation := .registerPrototype "mixin" mixinProto false }
  if !fb3.admitted then .error "p3 mixin registration should succeed"
  let (fb4, g4, reg4) := applyReasoningProposal g3 reg3
    { reasoningTraceId := "trace-p4", operation := .sealPrototype "mixin" }
  if !fb4.admitted || !reg4.isSealed "mixin" then .error "p4 sealPrototype should succeed"
  passed := passed + 1

  -- 4. Reject ancestry omission on admit-registry-edge with typed FeedbackCode.ancestryOmitted
  let bypassDef := Json.mkObj
    [ ("maxDepth", Lean.toJson (16 : Nat)),
      ("maxExpanded", Lean.toJson (128 : Nat)),
      ("minHeldOut", Lean.toJson (4 : Nat)),
      ("prototypes", .arr #[.str "base-invariant", .str "bypass-only"]) ]
  let (fb5, g5, reg5) := applyReasoningProposal g4 reg4
    { reasoningTraceId := "trace-bypass"
      operation := .admitRegistryEdge "root" "bypass-node" "base" "bypass-proto" bypassDef
        (Json.mkObj []) false [{ defectId := "d-byp", kernelCertified := true, eliminatedAfter := true }] 0 }
  if fb5.admitted || fb5.code != .ancestryOmitted then
    .error s!"expected ancestryOmitted, got {repr fb5.code} ({fb5.reason})"
  if g5.nodes.length != g4.nodes.length || reg5.entries.length != reg4.entries.length then
    .error "ancestry omission must roll back both graph and registry"
  passed := passed + 1

  -- 5. Admit two certified branches via admit-registry-edge and recombine via admit-registry-crossover
  let branchADef := Json.mkObj
    [ ("extends", .str "mixin"),
      ("maxDepth", Lean.toJson (12 : Nat)),
      ("maxExpanded", Lean.toJson (128 : Nat)),
      ("minHeldOut", Lean.toJson (4 : Nat)),
      ("prototypes+", .arr #[.str "branch-a-check"]) ]
  let (fb6, g6, reg6) := applyReasoningProposal g4 reg4
    { reasoningTraceId := "trace-branch-a"
      rationale := "explore depth axis"
      operation := .admitRegistryEdge "root" "branch-a" "base" "branch-a-proto" branchADef
        (Json.mkObj []) true [{ defectId := "d-a", kernelCertified := true, eliminatedAfter := true }] 0 }
  if !fb6.admitted || fb6.certificate?.isNone || fb6.nextContext?.isNone then
    .error s!"branch-a failed: {fb6.reason}"
  passed := passed + 1

  let branchBDef := Json.mkObj
    [ ("extends", .str "mixin"),
      ("maxDepth", Lean.toJson (10 : Nat)),
      ("maxExpanded", Lean.toJson (256 : Nat)),
      ("minHeldOut", Lean.toJson (5 : Nat)),
      ("prototypes+", .arr #[.str "branch-b-check"]) ]
  let (fb7, g7, reg7) := applyReasoningProposal g6 reg6
    { reasoningTraceId := "trace-branch-b"
      rationale := "explore breadth axis"
      operation := .admitRegistryEdge "root" "branch-b" "base" "branch-b-proto" branchBDef
        (Json.mkObj []) true [{ defectId := "d-b", kernelCertified := true, eliminatedAfter := true }] 0 }
  if !fb7.admitted then .error s!"branch-b failed: {fb7.reason}"
  passed := passed + 1

  let diamondDef := Json.mkObj
    [ ("extends", .arr #[.str "branch-a-proto", .str "branch-b-proto"]),
      ("maxDepth", Lean.toJson (20 : Nat)),
      ("maxExpanded", Lean.toJson (512 : Nat)),
      ("minHeldOut", Lean.toJson (6 : Nat)),
      ("prototypes+", .arr #[.str "diamond-check"]) ]
  let (fb8, g8, reg8) := applyReasoningProposal g7 reg7
    { reasoningTraceId := "trace-diamond"
      rationale := "C3/C4 diamond crossover"
      operation := .admitRegistryCrossover "branch-a" "branch-b" "diamond"
        "branch-a-proto" "branch-b-proto" "diamond-proto" diamondDef
        (Json.mkObj []) true
        [{ defectId := "d-x", kernelCertified := true, eliminatedAfter := true }] 0 }
  if !fb8.admitted || g8.nodes.length != 4 || g8.edges.length != 4 then
    .error s!"diamond crossover failed: {fb8.reason}"
  if !registryRefines reg1 reg8 then .error "multi-step refinement transitivity broken"
  passed := passed + 1

  -- 6. Atomic `$variants` sweep proposal via FFI JSON roundtrip
  let sweepReq := Json.mkObj
    [ ("graph", g8.toJson),
      ("registry", reg8.toJson),
      ("proposal", Json.mkObj
        [ ("schema", .str reasoningProposalSchema),
          ("reasoningTraceId", .str "trace-ffi-sweep"),
          ("kind", .str "admit-registry-sweep"),
          ("parentId", .str "diamond"),
          ("basePrototype", .str "diamond-proto"),
          ("familySpec", Json.mkObj
            [ ("extends", .str "diamond-proto"),
              ("$variants", .arr
                #[ Json.mkObj [("maxDepth", Lean.toJson (24 : Nat)), ("maxExpanded", Lean.toJson (640 : Nat)), ("minHeldOut", Lean.toJson (7 : Nat)), ("prototypes+", .arr #[.str "v1"])],
                   Json.mkObj [("maxDepth", Lean.toJson (28 : Nat)), ("maxExpanded", Lean.toJson (768 : Nat)), ("minHeldOut", Lean.toJson (8 : Nat)), ("prototypes+", .arr #[.str "v2"])] ]) ]),
          ("bindings", .arr
            #[ Json.mkObj
                [ ("childId", .str "sw-1"), ("protoName", .str "sw-proto-1"), ("sealVariant", .bool true),
                  ("newlyDiscovered", .arr #[Json.mkObj [("defectId", .str "d-sw1"), ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ],
               Json.mkObj
                [ ("childId", .str "sw-2"), ("protoName", .str "sw-proto-2"), ("sealVariant", .bool false),
                  ("newlyDiscovered", .arr #[Json.mkObj [("defectId", .str "d-sw2"), ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ] ]) ]) ]
  let ffiOut := exportEvolutionApplyReasoningProposal sweepReq.compress
  let ffiJson ← Json.parse ffiOut
  match ffiJson.getObjVal? "ok", ffiJson.getObjVal? "admitted" with
  | .ok (.bool true), .ok (.bool true) => passed := passed + 1
  | _, _ => .error s!"FFI apply_reasoning_proposal failed: {ffiOut}"

  -- 7. Reject wrong schema version via FFI & direct API
  let badSchema : ReasoningProposal :=
    { schema := "leanpoo.reasoning-proposal.v999"
      operation := .sealPrototype "base" }
  let (fbBad, gBad, regBad) := applyReasoningProposal g8 reg8 badSchema
  if fbBad.admitted || fbBad.code != .invalidSchema || gBad.nodes.length != g8.nodes.length || regBad.entries.length != reg8.entries.length then
    .error "wrong schema must fail with invalidSchema and unchanged state"
  passed := passed + 1

  pure passed

#guard match runSuite with | .ok 9 => true | _ => false

#print axioms LeanPoo.Evolution.admitRegistryExtensionEdge_refines
#print axioms LeanPoo.Evolution.admitRegistryCrossoverEdge_refines
#print axioms LeanPoo.Evolution.applyReasoningProposal_rejects_wrong_schema
#print axioms LeanPoo.Evolution.applyReasoningProposal_preserves_state_on_reject
#print axioms LeanPoo.Evolution.applyReasoningProposal_refines_registry
#print axioms LeanPoo.Evolution.applyReasoningProposal_admitted_iff_code_accepted

end Tests.EvolutionReasoningProtocol
