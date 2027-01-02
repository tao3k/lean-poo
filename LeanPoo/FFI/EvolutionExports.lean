/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Zero-CLI In-Process Evolution Control-Plane C11 FFI Bridge
  (`LeanPoo.FFI.EvolutionExports`).

  Pure `Lean.Data.Json` core entrypoints (`*_json`) plus thin UTF-8 C11
  string-ABI adapters enabling external reasoning-graph engines (KONT, Gerbil
  Scheme, Rust, Bun, C11 hosts) to invoke `LeanPoo.Evolution` kernel
  adjudicators directly in-process without CLI spawning overhead:
  - `leanpoo_ffi_evolution_eval_overlay` / `*_json`
  - `leanpoo_ffi_evolution_eval_overlay_chain` / `*_json`
  - `leanpoo_ffi_evolution_admit_overlay_edge` / `*_json`
  - `leanpoo_ffi_evolution_admit_crossover` / `*_json`
  - `leanpoo_ffi_evolution_admit_overlay_crossover` / `*_json`
  - `leanpoo_ffi_evolution_verify_graph` / `*_json`

  Strictly declarative and pure: contains zero loop controllers, zero stopping
  policies, and zero domain hardcoding.
-/

import Lean.Data.Json
import LeanPoo.Evolution.JsonCodec
import LeanPoo.Evolution.Frontier
import LeanPoo.Evolution.PrototypeExtension
import LeanPoo.Evolution.AdaptiveRegistry
import LeanPoo.Evolution.VariantAlgebra
import LeanPoo.Evolution.ReasoningProtocol
import LeanPoo.Evolution.Transaction

namespace LeanPoo.FFI

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.Verification

private def evoFfiOkJson (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

private def evoFfiErrJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def reqFieldE (j : Json) (k ctx : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"{ctx}: missing required field '{k}'"

private def reqStrFieldE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then .error s!"{ctx}: '{k}' must be non-empty" else .ok s
  | _ => .error s!"{ctx}: missing or non-string '{k}'"

private def optStrFieldE (j : Json) (k ctx : String) (d : String) : Except String String :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: '{k}' must be a string"

private def optNatFieldE (j : Json) (k ctx : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok v =>
      match jNatOfJson? v with
      | some n => .ok n
      | none => .error s!"{ctx}: '{k}' must be a non-negative integer"

private def optArchiveFieldE (j : Json) (k ctx : String) :
    Except String (List ArchiveRecord) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr xs) => xs.toList.mapM fun x => decodeArchiveRecordE x s!"{ctx}.{k}"
  | .ok _ => .error s!"{ctx}: '{k}' must be an array"

/-! ## 1. Pure `Lean.Data.Json` Core Entrypoints (Zero Double-Serialization) -/

/-- Evaluate one C4-guarded JSON-POO overlay transition (`baseConfig` +
`overlayPatch`) through `evaluateOverlayTransition`. -/
@[export leanpoo_ffi_evolution_eval_overlay_json]
def evolutionEvalOverlayJson (req : Json) : Json :=
  let parsed : Except String OverlayTransitionResult := do
    let baseCfg ← reqFieldE req "baseConfig" "evolution.eval_overlay"
    let patchOverlay ← reqFieldE req "overlayPatch" "evolution.eval_overlay"
    let kernelDigest ← reqStrFieldE req "kernelDigest" "evolution.eval_overlay"
    let generation ← optNatFieldE req "generation" "evolution.eval_overlay" 1
    let priorArchive ← optArchiveFieldE req "priorArchive" "evolution.eval_overlay"
    let newlyDiscovered ← optArchiveFieldE req "newlyDiscovered" "evolution.eval_overlay"
    let newlyRepairedCount ← optNatFieldE req "newlyRepairedCount" "evolution.eval_overlay" 0
    let ctx ← optStrFieldE req "context" "evolution.eval_overlay" "evolution-overlay"
    pure (evaluateOverlayTransition baseCfg patchOverlay kernelDigest generation
      priorArchive newlyDiscovered newlyRepairedCount ctx)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok res =>
      evoFfiOkJson
        [ ("verdict", .str res.verdict.label),
          ("step", res.step.toJson),
          ("mergedConfig", res.mergedConfig?.getD .null),
          ("errorDetail", match res.errorDetail? with | some d => .str d | none => .null) ]

/-- Attempt to admit one C4-evaluated overlay edge into an `EvolutionGraph`. -/
@[export leanpoo_ffi_evolution_admit_overlay_edge_json]
def evolutionAdmitOverlayEdgeJson (req : Json) : Json :=
  let parsed : Except String AdmissionResult := do
    let graphJson ← reqFieldE req "graph" "evolution.admit_overlay_edge"
    let g ← decodeEvolutionGraphE graphJson "evolution.admit_overlay_edge.graph"
    let parentId ← reqStrFieldE req "parentId" "evolution.admit_overlay_edge"
    let childId ← reqStrFieldE req "childId" "evolution.admit_overlay_edge"
    let traceId ← optStrFieldE req "reasoningTraceId" "evolution.admit_overlay_edge" ""
    let rationale ← optStrFieldE req "rationale" "evolution.admit_overlay_edge" ""
    let baseCfg ← reqFieldE req "baseConfig" "evolution.admit_overlay_edge"
    let patchOverlay ← reqFieldE req "overlayPatch" "evolution.admit_overlay_edge"
    let newlyDiscovered ← optArchiveFieldE req "newlyDiscovered" "evolution.admit_overlay_edge"
    let newlyRepairedCount ← optNatFieldE req "newlyRepairedCount" "evolution.admit_overlay_edge" 0
    let ctx ← optStrFieldE req "context" "evolution.admit_overlay_edge" "evolution-overlay"
    pure (g.admitOverlayEdge parentId childId traceId rationale baseCfg patchOverlay
      newlyDiscovered newlyRepairedCount ctx)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok (.admitted g') =>
      evoFfiOkJson
        [ ("admitted", .bool true),
          ("verdict", .str EvolutionVerdict.improved.label),
          ("graph", g'.toJson) ]
  | .ok (.rejected v reason) =>
      evoFfiOkJson
        [ ("admitted", .bool false),
          ("verdict", .str v.label),
          ("reason", .str reason) ]

/-- Attempt to admit a certified dual-parent branch recombination (crossover)
edge dominating BOTH parents' floors and archives via `GenerationFloor.join`. -/
@[export leanpoo_ffi_evolution_admit_crossover_json]
def evolutionAdmitCrossoverJson (req : Json) : Json :=
  let parsed : Except String AdmissionResult := do
    let graphJson ← reqFieldE req "graph" "evolution.admit_crossover"
    let g ← decodeEvolutionGraphE graphJson "evolution.admit_crossover.graph"
    let parentAId ← reqStrFieldE req "parentAId" "evolution.admit_crossover"
    let parentBId ← reqStrFieldE req "parentBId" "evolution.admit_crossover"
    let childId ← reqStrFieldE req "childId" "evolution.admit_crossover"
    let traceId ← optStrFieldE req "reasoningTraceId" "evolution.admit_crossover" ""
    let rationale ← optStrFieldE req "rationale" "evolution.admit_crossover" ""
    let floorJson ← reqFieldE req "floorAfter" "evolution.admit_crossover"
    let floorAfter ← decodeGenerationFloorE floorJson "evolution.admit_crossover.floorAfter"
    let overlayPatch := match req.getObjVal? "overlayPatch" with
      | .ok p => p
      | .error _ => Json.mkObj []
    let newlyDiscovered ← optArchiveFieldE req "newlyDiscovered" "evolution.admit_crossover"
    let newlyRepairedCount ← optNatFieldE req "newlyRepairedCount" "evolution.admit_crossover" 0
    pure (g.admitCrossoverEdge parentAId parentBId childId traceId rationale
      floorAfter overlayPatch newlyDiscovered newlyRepairedCount)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok (.admitted g') =>
      evoFfiOkJson
        [ ("admitted", .bool true),
          ("verdict", .str EvolutionVerdict.improved.label),
          ("graph", g'.toJson) ]
  | .ok (.rejected v reason) =>
      evoFfiOkJson
        [ ("admitted", .bool false),
          ("verdict", .str v.label),
          ("reason", .str reason) ]

/-- Evaluate an ordered chain of C4-guarded JSON-POO overlay patches
(`baseConfig` + `patches`) through `evaluateOverlayChainTransition`. -/
@[export leanpoo_ffi_evolution_eval_overlay_chain_json]
def evolutionEvalOverlayChainJson (req : Json) : Json :=
  let parsed : Except String OverlayTransitionResult := do
    let baseCfg ← reqFieldE req "baseConfig" "evolution.eval_overlay_chain"
    let patches ← match req.getObjVal? "patches" with
      | .ok (.arr xs) => .ok xs.toList
      | _ => .error "evolution.eval_overlay_chain: missing or non-array 'patches'"
    let kernelDigest ← reqStrFieldE req "kernelDigest" "evolution.eval_overlay_chain"
    let generation ← optNatFieldE req "generation" "evolution.eval_overlay_chain" 1
    let priorArchive ← optArchiveFieldE req "priorArchive" "evolution.eval_overlay_chain"
    let newlyDiscovered ← optArchiveFieldE req "newlyDiscovered" "evolution.eval_overlay_chain"
    let newlyRepairedCount ← optNatFieldE req "newlyRepairedCount" "evolution.eval_overlay_chain" 0
    let ctx ← optStrFieldE req "context" "evolution.eval_overlay_chain" "evolution-chain"
    pure (evaluateOverlayChainTransition baseCfg patches kernelDigest generation
      priorArchive newlyDiscovered newlyRepairedCount ctx)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok res =>
      evoFfiOkJson
        [ ("verdict", .str res.verdict.label),
          ("step", res.step.toJson),
          ("mergedConfig", res.mergedConfig?.getD .null),
          ("errorDetail", match res.errorDetail? with | some d => .str d | none => .null) ]

/-- Attempt to admit a concrete dual-parent C4-verified JSON-POO overlay
recombination edge (`configA`, `configB`, `crossoverPatch`) into an
`EvolutionGraph`. -/
@[export leanpoo_ffi_evolution_admit_overlay_crossover_json]
def evolutionAdmitOverlayCrossoverJson (req : Json) : Json :=
  let parsed : Except String AdmissionResult := do
    let graphJson ← reqFieldE req "graph" "evolution.admit_overlay_crossover"
    let g ← decodeEvolutionGraphE graphJson "evolution.admit_overlay_crossover.graph"
    let parentAId ← reqStrFieldE req "parentAId" "evolution.admit_overlay_crossover"
    let parentBId ← reqStrFieldE req "parentBId" "evolution.admit_overlay_crossover"
    let childId ← reqStrFieldE req "childId" "evolution.admit_overlay_crossover"
    let traceId ← optStrFieldE req "reasoningTraceId" "evolution.admit_overlay_crossover" ""
    let rationale ← optStrFieldE req "rationale" "evolution.admit_overlay_crossover" ""
    let cfgA ← reqFieldE req "configA" "evolution.admit_overlay_crossover"
    let cfgB ← reqFieldE req "configB" "evolution.admit_overlay_crossover"
    let crossoverPatch ← reqFieldE req "crossoverPatch" "evolution.admit_overlay_crossover"
    let newlyDiscovered ← optArchiveFieldE req "newlyDiscovered" "evolution.admit_overlay_crossover"
    let newlyRepairedCount ← optNatFieldE req "newlyRepairedCount" "evolution.admit_overlay_crossover" 0
    let ctx ← optStrFieldE req "context" "evolution.admit_overlay_crossover" "evolution-crossover"
    pure (g.admitOverlayCrossoverEdge parentAId parentBId childId traceId rationale
      cfgA cfgB crossoverPatch newlyDiscovered newlyRepairedCount ctx)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok (.admitted g') =>
      evoFfiOkJson
        [ ("admitted", .bool true),
          ("verdict", .str EvolutionVerdict.improved.label),
          ("graph", g'.toJson) ]
  | .ok (.rejected v reason) =>
      evoFfiOkJson
        [ ("admitted", .bool false),
          ("verdict", .str v.label),
          ("reason", .str reason) ]

/-- Verify a complete `EvolutionGraph` JSON payload and project its leaf
frontier and fail-closed certified multi-axis Pareto frontier. -/
@[export leanpoo_ffi_evolution_verify_graph_json]
def evolutionVerifyGraphJson (graphJson : Json) : Json :=
  match decodeEvolutionGraphE graphJson "evolution.verify_graph" with
  | .error e => evoFfiErrJson e
  | .ok g =>
      let pareto := g.certifiedParetoFrontier
      evoFfiOkJson
        [ ("allEdgesCertified", .bool g.allEdgesCertified),
          ("nodeCount", Lean.toJson g.nodes.length),
          ("edgeCount", Lean.toJson g.edges.length),
          ("frontierIds", .arr (g.frontierNodes.map fun n => Json.str n.nodeId).toArray),
          ("paretoFrontierIds", .arr (pareto.map fun n => Json.str n.nodeId).toArray),
          ("paretoMetrics", .arr (pareto.map fun n =>
            Json.mkObj [("nodeId", .str n.nodeId), ("metrics", n.metrics.toJson)]).toArray),
          ("graph", g.toJson) ]

/-- Register a new named JSON-POO prototype or C4-monotonically refine an
existing non-sealed prototype inside a `PrototypeRegistry`. -/
@[export leanpoo_ffi_evolution_register_prototype_json]
def evolutionRegisterPrototypeJson (req : Json) : Json :=
  let parsed : Except String PrototypeRegistry := do
    let regJson ← reqFieldE req "registry" "evolution.register_prototype"
    let reg ← decodePrototypeRegistryE regJson "evolution.register_prototype.registry"
    let name ← reqStrFieldE req "name" "evolution.register_prototype"
    let proto ← reqFieldE req "prototype" "evolution.register_prototype"
    let sealAfter :=
      match req.getObjVal? "sealAfter" with
      | .ok (.bool b) => b
      | _ => false
    let ctx ← optStrFieldE req "context" "evolution.register_prototype" "evolution-registry"
    registerPrototypeE reg name proto sealAfter ctx
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok reg' =>
      evoFfiOkJson
        [ ("registry", reg'.toJson),
          ("prototypeCount", Lean.toJson reg'.entries.length),
          ("sealedCount", Lean.toJson reg'.sealedPrototypes.length) ]

/-- Materialize a named prototype from a `PrototypeRegistry` using C3 diamond
linearization, optional C4 `overlayPatch`, and `${self.*}` late-binding. -/
@[export leanpoo_ffi_evolution_materialize_prototype_json]
def evolutionMaterializePrototypeJson (req : Json) : Json :=
  let parsed : Except String (Json × GenerationFloor) := do
    let regJson ← reqFieldE req "registry" "evolution.materialize_prototype"
    let reg ← decodePrototypeRegistryE regJson "evolution.materialize_prototype.registry"
    let name ← reqStrFieldE req "name" "evolution.materialize_prototype"
    let ctx ← optStrFieldE req "context" "evolution.materialize_prototype" "evolution-registry"
    let mat ←
      match req.getObjVal? "overlayPatch" with
      | .ok ov => materializeWithOverlayE reg name ov ctx
      | .error _ => materializePrototypeE reg name ctx
    let floor ← extractGenerationFloorE mat s!"{ctx}.floor"
    pure (mat, floor)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok (mat, floor) =>
      evoFfiOkJson
        [ ("materializedConfig", mat),
          ("floor", floor.toJson) ]

/-- Dynamically register a candidate JSON-POO prototype, verify C3 ancestry
from `baseProtoName`, materialize with optional `overlayPatch`, and admit the
resulting certified edge directly into an `EvolutionGraph`. -/
@[export leanpoo_ffi_evolution_admit_registry_edge_json]
def evolutionAdmitRegistryEdgeJson (req : Json) : Json :=
  let parsed : Except String (AdmissionResult × Option PrototypeRegistry) := do
    let graphJson ← reqFieldE req "graph" "evolution.admit_registry_edge"
    let g ← decodeEvolutionGraphE graphJson "evolution.admit_registry_edge.graph"
    let regJson ← reqFieldE req "registry" "evolution.admit_registry_edge"
    let reg ← decodePrototypeRegistryE regJson "evolution.admit_registry_edge.registry"
    let parentId ← reqStrFieldE req "parentId" "evolution.admit_registry_edge"
    let childId ← reqStrFieldE req "childId" "evolution.admit_registry_edge"
    let traceId ← optStrFieldE req "reasoningTraceId" "evolution.admit_registry_edge" ""
    let rationale ← optStrFieldE req "rationale" "evolution.admit_registry_edge" ""
    let baseProto ← reqStrFieldE req "basePrototype" "evolution.admit_registry_edge"
    let candProto ← reqStrFieldE req "candidatePrototype" "evolution.admit_registry_edge"
    let candDef ← reqFieldE req "candidateDefinition" "evolution.admit_registry_edge"
    let overlayPatch :=
      match req.getObjVal? "overlayPatch" with
      | .ok ov => ov
      | .error _ => Json.mkObj []
    let sealCandidate :=
      match req.getObjVal? "sealCandidate" with
      | .ok (.bool b) => b
      | _ => false
    let newlyDiscovered ← optArchiveFieldE req "newlyDiscovered" "evolution.admit_registry_edge"
    let newlyRepairedCount ← optNatFieldE req "newlyRepairedCount" "evolution.admit_registry_edge" 0
    let ctx ← optStrFieldE req "context" "evolution.admit_registry_edge" "evolution-registry"
    pure (g.admitRegistryExtensionEdge reg parentId childId traceId rationale
      baseProto candProto candDef overlayPatch sealCandidate
      newlyDiscovered newlyRepairedCount ctx)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok (.admitted g', reg'?) =>
      evoFfiOkJson
        [ ("admitted", .bool true),
          ("verdict", .str EvolutionVerdict.improved.label),
          ("graph", g'.toJson),
          ("registry", match reg'? with | some r => r.toJson | none => .null) ]
  | .ok (.rejected v reason, _) =>
      evoFfiOkJson
        [ ("admitted", .bool false),
          ("verdict", .str v.label),
          ("reason", .str reason) ]

/-- Expand a declarative JSON-POO `$variants` family specification against a
`PrototypeRegistry`, enforcing C3 ancestry non-bypassability from `basePrototype`
and `baseFloor.monotoneLe vFloor = true` across every materialized variant. -/
@[export leanpoo_ffi_evolution_expand_variants_json]
def evolutionExpandVariantsJson (req : Json) : Json :=
  let parsed : Except String VariantSweepResult := do
    let regJson ← reqFieldE req "registry" "evolution.expand_variants"
    let reg ← decodePrototypeRegistryE regJson "evolution.expand_variants.registry"
    let baseProto ← reqStrFieldE req "basePrototype" "evolution.expand_variants"
    let familySpec ← reqFieldE req "familySpec" "evolution.expand_variants"
    let ctx ← optStrFieldE req "context" "evolution.expand_variants" "evolution-variants"
    expandRegistryVariantsE reg baseProto familySpec ctx
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok res =>
      evoFfiOkJson
        [ ("sweep", res.toJson),
          ("variantCount", Lean.toJson res.variants.length) ]

/-- Dynamically register a dual-parent diamond child prototype inheriting from
BOTH `parentPrototypeA` and `parentPrototypeB`, verify dual C3 ancestry and C4
materialization with optional `overlayPatch`, and admit directly into an
`EvolutionGraph`. -/
@[export leanpoo_ffi_evolution_admit_registry_crossover_json]
def evolutionAdmitRegistryCrossoverJson (req : Json) : Json :=
  let parsed : Except String (AdmissionResult × Option PrototypeRegistry) := do
    let graphJson ← reqFieldE req "graph" "evolution.admit_registry_crossover"
    let g ← decodeEvolutionGraphE graphJson "evolution.admit_registry_crossover.graph"
    let regJson ← reqFieldE req "registry" "evolution.admit_registry_crossover"
    let reg ← decodePrototypeRegistryE regJson "evolution.admit_registry_crossover.registry"
    let parentIdA ← reqStrFieldE req "parentAId" "evolution.admit_registry_crossover"
    let parentIdB ← reqStrFieldE req "parentBId" "evolution.admit_registry_crossover"
    let childId ← reqStrFieldE req "childId" "evolution.admit_registry_crossover"
    let traceId ← optStrFieldE req "reasoningTraceId" "evolution.admit_registry_crossover" ""
    let rationale ← optStrFieldE req "rationale" "evolution.admit_registry_crossover" ""
    let parentProtoA ← reqStrFieldE req "parentPrototypeA" "evolution.admit_registry_crossover"
    let parentProtoB ← reqStrFieldE req "parentPrototypeB" "evolution.admit_registry_crossover"
    let childProto ← reqStrFieldE req "childPrototype" "evolution.admit_registry_crossover"
    let childDef ← reqFieldE req "childDefinition" "evolution.admit_registry_crossover"
    let overlayPatch :=
      match req.getObjVal? "overlayPatch" with
      | .ok ov => ov
      | .error _ => Json.mkObj []
    let sealChild :=
      match req.getObjVal? "sealChild" with
      | .ok (.bool b) => b
      | _ => false
    let newlyDiscovered ← optArchiveFieldE req "newlyDiscovered" "evolution.admit_registry_crossover"
    let newlyRepairedCount ← optNatFieldE req "newlyRepairedCount" "evolution.admit_registry_crossover" 0
    let ctx ← optStrFieldE req "context" "evolution.admit_registry_crossover" "evolution-registry-crossover"
    pure (g.admitRegistryCrossoverEdge reg parentIdA parentIdB childId traceId rationale
      parentProtoA parentProtoB childProto childDef overlayPatch sealChild
      newlyDiscovered newlyRepairedCount ctx)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok (.admitted g', reg'?) =>
      evoFfiOkJson
        [ ("admitted", .bool true),
          ("verdict", .str EvolutionVerdict.improved.label),
          ("graph", g'.toJson),
          ("registry", match reg'? with | some r => r.toJson | none => .null) ]
  | .ok (.rejected v reason, _) =>
      evoFfiOkJson
        [ ("admitted", .bool false),
          ("verdict", .str v.label),
          ("reason", .str reason) ]

/-- Monotonically seal an existing registered prototype in `PrototypeRegistry`. -/
@[export leanpoo_ffi_evolution_seal_registry_prototype_json]
def evolutionSealRegistryPrototypeJson (req : Json) : Json :=
  let parsed : Except String PrototypeRegistry := do
    let regJson ← reqFieldE req "registry" "evolution.seal_registry_prototype"
    let reg ← decodePrototypeRegistryE regJson "evolution.seal_registry_prototype.registry"
    let name ← reqStrFieldE req "name" "evolution.seal_registry_prototype"
    let ctx ← optStrFieldE req "context" "evolution.seal_registry_prototype" "evolution-seal"
    sealRegistryPrototypeE reg name ctx
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok reg' =>
      evoFfiOkJson
        [ ("registry", reg'.toJson),
          ("sealedCount", Lean.toJson reg'.sealedPrototypes.length),
          ("summary", registrySummaryJson reg') ]

/-- Deterministic, lossless structural reflection over a `PrototypeRegistry`. -/
@[export leanpoo_ffi_evolution_registry_summary_json]
def evolutionRegistrySummaryJson (regJson : Json) : Json :=
  match decodePrototypeRegistryE regJson "evolution.registry_summary" with
  | .error e => evoFfiErrJson e
  | .ok reg =>
      evoFfiOkJson
        [ ("summary", registrySummaryJson reg) ]

/-- Atomically expand a parametric `$variants` family and admit all materialized
variants into `(EvolutionGraph × PrototypeRegistry)` all-or-nothing. -/
@[export leanpoo_ffi_evolution_admit_registry_sweep_json]
def evolutionAdmitRegistrySweepJson (req : Json) : Json :=
  let parsed : Except String SweepAdmissionResult := do
    let graphJson ← reqFieldE req "graph" "evolution.admit_registry_sweep"
    let g ← decodeEvolutionGraphE graphJson "evolution.admit_registry_sweep.graph"
    let regJson ← reqFieldE req "registry" "evolution.admit_registry_sweep"
    let reg ← decodePrototypeRegistryE regJson "evolution.admit_registry_sweep.registry"
    let parentId ← reqStrFieldE req "parentId" "evolution.admit_registry_sweep"
    let baseProto ← reqStrFieldE req "basePrototype" "evolution.admit_registry_sweep"
    let familySpec ← reqFieldE req "familySpec" "evolution.admit_registry_sweep"
    let bindings ←
      match req.getObjVal? "bindings" with
      | .ok (.arr xs) =>
          xs.toList.mapM fun item =>
            decodeSweepVariantBindingE item "evolution.admit_registry_sweep.bindings"
      | _ => .error "evolution.admit_registry_sweep: missing required array field 'bindings'"
    let ctx ← optStrFieldE req "context" "evolution.admit_registry_sweep" "evolution-sweep-admit"
    g.admitRegistryVariantSweep reg parentId baseProto familySpec bindings ctx
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok res =>
      evoFfiOkJson
        [ ("admitted", .bool true),
          ("admittedCount", Lean.toJson res.admittedChildIds.length),
          ("admittedChildIds", .arr (res.admittedChildIds.map Json.str).toArray),
          ("graph", res.graph.toJson),
          ("registry", res.registry.toJson),
          ("sweep", res.sweep.toJson),
          ("summary", registrySummaryJson res.registry) ]

/-- Verify monotonic registry refinement between `before` and `after`
`PrototypeRegistry` snapshots and return the lossless structural diff. -/
@[export leanpoo_ffi_evolution_verify_registry_refinement_json]
def evolutionVerifyRegistryRefinementJson (req : Json) : Json :=
  let parsed : Except String (PrototypeRegistry × PrototypeRegistry) := do
    let beforeJson ← reqFieldE req "before" "evolution.verify_registry_refinement"
    let afterJson ← reqFieldE req "after" "evolution.verify_registry_refinement"
    let beforeReg ← decodePrototypeRegistryE beforeJson "evolution.verify_registry_refinement.before"
    let afterReg ← decodePrototypeRegistryE afterJson "evolution.verify_registry_refinement.after"
    pure (beforeReg, afterReg)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok (beforeReg, afterReg) =>
      evoFfiOkJson
        [ ("refines", .bool (registryRefines beforeReg afterReg)),
          ("diff", diffRegistriesJson beforeReg afterReg) ]

/-- Extract a tamper-evident `"leanpoo.evolution-certificate.v1"` provenance
certificate over `(graph, registry)`. Fails closed on uncertified edges or
`kernelDigest` drift. -/
@[export leanpoo_ffi_evolution_lineage_certificate_json]
def evolutionLineageCertificateJson (req : Json) : Json :=
  let parsed : Except String LineageCertificate := do
    let graphJson ← reqFieldE req "graph" "evolution.lineage_certificate"
    let regJson ← reqFieldE req "registry" "evolution.lineage_certificate"
    let g ← decodeEvolutionGraphE graphJson "evolution.lineage_certificate.graph"
    let reg ← decodePrototypeRegistryE regJson "evolution.lineage_certificate.registry"
    let ctx ← optStrFieldE req "context" "evolution.lineage_certificate" "evolution-certificate"
    extractLineageCertificateE g reg ctx
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok cert =>
      evoFfiOkJson
        [ ("certificate", cert.toJson) ]

/-- Emit a canonical `"leanpoo.reasoning-evolution-context.v1"` snapshot over
`(graph, registry)` for external LLM reasoning engines. Fails closed on
uncertified graphs or `kernelDigest` drift. -/
@[export leanpoo_ffi_evolution_reasoning_context_json]
def evolutionReasoningContextJson (req : Json) : Json :=
  let parsed : Except String Json := do
    let graphJson ← reqFieldE req "graph" "evolution.reasoning_context"
    let regJson ← reqFieldE req "registry" "evolution.reasoning_context"
    let g ← decodeEvolutionGraphE graphJson "evolution.reasoning_context.graph"
    let reg ← decodePrototypeRegistryE regJson "evolution.reasoning_context.registry"
    let ctx ← optStrFieldE req "context" "evolution.reasoning_context" "evolution-reasoning-context"
    reasoningEvolutionContextE g reg ctx
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok snap =>
      evoFfiOkJson
        [ ("context", snap) ]

/-- Transactionally adjudicate a `"leanpoo.reasoning-proposal.v1"` payload
against `(graph, registry)`, returning `"leanpoo.reasoning-feedback.v1"` plus
the resulting `(graph, registry)` state (strictly rolled back on rejection). -/
@[export leanpoo_ffi_evolution_apply_reasoning_proposal_json]
def evolutionApplyReasoningProposalJson (req : Json) : Json :=
  let parsed : Except String (ReasoningFeedback × EvolutionGraph × PrototypeRegistry) := do
    let graphJson ← reqFieldE req "graph" "evolution.apply_reasoning_proposal"
    let regJson ← reqFieldE req "registry" "evolution.apply_reasoning_proposal"
    let propJson ← reqFieldE req "proposal" "evolution.apply_reasoning_proposal"
    let g ← decodeEvolutionGraphE graphJson "evolution.apply_reasoning_proposal.graph"
    let reg ← decodePrototypeRegistryE regJson "evolution.apply_reasoning_proposal.registry"
    let proposal ← decodeReasoningProposalE propJson "evolution.apply_reasoning_proposal.proposal"
    let ctx ← optStrFieldE req "context" "evolution.apply_reasoning_proposal" "reasoning-protocol"
    pure (applyReasoningProposal g reg proposal ctx)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok (fb, g', reg') =>
      evoFfiOkJson
        [ ("admitted", .bool fb.admitted),
          ("code", .str fb.code.toTag),
          ("feedback", fb.toJson),
          ("graph", g'.toJson),
          ("registry", reg'.toJson) ]

/-- Execute an open `"leanpoo.reasoning-batch.v1"` multi-proposal transaction
against `(graph, registry)` under `.atomic` (all-or-nothing rollback) or
`.bestEffort` (full per-step ledger) semantics. -/
@[export leanpoo_ffi_evolution_apply_proposal_batch_json]
def evolutionApplyProposalBatchJson (req : Json) : Json :=
  let parsed : Except String (BatchOutcome × EvolutionGraph × PrototypeRegistry) := do
    let graphJson ← reqFieldE req "graph" "evolution.apply_proposal_batch"
    let regJson ← reqFieldE req "registry" "evolution.apply_proposal_batch"
    let batchJson ← reqFieldE req "batch" "evolution.apply_proposal_batch"
    let g ← decodeEvolutionGraphE graphJson "evolution.apply_proposal_batch.graph"
    let reg ← decodePrototypeRegistryE regJson "evolution.apply_proposal_batch.registry"
    let batch ← decodeProposalBatchE batchJson "evolution.apply_proposal_batch.batch"
    let ctx ← optStrFieldE req "context" "evolution.apply_proposal_batch" "reasoning-transaction"
    pure (applyProposalBatch g reg batch ctx)
  match parsed with
  | .error e => evoFfiErrJson e
  | .ok (outcome, g', reg') =>
      evoFfiOkJson
        [ ("committed", .bool outcome.committed),
          ("appliedCount", .num outcome.appliedCount),
          ("rejectedCount", .num outcome.rejectedCount),
          ("outcome", outcome.toJson),
          ("graph", g'.toJson),
          ("registry", reg'.toJson) ]

/-! ## 2. Thin UTF-8 Boundary Adapters for C11 String-ABI Callers -/

@[export leanpoo_ffi_evolution_eval_overlay]
def exportEvolutionEvalOverlay (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionEvalOverlayJson req).compress

@[export leanpoo_ffi_evolution_eval_overlay_chain]
def exportEvolutionEvalOverlayChain (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionEvalOverlayChainJson req).compress

@[export leanpoo_ffi_evolution_admit_overlay_edge]
def exportEvolutionAdmitOverlayEdge (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionAdmitOverlayEdgeJson req).compress

@[export leanpoo_ffi_evolution_admit_crossover]
def exportEvolutionAdmitCrossover (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionAdmitCrossoverJson req).compress

@[export leanpoo_ffi_evolution_admit_overlay_crossover]
def exportEvolutionAdmitOverlayCrossover (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionAdmitOverlayCrossoverJson req).compress

@[export leanpoo_ffi_evolution_verify_graph]
def exportEvolutionVerifyGraph (graphJson : String) : String :=
  match Json.parse graphJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok g => (evolutionVerifyGraphJson g).compress

@[export leanpoo_ffi_evolution_register_prototype]
def exportEvolutionRegisterPrototype (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionRegisterPrototypeJson req).compress

@[export leanpoo_ffi_evolution_materialize_prototype]
def exportEvolutionMaterializePrototype (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionMaterializePrototypeJson req).compress

@[export leanpoo_ffi_evolution_admit_registry_edge]
def exportEvolutionAdmitRegistryEdge (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionAdmitRegistryEdgeJson req).compress

@[export leanpoo_ffi_evolution_expand_variants]
def exportEvolutionExpandVariants (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionExpandVariantsJson req).compress

@[export leanpoo_ffi_evolution_admit_registry_crossover]
def exportEvolutionAdmitRegistryCrossover (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionAdmitRegistryCrossoverJson req).compress

@[export leanpoo_ffi_evolution_seal_registry_prototype]
def exportEvolutionSealRegistryPrototype (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionSealRegistryPrototypeJson req).compress

@[export leanpoo_ffi_evolution_registry_summary]
def exportEvolutionRegistrySummary (regJson : String) : String :=
  match Json.parse regJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok reg => (evolutionRegistrySummaryJson reg).compress

@[export leanpoo_ffi_evolution_admit_registry_sweep]
def exportEvolutionAdmitRegistrySweep (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionAdmitRegistrySweepJson req).compress

@[export leanpoo_ffi_evolution_verify_registry_refinement]
def exportEvolutionVerifyRegistryRefinement (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionVerifyRegistryRefinementJson req).compress

@[export leanpoo_ffi_evolution_lineage_certificate]
def exportEvolutionLineageCertificate (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionLineageCertificateJson req).compress

@[export leanpoo_ffi_evolution_reasoning_context]
def exportEvolutionReasoningContext (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionReasoningContextJson req).compress

@[export leanpoo_ffi_evolution_apply_reasoning_proposal]
def exportEvolutionApplyReasoningProposal (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionApplyReasoningProposalJson req).compress

@[export leanpoo_ffi_evolution_apply_proposal_batch]
def exportEvolutionApplyProposalBatch (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (evoFfiErrJson e).compress
  | .ok req => (evolutionApplyProposalBatchJson req).compress

end LeanPoo.FFI
