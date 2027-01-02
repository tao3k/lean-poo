/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Atomic Variant-Sweep Graph Admission, Monotonic Sealing & Registry Reflection
  (`LeanPoo.Evolution.SweepAdmission`).

  Closes the end-to-end declarative interface between parametric `$variants`
  expansion (`LeanPoo.Evolution.VariantAlgebra`) and transactional `EvolutionGraph`
  plus `PrototypeRegistry` evolution so external reasoning engines (e.g., KONT,
  Gerbil Scheme, Bun, Rust) can:

  1. **Monotonically Seal Verified Prototypes (`sealRegistryPrototypeE`)**:
     Permanently promotes any registered prototype into `sealedPrototypes` so
     subsequent reorganization or mutation rounds can never weaken or overwrite
     it, backed by constructive kernel theorems:
     - `sealRegistryPrototypeE_rejects_unknown`
     - `sealRegistryPrototypeE_preserves_entries`
     - `sealRegistryPrototypeE_preserves_sealed_members`
     - `sealRegistryPrototypeE_contains_sealed`
  2. **Inspect Registry Seal Boundaries Losslessly (`registrySummaryJson`)**:
     Exposes exact sealed vs. mutable prototype inventories without prose
     summarization drift.
  3. **Atomically Admit Multi-Branch `$variants` Sweeps (`admitRegistryVariantSweep`)**:
     Expands a declarative `$variants` family via `expandRegistryVariantsE`,
     verifies exact lineage continuity with `parentNode.floor` and exact binding
     bijection, registers each variant in `PrototypeRegistry`, and admits every
     branch into `EvolutionGraph` **all-or-nothing**. Any single omitted ancestor,
     floor weakening, sealed-name collision, duplicate `childId`, or non-improved
     step aborts the entire sweep without mutating graph or registry state, backed
     by constructive Lean 4 kernel theorems (`0 sorryAx`, `0 native_decide`,
     `0 Lean.ofReduceBool`).

  Pure declarative interface: zero loop controllers, zero stopping policies,
  zero domain hardcoding.
-/

import LeanPoo.Evolution.JsonCodec
import LeanPoo.Evolution.VariantAlgebra

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Monotonic Prototype Sealing & Lossless Registry Reflection -/

/-- Monotonically promote an existing prototype `name` in `reg` into
`reg.sealedPrototypes`. Fails closed if `name` is not registered; idempotent if
already sealed. -/
def sealRegistryPrototypeE (reg : PrototypeRegistry) (name : String)
    (ctx : String := "evolution-seal") : Except String PrototypeRegistry :=
  match reg.lookup? name with
  | none => .error s!"{ctx}: cannot seal unknown prototype '{name}'"
  | some _ =>
      if reg.isSealed name then
        .ok reg
      else
        .ok { entries := reg.entries
              sealedPrototypes := reg.sealedPrototypes ++ [name] }

/-- **Unknown Seal Rejection**: sealing a prototype absent from `reg` always
fails closed. -/
theorem sealRegistryPrototypeE_rejects_unknown
    (reg : PrototypeRegistry) (name ctx : String)
    (hNone : reg.lookup? name = none) :
    (sealRegistryPrototypeE reg name ctx).isOk = false := by
  unfold sealRegistryPrototypeE
  rw [hNone]
  rfl

/-- **Entry Preservation Under Sealing**: sealing never modifies or drops any
prototype definition in `reg.entries`. -/
theorem sealRegistryPrototypeE_preserves_entries
    (reg reg' : PrototypeRegistry) (name ctx : String)
    (hOk : sealRegistryPrototypeE reg name ctx = .ok reg') :
    reg'.entries = reg.entries := by
  unfold sealRegistryPrototypeE at hOk
  cases hLook : reg.lookup? name with
  | none => rw [hLook] at hOk; cases hOk
  | some _ =>
      rw [hLook] at hOk
      dsimp only at hOk
      split at hOk <;> (cases hOk; rfl)

/-- **Monotonic Seal Set Preservation**: every previously sealed prototype
remains sealed after `sealRegistryPrototypeE`. -/
theorem sealRegistryPrototypeE_preserves_sealed_members
    (reg reg' : PrototypeRegistry) (name ctx : String)
    (hOk : sealRegistryPrototypeE reg name ctx = .ok reg') :
    ∀ s, s ∈ reg.sealedPrototypes → s ∈ reg'.sealedPrototypes := by
  unfold sealRegistryPrototypeE at hOk
  cases hLook : reg.lookup? name with
  | none => rw [hLook] at hOk; cases hOk
  | some _ =>
      rw [hLook] at hOk
      dsimp only at hOk
      split at hOk
      · cases hOk; intro s hMem; exact hMem
      · cases hOk; intro s hMem; exact List.mem_append_left _ hMem

/-- **Target Seal Guarantee**: upon success, `name` is provably sealed in
`reg'`. -/
theorem sealRegistryPrototypeE_contains_sealed
    (reg reg' : PrototypeRegistry) (name ctx : String)
    (hOk : sealRegistryPrototypeE reg name ctx = .ok reg') :
    reg'.isSealed name = true := by
  unfold sealRegistryPrototypeE at hOk
  cases hLook : reg.lookup? name with
  | none => rw [hLook] at hOk; cases hOk
  | some _ =>
      rw [hLook] at hOk
      cases hSeal : reg.isSealed name with
      | true =>
          simp only [hSeal, ↓reduceIte] at hOk
          cases hOk
          exact hSeal
      | false =>
          simp only [hSeal, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hOk
          simp [PrototypeRegistry.isSealed]

/-- **Registration Seal-Monotonicity Lemma**: `registerPrototypeE` never removes
any name from `reg.sealedPrototypes`. -/
theorem registerPrototypeE_preserves_sealed
    (reg reg' : PrototypeRegistry) (name : String) (candidateProto : Json)
    (sealAfter : Bool) (ctx : String)
    (hOk : registerPrototypeE reg name candidateProto sealAfter ctx = .ok reg') :
    ∀ s, s ∈ reg.sealedPrototypes → s ∈ reg'.sealedPrototypes := by
  unfold registerPrototypeE at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · cases candidateProto with
      | obj _ =>
          dsimp only at hOk
          cases hLook : reg.lookup? name with
          | none =>
              rw [hLook] at hOk
              cases hOk
              intro s hMem
              dsimp only
              split
              · exact List.mem_append_left _ hMem
              · exact hMem
          | some existing =>
              rw [hLook] at hOk
              dsimp only at hOk
              cases hM : jsonCheckedMergeE existing _ _ with
              | error _ => rw [hM] at hOk; cases hOk
              | ok _ =>
                  rw [hM] at hOk
                  cases hOk
                  intro s hMem
                  dsimp only
                  split
                  · exact List.mem_append_left _ hMem
                  · exact hMem
      | null | bool _ | num _ | str _ | arr _ => cases hOk

/-- Deterministic, canonical (lexicographically sorted), lossless structural
reflection over a `PrototypeRegistry` exposing sealed vs. mutable surfaces to
external reasoning engines. Canonical ordering guarantees invariance under JSON
object-key roundtrips regardless of prototype registration order. -/
def registrySummaryJson (reg : PrototypeRegistry) : Json :=
  let allNames := reg.prototypeNames.mergeSort (· ≤ ·)
  let sealedNames := reg.sealedPrototypes.mergeSort (· ≤ ·)
  let mutableNames := allNames.filter fun n => !reg.isSealed n
  Json.mkObj
    [ ("entryCount", Lean.toJson allNames.length),
      ("sealedCount", Lean.toJson sealedNames.length),
      ("mutableCount", Lean.toJson mutableNames.length),
      ("sealedPrototypes", .arr (sealedNames.map Json.str).toArray),
      ("mutablePrototypes", .arr (mutableNames.map Json.str).toArray),
      ("allPrototypes", .arr (allNames.map Json.str).toArray) ]

/-! ## 2. Atomic Multi-Branch `$variants` Sweep Admission -/

/-- Caller-supplied lineage binding for one materialized variant in an atomic
`$variants` sweep admission. -/
structure SweepVariantBinding where
  childId : String
  protoName : String
  reasoningTraceId : String := ""
  rationale : String := ""
  sealVariant : Bool := false
  newlyDiscovered : List ArchiveRecord := []
  newlyRepairedCount : Nat := 0

/-- Decode a single `SweepVariantBinding` from JSON. -/
def decodeSweepVariantBindingE (j : Json) (ctx : String := "evolution-sweep-binding") :
    Except String SweepVariantBinding := do
  let childId ←
    match j.getObjVal? "childId" with
    | .ok (.str s) => pure s
    | _ => .error s!"{ctx}: missing required string field 'childId'"
  let protoName ←
    match j.getObjVal? "protoName" with
    | .ok (.str s) => pure s
    | _ => .error s!"{ctx}: missing required string field 'protoName'"
  let traceId :=
    match j.getObjVal? "reasoningTraceId" with
    | .ok (.str s) => s
    | _ => ""
  let rationale :=
    match j.getObjVal? "rationale" with
    | .ok (.str s) => s
    | _ => ""
  let sealVariant :=
    match j.getObjVal? "sealVariant" with
    | .ok (.bool b) => b
    | _ => false
  let newlyDiscovered ←
    match j.getObjVal? "newlyDiscovered" with
    | .error _ => pure []
    | .ok (.arr xs) =>
        xs.toList.mapM fun item => decodeArchiveRecordE item s!"{ctx}.newlyDiscovered"
    | .ok _ => .error s!"{ctx}: 'newlyDiscovered' must be an array"
  let newlyRepairedCount ←
    match j.getObjVal? "newlyRepairedCount" with
    | .error _ => pure 0
    | .ok (.num n) =>
        if n.exponent == 0 && n.mantissa >= 0 then
          pure n.mantissa.toNat
        else
          .error s!"{ctx}: 'newlyRepairedCount' must be a non-negative integer"
    | .ok _ => .error s!"{ctx}: 'newlyRepairedCount' must be a non-negative integer"
  pure
    { childId := childId
      protoName := protoName
      reasoningTraceId := traceId
      rationale := rationale
      sealVariant := sealVariant
      newlyDiscovered := newlyDiscovered
      newlyRepairedCount := newlyRepairedCount }

/-- Result of an atomic multi-branch `$variants` sweep admission into
`(EvolutionGraph × PrototypeRegistry)`. -/
structure SweepAdmissionResult where
  graph : EvolutionGraph
  registry : PrototypeRegistry
  sweep : VariantSweepResult
  admittedChildIds : List String

private theorem admitEdge_counts (g g' : EvolutionGraph) (child : LineageNode)
    (edge : LineageEdge)
    (hAdm : g.admitEdge child edge = .admitted g') :
    g'.nodes.length = g.nodes.length + 1 ∧ g'.edges.length = g.edges.length + 1 := by
  unfold EvolutionGraph.admitEdge at hAdm
  cases hP : g.findNode? edge.fromId with
  | none => rw [hP] at hAdm; cases hAdm
  | some _ =>
      rw [hP] at hAdm
      dsimp only at hAdm
      split at hAdm
      · cases hAdm
      · split at hAdm
        · cases hAdm
        · split at hAdm
          · cases hAdm
          · cases hAdm
            simp

/-- Transactionally register and admit each `(MaterializedVariant, SweepVariantBinding)`
pair as a direct certified child of `parent` in `(g, reg)`. If any single pair
fails registration or `EvolutionGraph.admitEdge`, the entire fold aborts with
`.error` and no partial mutation escapes. -/
def admitSweepChildrenE (g : EvolutionGraph) (reg : PrototypeRegistry)
    (parent : LineageNode) :
    List (MaterializedVariant × SweepVariantBinding) → String →
    Except String (EvolutionGraph × PrototypeRegistry)
  | [], _ => .ok (g, reg)
  | (v, b) :: rest, ctx =>
      match registerPrototypeE reg b.protoName v.config b.sealVariant s!"{ctx}.reg.{b.protoName}" with
      | .error err => .error err
      | .ok reg1 =>
          let step : EvolutionStep :=
            { generation := parent.generation + 1
              boundary :=
                { kernelDigestBefore := parent.kernelDigest
                  kernelDigestAfter := parent.kernelDigest
                  sealedConstraintsPreserved := true }
              floorBefore := parent.floor
              floorAfter := v.floor
              priorArchive := parent.archive
              newlyDiscovered := b.newlyDiscovered
              newlyRepairedCount := b.newlyRepairedCount }
          let childNode : LineageNode :=
            { nodeId := b.childId
              parentId? := some parent.nodeId
              generation := parent.generation + 1
              reasoningTraceId := b.reasoningTraceId
              kernelDigest := parent.kernelDigest
              floor := v.floor
              overlayPatch := v.config
              archive := parent.archive ++ b.newlyDiscovered }
          let edge : LineageEdge :=
            { fromId := parent.nodeId
              toId := b.childId
              rationale := b.rationale
              step := step }
          match g.admitEdge childNode edge with
          | .rejected verdict reason =>
              .error s!"{ctx}.{b.childId}: rejected ({verdict.label}): {reason}"
          | .admitted g1 =>
              admitSweepChildrenE g1 reg1 parent rest ctx

/-- Inductive atomicity theorem for `admitSweepChildrenE`: a successful fold
appends exactly `items.length` nodes and `items.length` edges and preserves all
previously sealed prototypes in `reg`. -/
theorem admitSweepChildrenE_counts_and_sealed
    (g g' : EvolutionGraph) (reg reg' : PrototypeRegistry)
    (parent : LineageNode) (items : List (MaterializedVariant × SweepVariantBinding))
    (ctx : String)
    (hOk : admitSweepChildrenE g reg parent items ctx = .ok (g', reg')) :
    g'.nodes.length = g.nodes.length + items.length ∧
    g'.edges.length = g.edges.length + items.length ∧
    (∀ s, s ∈ reg.sealedPrototypes → s ∈ reg'.sealedPrototypes) := by
  induction items generalizing g reg with
  | nil =>
      simp only [admitSweepChildrenE] at hOk
      cases hOk
      exact ⟨by simp, by simp, fun _ h => h⟩
  | cons pair rest ih =>
      rcases pair with ⟨v, b⟩
      unfold admitSweepChildrenE at hOk
      cases hReg : registerPrototypeE reg b.protoName v.config b.sealVariant s!"{ctx}.reg.{b.protoName}" with
      | error _ => rw [hReg] at hOk; cases hOk
      | ok reg1 =>
          rw [hReg] at hOk
          dsimp only at hOk
          cases hAdm : g.admitEdge _ _ with
          | rejected _ _ => rw [hAdm] at hOk; cases hOk
          | admitted g1 =>
              rw [hAdm] at hOk
              have ⟨hN1, hE1⟩ := admitEdge_counts g g1 _ _ hAdm
              have hS1 := registerPrototypeE_preserves_sealed reg reg1 b.protoName v.config b.sealVariant _ hReg
              have ⟨hNRest, hERest, hSRest⟩ := ih g1 reg1 hOk
              refine ⟨?_, ?_, ?_⟩
              · simp only [List.length_cons]; omega
              · simp only [List.length_cons]; omega
              · intro s hMem
                exact hSRest s (hS1 s hMem)

/-- Atomically expand a declarative `$variants` family against `reg` and admit
every materialized variant into `(g, reg)` as a certified child of `parentId`:
1. Fails closed if `parentId` is absent from `g`;
2. Fails closed if `expandRegistryVariantsE` fails (missing base, omitted C3
   ancestor, C4 contract violation, empty batch, or any floor-weakening variant);
3. Fails closed if `parent.floor != sweep.baseFloor` (lineage continuity);
4. Fails closed if `bindings.length != sweep.variants.length` (no silent drop);
5. Transactionally registers and admits all `(variant, binding)` pairs; any
   sealed-name collision, duplicate `childId`, or non-improved step aborts the
   entire batch with zero partial mutation. -/
def EvolutionGraph.admitRegistryVariantSweep (g : EvolutionGraph)
    (reg : PrototypeRegistry) (parentId baseProtoName : String)
    (familySpec : Json) (bindings : List SweepVariantBinding)
    (ctx : String := "evolution-sweep-admit") :
    Except String SweepAdmissionResult :=
  match g.findNode? parentId with
  | none => .error s!"{ctx}: parent node '{parentId}' not found"
  | some parent =>
      match expandRegistryVariantsE reg baseProtoName familySpec ctx with
      | .error err => .error err
      | .ok sweep =>
          if parent.floor != sweep.baseFloor then
            .error s!"{ctx}: parent '{parentId}' floor does not match base prototype '{baseProtoName}' floor"
          else if bindings.length != sweep.variants.length then
            .error s!"{ctx}: binding count ({bindings.length}) must match variant count ({sweep.variants.length})"
          else
            match admitSweepChildrenE g reg parent (sweep.variants.zip bindings) ctx with
            | .error err => .error err
            | .ok (g', reg') =>
                .ok { graph := g'
                      registry := reg'
                      sweep := sweep
                      admittedChildIds := bindings.map (·.childId) }

/-- **Missing Parent Rejection**: if `parentId` is absent from `g`,
`admitRegistryVariantSweep` unconditionally fails closed. -/
theorem admitRegistryVariantSweep_rejects_missing_parent
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (parentId baseProtoName : String) (familySpec : Json)
    (bindings : List SweepVariantBinding) (ctx : String)
    (hNone : g.findNode? parentId = none) :
    (g.admitRegistryVariantSweep reg parentId baseProtoName familySpec bindings ctx).isOk = false := by
  unfold EvolutionGraph.admitRegistryVariantSweep
  rw [hNone]
  rfl

/-- **Sweep Failure Rejection**: whenever `expandRegistryVariantsE` fails (e.g.,
omitted ancestor, C4 violation, or a single floor-weakening variant),
`admitRegistryVariantSweep` unconditionally fails closed. -/
theorem admitRegistryVariantSweep_rejects_sweep_failure
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (parentId baseProtoName : String) (familySpec : Json)
    (bindings : List SweepVariantBinding) (ctx : String)
    (hFail : (expandRegistryVariantsE reg baseProtoName familySpec ctx).isOk = false) :
    (g.admitRegistryVariantSweep reg parentId baseProtoName familySpec bindings ctx).isOk = false := by
  unfold EvolutionGraph.admitRegistryVariantSweep
  cases hFind : g.findNode? parentId with
  | none => rfl
  | some _ =>
      dsimp only
      cases hSw : expandRegistryVariantsE reg baseProtoName familySpec ctx with
      | error _ => rfl
      | ok _ => rw [hSw] at hFail; cases hFail

/-- **Binding Count Mismatch Rejection**: if `bindings.length ≠ sweep.variants.length`,
`admitRegistryVariantSweep` fails closed so variants are never silently dropped. -/
theorem admitRegistryVariantSweep_rejects_binding_mismatch
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (parentId baseProtoName : String) (familySpec : Json)
    (bindings : List SweepVariantBinding) (ctx : String)
    (sweep : VariantSweepResult)
    (hSw : expandRegistryVariantsE reg baseProtoName familySpec ctx = .ok sweep)
    (hNe : bindings.length ≠ sweep.variants.length) :
    (g.admitRegistryVariantSweep reg parentId baseProtoName familySpec bindings ctx).isOk = false := by
  unfold EvolutionGraph.admitRegistryVariantSweep
  cases hFind : g.findNode? parentId with
  | none => rfl
  | some parent =>
      simp only [hSw]
      split
      · rfl
      · have hBne : (bindings.length != sweep.variants.length) = true := by
          simp [bne, hNe]
        simp only [hBne, ↓reduceIte]
        rfl

/-- **Atomic Sweep Admission Soundness Theorem**: whenever
`admitRegistryVariantSweep` succeeds with `res`:
1. `res.graph` appends exactly `res.sweep.variants.length` nodes and edges;
2. `baseProtoName` is present in `res.sweep.ancestorOrder`;
3. Every variant in `res.sweep.variants` dominates `res.sweep.baseFloor`;
4. Every previously sealed prototype in `reg` remains sealed in `res.registry`. -/
theorem admitRegistryVariantSweep_sound
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (parentId baseProtoName : String) (familySpec : Json)
    (bindings : List SweepVariantBinding) (ctx : String)
    (res : SweepAdmissionResult)
    (hOk : g.admitRegistryVariantSweep reg parentId baseProtoName familySpec bindings ctx = .ok res) :
    res.graph.nodes.length = g.nodes.length + res.sweep.variants.length ∧
    res.graph.edges.length = g.edges.length + res.sweep.variants.length ∧
    res.sweep.ancestorOrder.contains baseProtoName = true ∧
    (∀ v ∈ res.sweep.variants, res.sweep.baseFloor.monotoneLe v.floor = true) ∧
    (∀ s, s ∈ reg.sealedPrototypes → s ∈ res.registry.sealedPrototypes) := by
  unfold EvolutionGraph.admitRegistryVariantSweep at hOk
  cases hFind : g.findNode? parentId with
  | none => rw [hFind] at hOk; cases hOk
  | some parent =>
      rw [hFind] at hOk
      dsimp only at hOk
      cases hSw : expandRegistryVariantsE reg baseProtoName familySpec ctx with
      | error _ => rw [hSw] at hOk; cases hOk
      | ok sweep =>
          rw [hSw] at hOk
          dsimp only at hOk
          cases hFl : (parent.floor != sweep.baseFloor) with
          | true =>
              simp only [hFl, ↓reduceIte] at hOk; cases hOk
          | false =>
              simp only [hFl, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hLen : (bindings.length != sweep.variants.length) with
              | true =>
                  simp only [hLen, ↓reduceIte] at hOk; cases hOk
              | false =>
                  simp only [hLen, Bool.false_eq_true, ↓reduceIte] at hOk
                  have hLenEq : bindings.length = sweep.variants.length := by
                    simpa [bne] using hLen
                  cases hFold : admitSweepChildrenE g reg parent (sweep.variants.zip bindings) ctx with
                  | error _ => rw [hFold] at hOk; cases hOk
                  | ok pair =>
                      rcases pair with ⟨g', reg'⟩
                      rw [hFold] at hOk
                      cases hOk
                      have ⟨hN, hE, hSeal⟩ :=
                        admitSweepChildrenE_counts_and_sealed g g' reg reg' parent _ ctx hFold
                      have ⟨hAnc, _, hMono⟩ :=
                        expandRegistryVariantsE_all_monotone_sound reg baseProtoName familySpec ctx sweep hSw
                      have hZipLen : (sweep.variants.zip bindings).length = sweep.variants.length := by
                        rw [List.length_zip, hLenEq, Nat.min_self]
                      rw [hZipLen] at hN hE
                      exact ⟨hN, hE, hAnc, hMono, hSeal⟩

end LeanPoo.Evolution
