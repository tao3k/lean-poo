/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open Checkpoint Diffing & Multi-Branch Federated Reconciliation
  (`LeanPoo.Evolution.Reconciliation`).

  Pure, stateless, domain-agnostic algebraic interface for comparing and
  reconciling certified `EvolutionCheckpoint` states produced by independent
  parallel reasoning branches (e.g., AI agentic laboratories, KONT inference
  workers, or AMRR synthetic trajectory branches). External runtimes own branch
  scheduling, search heuristics, and stopping policies; this module owns
  strictly the kernel-proved diff and conflict-free federation contract:

  1. **Kernel-Certified Checkpoint Diff (`CheckpointDiff`, `diffCheckpointsE`)**:
     Verifies both input checkpoints independently via `verifyCheckpointE`,
     enforces identical immutable `kernelDigest`, and emits canonical
     `"leanpoo.checkpoint-diff.v1"` reporting exact `addedNodeIds`,
     `addedPrototypes`, `newlySealedPrototypes`, `brokenSeals`, and `refines`.
  2. **Conflict-Free Registry Federation (`reconcileRegistriesE`)**:
     Merges two `PrototypeRegistry` snapshots fail-closed on any conflicting
     prototype definition or seal mismatch, taking the deduplicated union of
     entries and sealed prototypes while proving joint monotonic refinement.
  3. **Multi-Branch Checkpoint Reconciliation (`reconcileCheckpointsE`)**:
     Verifies both checkpoints, enforces matching `rootId` and immutable
     `kernelDigest`, merges registries and lineage graphs fail-closed on any
     conflicting node or edge definition, and seals a freshly certified
     `EvolutionCheckpoint` that simultaneously refines BOTH parent branches.
  4. **Constructive Lean 4 Kernel Theorems** (`0 sorryAx`, `0 native_decide`,
     `0 Lean.ofReduceBool`):
     - `diffCheckpointsE_rejects_kernel_mismatch`
     - `diffCheckpointsE_refines_iff_no_broken_seals`
     - `mergeRegistryEntriesE_preserves_base`
     - `reconcileRegistriesE_refines_both`
     - `reconcileCheckpointsE_rejects_kernel_mismatch`
     - `reconcileCheckpointsE_refines_both`
     - `reconcileCheckpointsE_verifies`
-/

import LeanPoo.Evolution.Checkpoint

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Kernel-Certified Checkpoint Diff (`"leanpoo.checkpoint-diff.v1"`) -/

def checkpointDiffSchema : String := "leanpoo.checkpoint-diff.v1"

/-- Structured, kernel-certified delta between two independently verified
`EvolutionCheckpoint` snapshots anchored to the same immutable `kernelDigest`. -/
structure CheckpointDiff where
  schema : String := checkpointDiffSchema
  sameKernel : Bool
  kernelDigest : String
  refines : Bool
  addedNodeIds : List String
  addedPrototypes : List String
  newlySealedPrototypes : List String
  brokenSeals : List String
  beforeCheckpointId : String
  afterCheckpointId : String
  beforeCheckpointDigest : String
  afterCheckpointDigest : String

namespace CheckpointDiff

def toJson (d : CheckpointDiff) : Json :=
  Json.mkObj
    [ ("schema", .str d.schema),
      ("sameKernel", .bool d.sameKernel),
      ("kernelDigest", .str d.kernelDigest),
      ("refines", .bool d.refines),
      ("addedNodeIds", .arr (d.addedNodeIds.map Json.str).toArray),
      ("addedPrototypes", .arr (d.addedPrototypes.map Json.str).toArray),
      ("newlySealedPrototypes", .arr (d.newlySealedPrototypes.map Json.str).toArray),
      ("brokenSeals", .arr (d.brokenSeals.map Json.str).toArray),
      ("beforeCheckpointId", .str d.beforeCheckpointId),
      ("afterCheckpointId", .str d.afterCheckpointId),
      ("beforeCheckpointDigest", .str d.beforeCheckpointDigest),
      ("afterCheckpointDigest", .str d.afterCheckpointDigest) ]

end CheckpointDiff

/-- Independently verify `cpBefore` and `cpAfter`, reject any `kernelDigest`
mismatch, and compute the exact structural `CheckpointDiff`. -/
def diffCheckpointsE (cpBefore cpAfter : EvolutionCheckpoint)
    (ctx : String := "evolution-checkpoint-diff") : Except String CheckpointDiff :=
  match verifyCheckpointE cpBefore s!"{ctx}.before" with
  | .error e => .error e
  | .ok _ =>
      match verifyCheckpointE cpAfter s!"{ctx}.after" with
      | .error e => .error e
      | .ok _ =>
          if cpBefore.kernelDigest != cpAfter.kernelDigest then
            .error s!"{ctx}: kernelDigest mismatch ('{cpBefore.kernelDigest}' vs '{cpAfter.kernelDigest}')"
          else
            let addedNodes :=
              (cpAfter.graph.nodes.map LineageNode.nodeId).filter fun id =>
                !(cpBefore.graph.nodes.any fun n => n.nodeId == id)
            let addedProtos :=
              cpAfter.registry.prototypeNames.filter fun name =>
                (cpBefore.registry.lookup? name).isNone
            let newlySealed :=
              cpAfter.registry.sealedPrototypes.filter fun name =>
                !cpBefore.registry.isSealed name
            let broken := brokenSeals cpBefore.registry cpAfter.registry
            let ref := registryRefines cpBefore.registry cpAfter.registry
            .ok
              { schema := checkpointDiffSchema
                sameKernel := true
                kernelDigest := cpBefore.kernelDigest
                refines := ref
                addedNodeIds := addedNodes
                addedPrototypes := addedProtos
                newlySealedPrototypes := newlySealed
                brokenSeals := broken
                beforeCheckpointId := cpBefore.checkpointId
                afterCheckpointId := cpAfter.checkpointId
                beforeCheckpointDigest := cpBefore.checkpointDigest
                afterCheckpointDigest := cpAfter.checkpointDigest }

/-! ## 2. Conflict-Free Registry & Lineage Graph Reconciliation -/

/-- Fold `incoming` prototype entries into `base` fail-closed: identical keys
with equal canonical JSON deduplicate cleanly; divergent canonical JSON for the
same prototype name unconditionally aborts with `.error`. -/
def mergeRegistryEntriesE (base : List (String × Json)) (incoming : List (String × Json))
    (ctx : String := "evolution-reconcile-registry") : Except String (List (String × Json)) :=
  match incoming with
  | [] => .ok base
  | (k, v) :: rest =>
      match jLookup? base k with
      | none =>
          mergeRegistryEntriesE (base ++ [(k, v)]) rest ctx
      | some existing =>
          if existing.compress != v.compress then
            .error s!"{ctx}: conflicting prototype definition for '{k}'"
          else
            mergeRegistryEntriesE base rest ctx

/-- Merge two `PrototypeRegistry` snapshots conflict-free, taking the
deduplicated union of entries and sealed prototype names while failing closed on
any definition conflict or joint refinement violation. -/
def reconcileRegistriesE (regA regB : PrototypeRegistry)
    (ctx : String := "evolution-reconcile-registry") : Except String PrototypeRegistry :=
  match mergeRegistryEntriesE regA.entries regB.entries ctx with
  | .error e => .error e
  | .ok mergedEntries =>
      let extraSealed :=
        regB.sealedPrototypes.filter fun s => !regA.sealedPrototypes.contains s
      let merged : PrototypeRegistry :=
        { entries := mergedEntries
          sealedPrototypes := regA.sealedPrototypes ++ extraSealed }
      if !registryRefines regA merged || !registryRefines regB merged then
        .error s!"{ctx}: reconciled registry violates joint sealed-prototype refinement"
      else
        .ok merged

private def lineageNodeCompatible (a b : LineageNode) : Bool :=
  (a.kernelDigest == b.kernelDigest) &&
  (a.parentId? == b.parentId?) &&
  (a.secondaryParentId? == b.secondaryParentId?) &&
  (a.generation == b.generation) &&
  (a.floor == b.floor) &&
  (a.overlayPatch.compress == b.overlayPatch.compress)

private def mergeLineageNodesE (acc : List LineageNode) (incoming : List LineageNode)
    (ctx : String) : Except String (List LineageNode) :=
  match incoming with
  | [] => .ok acc
  | n :: rest =>
      match acc.find? fun x => x.nodeId == n.nodeId with
      | none => mergeLineageNodesE (acc ++ [n]) rest ctx
      | some existing =>
          if !lineageNodeCompatible existing n then
            .error s!"{ctx}: conflicting lineage node '{n.nodeId}'"
          else
            mergeLineageNodesE acc rest ctx

private def mergeLineageEdgesE (acc : List LineageEdge) (incoming : List LineageEdge)
    (ctx : String) : Except String (List LineageEdge) :=
  match incoming with
  | [] => .ok acc
  | e :: rest =>
      match acc.find? fun x => (x.fromId == e.fromId) && (x.toId == e.toId) with
      | none => mergeLineageEdgesE (acc ++ [e]) rest ctx
      | some existing =>
          if existing.step.toJson.compress != e.step.toJson.compress then
            .error s!"{ctx}: conflicting lineage edge '{e.fromId}->{e.toId}'"
          else
            mergeLineageEdgesE acc rest ctx

/-- Merge two `EvolutionGraph` lineage DAGs sharing an identical `rootId`,
failing closed on root mismatch or any conflicting node or edge definition. -/
def reconcileGraphsE (gA gB : EvolutionGraph)
    (ctx : String := "evolution-reconcile-graph") : Except String EvolutionGraph :=
  if gA.rootId != gB.rootId then
    .error s!"{ctx}: rootId mismatch ('{gA.rootId}' vs '{gB.rootId}')"
  else
    match mergeLineageNodesE gA.nodes gB.nodes ctx with
    | .error e => .error e
    | .ok mergedNodes =>
        match mergeLineageEdgesE gA.edges gB.edges ctx with
        | .error e => .error e
        | .ok mergedEdges =>
            .ok { rootId := gA.rootId, nodes := mergedNodes, edges := mergedEdges }

/-- Reconcile two independently verified `EvolutionCheckpoint` states produced
by parallel external reasoning branches into a single newly certified
`EvolutionCheckpoint`. Fails closed on invalid source checkpoints, kernel or
root mismatch, conflicting prototype/node/edge definitions, or uncertified
merged edges. -/
def reconcileCheckpointsE
    (cpA cpB : EvolutionCheckpoint)
    (mergedCheckpointId mergedSessionId : String)
    (ctx : String := "evolution-reconcile-checkpoint") : Except String EvolutionCheckpoint :=
  match verifyCheckpointE cpA s!"{ctx}.left" with
  | .error e => .error e
  | .ok _ =>
      match verifyCheckpointE cpB s!"{ctx}.right" with
      | .error e => .error e
      | .ok _ =>
          if cpA.kernelDigest != cpB.kernelDigest then
            .error s!"{ctx}: kernelDigest mismatch ('{cpA.kernelDigest}' vs '{cpB.kernelDigest}')"
          else
            match reconcileRegistriesE cpA.registry cpB.registry s!"{ctx}.registry" with
            | .error e => .error e
            | .ok mergedReg =>
                match reconcileGraphsE cpA.graph cpB.graph s!"{ctx}.graph" with
                | .error e => .error e
                | .ok mergedGraph =>
                    match createCheckpointE mergedCheckpointId mergedSessionId
                        mergedGraph mergedReg s!"{ctx}.seal" with
                    | .error e => .error e
                    | .ok cpMerged =>
                        if cpMerged.kernelDigest != cpA.kernelDigest then
                          .error s!"{ctx}: reconciled kernelDigest '{cpMerged.kernelDigest}' drifted from '{cpA.kernelDigest}'"
                        else
                          .ok cpMerged

/-! ## 3. Constructive Lean 4 Kernel Soundness Theorems -/

/-- **Diff Kernel-Mismatch Fail-Closed Theorem**: `diffCheckpointsE` rejects
any pair of checkpoints anchored to distinct immutable `kernelDigest`s. -/
theorem diffCheckpointsE_rejects_kernel_mismatch
    (cpBefore cpAfter : EvolutionCheckpoint) (ctx : String)
    (hNe : cpBefore.kernelDigest != cpAfter.kernelDigest) :
    (diffCheckpointsE cpBefore cpAfter ctx).isOk = false := by
  unfold diffCheckpointsE
  cases hB : verifyCheckpointE cpBefore s!"{ctx}.before" with
  | error _ => rfl
  | ok _ =>
      cases hA : verifyCheckpointE cpAfter s!"{ctx}.after" with
      | error _ => rfl
      | ok _ => simp [hNe, Except.isOk, Except.toBool]

/-- **Diff Refinement Soundness Theorem**: every `CheckpointDiff` emitted by
`diffCheckpointsE` confirms identical kernels, mirrors `registryRefines`
exactly, and has empty `brokenSeals` iff `d.refines = true`. -/
theorem diffCheckpointsE_refines_iff_no_broken_seals
    (cpBefore cpAfter : EvolutionCheckpoint) (ctx : String) (d : CheckpointDiff)
    (hOk : diffCheckpointsE cpBefore cpAfter ctx = .ok d) :
    d.sameKernel = true ∧
    d.refines = registryRefines cpBefore.registry cpAfter.registry ∧
    d.brokenSeals.isEmpty = d.refines := by
  unfold diffCheckpointsE at hOk
  cases hB : verifyCheckpointE cpBefore s!"{ctx}.before" with
  | error _ => rw [hB] at hOk; cases hOk
  | ok _ =>
      rw [hB] at hOk
      dsimp only at hOk
      cases hA : verifyCheckpointE cpAfter s!"{ctx}.after" with
      | error _ => rw [hA] at hOk; cases hOk
      | ok _ =>
          rw [hA] at hOk
          dsimp only at hOk
          cases hK : (cpBefore.kernelDigest != cpAfter.kernelDigest) with
          | true => simp [hK] at hOk
          | false =>
              simp only [hK, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hOk
              exact ⟨rfl, rfl, brokenSeals_empty_iff_refines cpBefore.registry cpAfter.registry⟩

private theorem find?_append_some {α : Type} (xs ys : List α) (p : α → Bool) (a : α)
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons hd tl ih =>
      simp only [List.cons_append, List.find?] at h ⊢
      cases hp : p hd with
      | true => rw [hp] at h; exact h
      | false => rw [hp] at h; exact ih h

/-- **Base-Entry Preservation Induction Theorem**: `mergeRegistryEntriesE`
never alters or deletes any prototype already bound in `base`. -/
theorem mergeRegistryEntriesE_preserves_base
    (base incoming merged : List (String × Json)) (ctx name : String) (v : Json)
    (hOk : mergeRegistryEntriesE base incoming ctx = .ok merged)
    (hBase : jLookup? base name = some v) :
    jLookup? merged name = some v := by
  induction incoming generalizing base with
  | nil =>
      simp only [mergeRegistryEntriesE] at hOk
      cases hOk
      exact hBase
  | cons hd tl ih =>
      rcases hd with ⟨k, val⟩
      simp only [mergeRegistryEntriesE] at hOk
      cases hLk : jLookup? base k with
      | none =>
          rw [hLk] at hOk
          dsimp only at hOk
          have hBase' : jLookup? (base ++ [(k, val)]) name = some v := by
            unfold jLookup? at hBase ⊢
            cases hF : base.find? (fun kv => kv.1 == name) with
            | none => rw [hF] at hBase; cases hBase
            | some kv =>
                rw [hF] at hBase
                rw [find?_append_some base [(k, val)] (fun kv => kv.1 == name) kv hF]
                exact hBase
          exact ih (base ++ [(k, val)]) hOk hBase'
      | some existing =>
          rw [hLk] at hOk
          dsimp only at hOk
          cases hCmp : (existing.compress != val.compress) with
          | true => simp [hCmp] at hOk
          | false =>
              simp only [hCmp, Bool.false_eq_true, ↓reduceIte] at hOk
              exact ih base hOk hBase

/-- **Joint Registry Refinement Theorem**: every registry emitted by
`reconcileRegistriesE` simultaneously refines BOTH parent registries. -/
theorem reconcileRegistriesE_refines_both
    (regA regB merged : PrototypeRegistry) (ctx : String)
    (hOk : reconcileRegistriesE regA regB ctx = .ok merged) :
    registryRefines regA merged = true ∧ registryRefines regB merged = true := by
  unfold reconcileRegistriesE at hOk
  cases hM : mergeRegistryEntriesE regA.entries regB.entries ctx with
  | error _ => rw [hM] at hOk; cases hOk
  | ok mergedEntries =>
      rw [hM] at hOk
      dsimp only at hOk
      let cand : PrototypeRegistry :=
        { entries := mergedEntries
          sealedPrototypes :=
            regA.sealedPrototypes ++
              regB.sealedPrototypes.filter fun s => !regA.sealedPrototypes.contains s }
      cases hA : registryRefines regA cand with
      | false =>
          rw [hA] at hOk
          simp only [Bool.not_false, Bool.true_or, ↓reduceIte] at hOk
          cases hOk
      | true =>
          cases hB : registryRefines regB cand with
          | false =>
              rw [hA, hB] at hOk
              simp only [Bool.not_true, Bool.not_false, Bool.false_or, ↓reduceIte] at hOk
              cases hOk
          | true =>
              rw [hA, hB] at hOk
              simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hOk
              exact ⟨hA, hB⟩

/-- **Reconciliation Kernel-Mismatch Fail-Closed Theorem**:
`reconcileCheckpointsE` unconditionally rejects checkpoints with distinct
immutable `kernelDigest`s. -/
theorem reconcileCheckpointsE_rejects_kernel_mismatch
    (cpA cpB : EvolutionCheckpoint)
    (mergedCheckpointId mergedSessionId ctx : String)
    (hNe : cpA.kernelDigest != cpB.kernelDigest) :
    (reconcileCheckpointsE cpA cpB mergedCheckpointId mergedSessionId ctx).isOk = false := by
  unfold reconcileCheckpointsE
  cases hA : verifyCheckpointE cpA s!"{ctx}.left" with
  | error _ => rfl
  | ok _ =>
      cases hB : verifyCheckpointE cpB s!"{ctx}.right" with
      | error _ => rfl
      | ok _ => simp [hNe, Except.isOk, Except.toBool]

/-- **Multi-Branch Joint Refinement & Certification Theorem**: whenever
`reconcileCheckpointsE` succeeds, the reconciled checkpoint simultaneously
refines BOTH `cpA.registry` and `cpB.registry`, preserves the exact immutable
`kernelDigest` of both branches, has `allEdgesCertified = true`, and binds every
node in `cpMerged.graph.nodes` to `cpA.kernelDigest`. -/
theorem reconcileCheckpointsE_refines_both
    (cpA cpB : EvolutionCheckpoint)
    (mergedCheckpointId mergedSessionId ctx : String)
    (cpMerged : EvolutionCheckpoint)
    (hOk : reconcileCheckpointsE cpA cpB mergedCheckpointId mergedSessionId ctx = .ok cpMerged) :
    registryRefines cpA.registry cpMerged.registry = true ∧
    registryRefines cpB.registry cpMerged.registry = true ∧
    cpMerged.kernelDigest = cpA.kernelDigest ∧
    cpMerged.kernelDigest = cpB.kernelDigest ∧
    cpMerged.graph.allEdgesCertified = true ∧
    ∀ n, n ∈ cpMerged.graph.nodes → n.kernelDigest = cpA.kernelDigest := by
  unfold reconcileCheckpointsE at hOk
  cases hVA : verifyCheckpointE cpA s!"{ctx}.left" with
  | error _ => rw [hVA] at hOk; cases hOk
  | ok _ =>
      rw [hVA] at hOk
      dsimp only at hOk
      cases hVB : verifyCheckpointE cpB s!"{ctx}.right" with
      | error _ => rw [hVB] at hOk; cases hOk
      | ok _ =>
          rw [hVB] at hOk
          dsimp only at hOk
          cases hK : (cpA.kernelDigest != cpB.kernelDigest) with
          | true => simp [hK] at hOk
          | false =>
              simp only [hK, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hR : reconcileRegistriesE cpA.registry cpB.registry s!"{ctx}.registry" with
              | error _ => rw [hR] at hOk; cases hOk
              | ok mergedReg =>
                  rw [hR] at hOk
                  dsimp only at hOk
                  cases hG : reconcileGraphsE cpA.graph cpB.graph s!"{ctx}.graph" with
                  | error _ => rw [hG] at hOk; cases hOk
                  | ok mergedGraph =>
                      rw [hG] at hOk
                      dsimp only at hOk
                      cases hC : createCheckpointE mergedCheckpointId mergedSessionId
                          mergedGraph mergedReg s!"{ctx}.seal" with
                      | error _ => rw [hC] at hOk; cases hOk
                      | ok cp1 =>
                          rw [hC] at hOk
                          dsimp only at hOk
                          cases hKM : (cp1.kernelDigest != cpA.kernelDigest) with
                          | true => simp [hKM] at hOk
                          | false =>
                              simp only [hKM, Bool.false_eq_true, ↓reduceIte] at hOk
                              cases hOk
                              have hRef := reconcileRegistriesE_refines_both
                                cpA.registry cpB.registry mergedReg s!"{ctx}.registry" hR
                              have hCpS := createCheckpointE_sound
                                mergedCheckpointId mergedSessionId mergedGraph mergedReg
                                s!"{ctx}.seal" cpMerged hC
                              have hAB : cpA.kernelDigest = cpB.kernelDigest := by
                                cases hBeq : (cpA.kernelDigest == cpB.kernelDigest) with
                                | true => exact eq_of_beq hBeq
                                | false => simp [bne, hBeq] at hK
                              have hMA : cpMerged.kernelDigest = cpA.kernelDigest := by
                                cases hBeq : (cpMerged.kernelDigest == cpA.kernelDigest) with
                                | true => exact eq_of_beq hBeq
                                | false => simp [bne, hBeq] at hKM
                              refine ⟨?_, ?_, hMA, hMA.trans hAB, hCpS.2.2.2.1, ?_⟩
                              · rw [hCpS.2.2.1]; exact hRef.1
                              · rw [hCpS.2.2.1]; exact hRef.2
                              · intro n hMem
                                exact (hCpS.2.2.2.2.2 n hMem).trans hMA

/-- **Reconciled Checkpoint Self-Verification Theorem**: any checkpoint emitted
by `reconcileCheckpointsE` unconditionally passes `verifyCheckpointE`. -/
theorem reconcileCheckpointsE_verifies
    (cpA cpB : EvolutionCheckpoint)
    (mergedCheckpointId mergedSessionId ctx ctx' : String)
    (cpMerged : EvolutionCheckpoint)
    (hOk : reconcileCheckpointsE cpA cpB mergedCheckpointId mergedSessionId ctx = .ok cpMerged) :
    verifyCheckpointE cpMerged ctx' = .ok cpMerged.certificate := by
  unfold reconcileCheckpointsE at hOk
  cases hVA : verifyCheckpointE cpA s!"{ctx}.left" with
  | error _ => rw [hVA] at hOk; cases hOk
  | ok _ =>
      rw [hVA] at hOk
      dsimp only at hOk
      cases hVB : verifyCheckpointE cpB s!"{ctx}.right" with
      | error _ => rw [hVB] at hOk; cases hOk
      | ok _ =>
          rw [hVB] at hOk
          dsimp only at hOk
          cases hK : (cpA.kernelDigest != cpB.kernelDigest) with
          | true => simp [hK] at hOk
          | false =>
              simp only [hK, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hR : reconcileRegistriesE cpA.registry cpB.registry s!"{ctx}.registry" with
              | error _ => rw [hR] at hOk; cases hOk
              | ok mergedReg =>
                  rw [hR] at hOk
                  dsimp only at hOk
                  cases hG : reconcileGraphsE cpA.graph cpB.graph s!"{ctx}.graph" with
                  | error _ => rw [hG] at hOk; cases hOk
                  | ok mergedGraph =>
                      rw [hG] at hOk
                      dsimp only at hOk
                      cases hC : createCheckpointE mergedCheckpointId mergedSessionId
                          mergedGraph mergedReg s!"{ctx}.seal" with
                      | error _ => rw [hC] at hOk; cases hOk
                      | ok cp1 =>
                          rw [hC] at hOk
                          dsimp only at hOk
                          cases hKM : (cp1.kernelDigest != cpA.kernelDigest) with
                          | true => simp [hKM] at hOk
                          | false =>
                              simp only [hKM, Bool.false_eq_true, ↓reduceIte] at hOk
                              cases hOk
                              exact createCheckpointE_verifies
                                mergedCheckpointId mergedSessionId mergedGraph mergedReg
                                s!"{ctx}.seal" ctx' cpMerged hC

end LeanPoo.Evolution
