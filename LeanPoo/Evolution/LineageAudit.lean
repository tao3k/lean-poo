/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Monotonic Registry Refinement, Structural Registry Diff & Tamper-Evident
  Lineage Certificates (`LeanPoo.Evolution.LineageAudit`).

  Pure declarative audit and provenance algebra over `PrototypeRegistry` and
  `EvolutionGraph` so external reasoning engines and CI verifiers (e.g., KONT,
  Gerbil Scheme, Bun, Rust) can mechanically certify longitudinal evolution:

  1. **Monotonic Registry Refinement (`registryRefines`)**:
     Decidable preorder over `(before after : PrototypeRegistry)` checking that
     every prototype sealed in `before` remains sealed in `after` AND retains
     its exact JSON definition in `after.entries`, backed by constructive Lean 4
     kernel theorems (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`):
     - `registryRefines_refl`, `registryRefines_trans`
     - `sealRegistryPrototypeE_refines`
     - `registerPrototypeE_refines`
     - `admitSweepChildrenE_refines`
     - `admitRegistryVariantSweep_refines`
  2. **Lossless Structural Registry Diff (`diffRegistriesJson`)**:
     Reports `refines`, `addedPrototypes`, `newlySealedPrototypes`, and exact
     `brokenSeals` (`brokenSeals_empty_iff_refines`).
  3. **Tamper-Evident Lineage Certificate (`LineageCertificate`,
     `extractLineageCertificateE`)**:
     Fails closed unless the root exists, `g.allEdgesCertified = true`, and
     every vertex in `g.nodes` matches `root.kernelDigest`, emitting a
     canonical `"leanpoo.evolution-certificate.v1"` provenance artifact
     combining graph certification, Pareto frontier IDs, and registry seal
     summary (`extractLineageCertificateE_rejects_uncertified`,
     `extractLineageCertificateE_rejects_kernel_drift`,
     `extractLineageCertificateE_sound`).
-/

import LeanPoo.Evolution.SweepAdmission

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Monotonic Registry Refinement Preorder -/

/-- A single prototype name `name` sealed in `before` is preserved in `after`
iff `name` remains sealed in `after` and its canonical JSON definition in
`after.entries` matches `before.lookup? name`. -/
def sealedPreservedIn (before after : PrototypeRegistry) (name : String) : Bool :=
  after.isSealed name &&
    ((after.lookup? name).map Json.compress == (before.lookup? name).map Json.compress)

/-- Decidable monotonic refinement relation between two `PrototypeRegistry`
snapshots: every prototype sealed in `before` remains sealed and definitionally
identical in `after`. -/
def registryRefines (before after : PrototypeRegistry) : Bool :=
  before.sealedPrototypes.all (sealedPreservedIn before after)

/-- List of previously sealed prototype names whose seal or definition was
broken between `before` and `after`. -/
def brokenSeals (before after : PrototypeRegistry) : List String :=
  before.sealedPrototypes.filter fun s => !sealedPreservedIn before after s

/-- **Broken-Seals Equivalence Theorem**: `brokenSeals` is empty iff
`registryRefines before after = true`. -/
theorem brokenSeals_empty_iff_refines (before after : PrototypeRegistry) :
    (brokenSeals before after).isEmpty = registryRefines before after := by
  unfold brokenSeals registryRefines
  induction before.sealedPrototypes with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.filter, List.all]
      cases h : sealedPreservedIn before after hd with
      | true =>
          simp only [Bool.not_true, Bool.true_and]
          exact ih
      | false =>
          simp [List.isEmpty]

/-- **Reflexivity**: every `PrototypeRegistry` refines itself. -/
theorem registryRefines_refl (reg : PrototypeRegistry) :
    registryRefines reg reg = true := by
  unfold registryRefines
  rw [List.all_eq_true]
  intro s hMem
  unfold sealedPreservedIn PrototypeRegistry.isSealed
  simp [hMem]

/-- **Transitivity**: monotonic registry refinement composes across arbitrary
multi-step evolution chains. -/
theorem registryRefines_trans {r1 r2 r3 : PrototypeRegistry}
    (h12 : registryRefines r1 r2 = true)
    (h23 : registryRefines r2 r3 = true) :
    registryRefines r1 r3 = true := by
  unfold registryRefines at h12 h23 ⊢
  rw [List.all_eq_true] at h12 h23 ⊢
  intro s hMem1
  have hp12 := h12 s hMem1
  unfold sealedPreservedIn at hp12 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hp12 ⊢
  rcases hp12 with ⟨hSeal2, hEq12⟩
  have hMem2 : s ∈ r2.sealedPrototypes := List.contains_iff_mem.mp hSeal2
  have hp23 := h23 s hMem2
  unfold sealedPreservedIn at hp23
  simp only [Bool.and_eq_true, beq_iff_eq] at hp23
  rcases hp23 with ⟨hSeal3, hEq23⟩
  exact ⟨hSeal3, hEq23.trans hEq12⟩

/-- **Sealing Refinement Theorem**: monotonic sealing via
`sealRegistryPrototypeE` always produces a registry refining `reg`. -/
theorem sealRegistryPrototypeE_refines
    (reg reg' : PrototypeRegistry) (name ctx : String)
    (hOk : sealRegistryPrototypeE reg name ctx = .ok reg') :
    registryRefines reg reg' = true := by
  have hEntries := sealRegistryPrototypeE_preserves_entries reg reg' name ctx hOk
  have hSealed := sealRegistryPrototypeE_preserves_sealed_members reg reg' name ctx hOk
  unfold registryRefines
  rw [List.all_eq_true]
  intro s hMem
  unfold sealedPreservedIn PrototypeRegistry.isSealed PrototypeRegistry.lookup?
  rw [hEntries]
  simp [hSealed s hMem]

private theorem registerPrototypeE_name_not_sealed
    (reg reg' : PrototypeRegistry) (name : String) (candidateProto : Json)
    (sealAfter : Bool) (ctx : String)
    (hOk : registerPrototypeE reg name candidateProto sealAfter ctx = .ok reg') :
    reg.isSealed name = false := by
  unfold registerPrototypeE at hOk
  cases hEmp : name.isEmpty with
  | true =>
      simp only [hEmp, ↓reduceIte] at hOk
      cases hOk
  | false =>
      simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hSeal : reg.isSealed name with
      | true =>
          simp only [hSeal, ↓reduceIte] at hOk
          cases hOk
      | false => rfl

/-- **Registration Refinement Theorem**: any lawful `registerPrototypeE`
transition preserves all previously sealed prototypes and their exact JSON
definitions, so `registryRefines reg reg' = true`. -/
theorem registerPrototypeE_refines
    (reg reg' : PrototypeRegistry) (name : String) (candidateProto : Json)
    (sealAfter : Bool) (ctx : String)
    (hOk : registerPrototypeE reg name candidateProto sealAfter ctx = .ok reg') :
    registryRefines reg reg' = true := by
  have hNotSealed := registerPrototypeE_name_not_sealed reg reg' name candidateProto sealAfter ctx hOk
  unfold registryRefines
  rw [List.all_eq_true]
  intro s hMem
  have hSealS : reg.isSealed s = true := List.contains_iff_mem.mpr hMem
  have hNe : s ≠ name := by
    intro hEq
    subst hEq
    rw [hSealS] at hNotSealed
    cases hNotSealed
  have hSealS' : reg'.isSealed s = true :=
    List.contains_iff_mem.mpr
      (registerPrototypeE_preserves_sealed_members reg reg' name candidateProto sealAfter ctx s hOk hMem)
  have hLookEq : reg'.lookup? s = reg.lookup? s :=
    registerPrototypeE_preserves_unrelated_entry reg reg' name s candidateProto sealAfter ctx hOk hNe
  unfold sealedPreservedIn
  simp [hSealS', hLookEq]

/-- **Sweep-Fold Refinement Theorem**: every successful `admitSweepChildrenE`
fold refines the starting registry. -/
theorem admitSweepChildrenE_refines
    (g g' : EvolutionGraph) (reg reg' : PrototypeRegistry)
    (parent : LineageNode) (items : List (MaterializedVariant × SweepVariantBinding))
    (ctx : String)
    (hOk : admitSweepChildrenE g reg parent items ctx = .ok (g', reg')) :
    registryRefines reg reg' = true := by
  induction items generalizing g reg with
  | nil =>
      simp only [admitSweepChildrenE] at hOk
      cases hOk
      exact registryRefines_refl _
  | cons hd tl ih =>
      rcases hd with ⟨v, b⟩
      simp only [admitSweepChildrenE] at hOk
      cases hReg : registerPrototypeE reg b.protoName v.config b.sealVariant s!"{ctx}.reg.{b.protoName}" with
      | error _ => rw [hReg] at hOk; cases hOk
      | ok reg1 =>
          rw [hReg] at hOk
          dsimp only at hOk
          cases hAdm : g.admitEdge _ _ with
          | rejected _ _ => rw [hAdm] at hOk; cases hOk
          | admitted g1 =>
              rw [hAdm] at hOk
              have hStep := registerPrototypeE_refines reg reg1 b.protoName v.config b.sealVariant _ hReg
              have hRest := ih g1 reg1 hOk
              exact registryRefines_trans hStep hRest

/-- **Atomic Sweep Admission Refinement Theorem**: any successful
`admitRegistryVariantSweep` transition produces a registry provably refining
`reg`. -/
theorem admitRegistryVariantSweep_refines
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (parentId baseProtoName : String) (familySpec : Json)
    (bindings : List SweepVariantBinding) (ctx : String)
    (res : SweepAdmissionResult)
    (hOk : g.admitRegistryVariantSweep reg parentId baseProtoName familySpec bindings ctx = .ok res) :
    registryRefines reg res.registry = true := by
  unfold EvolutionGraph.admitRegistryVariantSweep at hOk
  cases hP : g.findNode? parentId with
  | none => rw [hP] at hOk; cases hOk
  | some parent =>
      rw [hP] at hOk
      dsimp only at hOk
      cases hSw : expandRegistryVariantsE reg baseProtoName familySpec ctx with
      | error _ => rw [hSw] at hOk; cases hOk
      | ok sweep =>
          rw [hSw] at hOk
          dsimp only at hOk
          split at hOk
          · cases hOk
          · split at hOk
            · cases hOk
            · cases hFold : admitSweepChildrenE g reg parent (sweep.variants.zip bindings) ctx with
              | error _ => rw [hFold] at hOk; cases hOk
              | ok pair =>
                  rw [hFold] at hOk
                  cases hOk
                  exact admitSweepChildrenE_refines g pair.1 reg pair.2 parent
                    (sweep.variants.zip bindings) ctx hFold

/-! ## 2. Lossless Structural Registry Diff -/

/-- Lossless structural diff between two `PrototypeRegistry` snapshots exposing
added prototypes, newly sealed prototypes, refinement verdict, and any broken
seals. -/
def diffRegistriesJson (before after : PrototypeRegistry) : Json :=
  let beforeNames := before.prototypeNames
  let afterNames := after.prototypeNames
  let added := afterNames.filter fun n => !beforeNames.contains n
  let newlySealed := after.sealedPrototypes.filter fun s => !before.sealedPrototypes.contains s
  let broken := brokenSeals before after
  Json.mkObj
    [ ("refines", .bool (registryRefines before after)),
      ("beforeEntryCount", Lean.toJson beforeNames.length),
      ("afterEntryCount", Lean.toJson afterNames.length),
      ("beforeSealedCount", Lean.toJson before.sealedPrototypes.length),
      ("afterSealedCount", Lean.toJson after.sealedPrototypes.length),
      ("addedPrototypes", .arr (added.map Json.str).toArray),
      ("newlySealedPrototypes", .arr (newlySealed.map Json.str).toArray),
      ("brokenSeals", .arr (broken.map Json.str).toArray) ]

/-! ## 3. Tamper-Evident Lineage Certificate -/

/-- Canonical, model-agnostic provenance certificate over a kernel-certified
`(EvolutionGraph, PrototypeRegistry)` snapshot. -/
structure LineageCertificate where
  schema : String := "leanpoo.evolution-certificate.v1"
  rootId : String
  kernelDigest : String
  nodeCount : Nat
  edgeCount : Nat
  allEdgesCertified : Bool
  paretoFrontierIds : List String
  registrySummary : Json

namespace LineageCertificate

def toJson (c : LineageCertificate) : Json :=
  Json.mkObj
    [ ("schema", .str c.schema),
      ("rootId", .str c.rootId),
      ("kernelDigest", .str c.kernelDigest),
      ("nodeCount", Lean.toJson c.nodeCount),
      ("edgeCount", Lean.toJson c.edgeCount),
      ("allEdgesCertified", .bool c.allEdgesCertified),
      ("paretoFrontierIds", .arr (c.paretoFrontierIds.map Json.str).toArray),
      ("registrySummary", c.registrySummary) ]

end LineageCertificate

/-- Extract a tamper-evident `LineageCertificate` from `(g, reg)`. Fails closed
unless `g.rootId` exists, `g.allEdgesCertified = true`, and every node in
`g.nodes` shares `root.kernelDigest`. -/
def extractLineageCertificateE (g : EvolutionGraph) (reg : PrototypeRegistry)
    (ctx : String := "evolution-certificate") : Except String LineageCertificate :=
  match g.findNode? g.rootId with
  | none =>
      .error s!"{ctx}: root node '{g.rootId}' not found in EvolutionGraph"
  | some root =>
      if !g.allEdgesCertified then
        .error s!"{ctx}: EvolutionGraph contains uncertified lineage edges"
      else if !g.nodes.all (fun n => n.kernelDigest == root.kernelDigest) then
        .error s!"{ctx}: kernelDigest drift detected across EvolutionGraph nodes"
      else
        .ok
          { rootId := g.rootId
            kernelDigest := root.kernelDigest
            nodeCount := g.nodes.length
            edgeCount := g.edges.length
            allEdgesCertified := true
            paretoFrontierIds := g.certifiedParetoFrontier.map LineageNode.nodeId
            registrySummary := registrySummaryJson reg }

/-- **Uncertified Graph Rejection**: `extractLineageCertificateE` unconditionally
rejects any graph whose edges are not all kernel-certified. -/
theorem extractLineageCertificateE_rejects_uncertified
    (g : EvolutionGraph) (reg : PrototypeRegistry) (ctx : String)
    (hUncert : g.allEdgesCertified = false) :
    (extractLineageCertificateE g reg ctx).isOk = false := by
  unfold extractLineageCertificateE
  cases hR : g.findNode? g.rootId with
  | none => rfl
  | some _ => simp [hUncert, Except.isOk, Except.toBool]

/-- **Kernel Drift Rejection**: `extractLineageCertificateE` unconditionally
rejects any graph where any node's `kernelDigest` diverges from `root.kernelDigest`. -/
theorem extractLineageCertificateE_rejects_kernel_drift
    (g : EvolutionGraph) (reg : PrototypeRegistry) (root : LineageNode) (ctx : String)
    (hRoot : g.findNode? g.rootId = some root)
    (hDrift : g.nodes.all (fun n => n.kernelDigest == root.kernelDigest) = false) :
    (extractLineageCertificateE g reg ctx).isOk = false := by
  unfold extractLineageCertificateE
  rw [hRoot]
  cases hCert : g.allEdgesCertified with
  | false => simp [Except.isOk, Except.toBool]
  | true => simp [hDrift, Except.isOk, Except.toBool]

/-- **Certificate Soundness Theorem**: whenever `extractLineageCertificateE`
succeeds, the graph is fully edge-certified and every vertex in `g.nodes` has
`kernelDigest` equal to `cert.kernelDigest`. -/
theorem extractLineageCertificateE_sound
    (g : EvolutionGraph) (reg : PrototypeRegistry) (ctx : String)
    (cert : LineageCertificate)
    (hOk : extractLineageCertificateE g reg ctx = .ok cert) :
    cert.allEdgesCertified = true ∧
    cert.rootId = g.rootId ∧
    g.allEdgesCertified = true ∧
    ∀ n, n ∈ g.nodes → n.kernelDigest = cert.kernelDigest := by
  unfold extractLineageCertificateE at hOk
  cases hR : g.findNode? g.rootId with
  | none => rw [hR] at hOk; cases hOk
  | some root =>
      rw [hR] at hOk
      dsimp only at hOk
      cases hCert : g.allEdgesCertified with
      | false =>
          simp only [hCert, Bool.not_false, ↓reduceIte] at hOk
          cases hOk
      | true =>
          simp only [hCert, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hAll : g.nodes.all (fun n => n.kernelDigest == root.kernelDigest) with
          | false =>
              simp only [hAll, Bool.not_false, ↓reduceIte] at hOk
              cases hOk
          | true =>
              simp only [hAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hOk
              refine ⟨rfl, rfl, rfl, ?_⟩
              intro n hMem
              have hEq := List.all_eq_true.mp hAll n hMem
              exact eq_of_beq hEq

/-! ## 4. Structured Reasoning-Evolution Context Interface for LLM Runtimes -/

/-- Structured JSON projection of a frontier `LineageNode` for external LLM
reasoning engines (exposing the node's `reasoningTraceId`, active C4
`GenerationFloor`, and certified defect archive count without raw prose drift). -/
def frontierNodeContextJson (n : LineageNode) : Json :=
  Json.mkObj
    [ ("nodeId", .str n.nodeId),
      ("generation", Lean.toJson n.generation),
      ("reasoningTraceId", .str n.reasoningTraceId),
      ("kernelDigest", .str n.kernelDigest),
      ("floor", n.floor.toJson),
      ("archiveCount", Lean.toJson n.archive.length),
      ("certifiedEliminatedCount",
        Lean.toJson (n.archive.filter fun r => r.kernelCertified && r.eliminatedAfter).length) ]

/-- Pure declarative Reasoning-Evolution context snapshot combining the
immutable kernel anchor, certified Pareto frontier nodes, and exact sealed vs.
mutable `PrototypeRegistry` surface so an external LLM reasoning engine can
propose lawful C3/C4 prototype extensions, `$variants` sweeps, and dual-parent
crossovers without hardcoding domain logic. -/
def reasoningEvolutionContextE (g : EvolutionGraph) (reg : PrototypeRegistry)
    (ctx : String := "evolution-reasoning-context") : Except String Json := do
  let cert ← extractLineageCertificateE g reg ctx
  let frontier := g.certifiedParetoFrontier.map frontierNodeContextJson
  pure <| Json.mkObj
    [ ("schema", .str "leanpoo.reasoning-evolution-context.v1"),
      ("rootId", .str cert.rootId),
      ("kernelDigest", .str cert.kernelDigest),
      ("allEdgesCertified", .bool cert.allEdgesCertified),
      ("nodeCount", Lean.toJson cert.nodeCount),
      ("edgeCount", Lean.toJson cert.edgeCount),
      ("paretoFrontier", .arr frontier.toArray),
      ("registrySummary", cert.registrySummary) ]

/-- **Fail-Closed Reasoning Context Theorem**: an uncertified `EvolutionGraph`
can never emit a reasoning-evolution context snapshot. -/
theorem reasoningEvolutionContextE_rejects_uncertified
    (g : EvolutionGraph) (reg : PrototypeRegistry) (ctx : String)
    (hUncert : g.allEdgesCertified = false) :
    (reasoningEvolutionContextE g reg ctx).isOk = false := by
  unfold reasoningEvolutionContextE
  have hFail := extractLineageCertificateE_rejects_uncertified g reg ctx hUncert
  cases hExt : extractLineageCertificateE g reg ctx with
  | error _ => rfl
  | ok _ => rw [hExt] at hFail; cases hFail

end LeanPoo.Evolution
