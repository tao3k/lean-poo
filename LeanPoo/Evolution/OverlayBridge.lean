/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  C4 JSON-POO Overlay Bridge (`LeanPoo.Evolution.OverlayBridge`).

  Connects the declarative C4 JSON-POO prototype algebra
  (`LeanPoo.Verification.jsonCheckedMergeE`) directly to the kernel-guarded
  evolution ratchet (`LeanPoo.Evolution.Ratchet`) and lineage graph
  (`LeanPoo.Evolution.Graph`), closing the control-plane verification gap:

  1. `extractGenerationFloorE`: extracts `GenerationFloor` (`minDepth`,
     `minExpanded`, `minHeldOut`, `requiredPrototypes`) from any resolved
     JSON-POO prototype configuration.
  2. `evaluateOverlayTransition`: merges `(baseCfg, patchOverlay)` through C4
     `jsonCheckedMergeE` + `${self.*}` late-binding interpolation and constructs
     the adjudicated `EvolutionStep`. Any C4 contract violation (`$sealed`,
     `$appendOnly`, `$min`, `$max`) fails closed with
     `sealedConstraintsPreserved := false`, forcing `EvolutionVerdict.kernelTampered`.
  3. `admitOverlayEdge`: projects a C4-bridged overlay transition directly into
     `EvolutionGraph.admitEdge` for external reasoning engines.
  4. Constructive kernel soundness theorems (`0 sorryAx`, `0 native_decide`,
     `0 Lean.ofReduceBool`):
     - `evaluateOverlayTransition_rejects_c4_violation`
     - `evaluateOverlayTransition_rejects_sealed_override`
     - `evaluateOverlayTransition_rejects_below_min`
     - `evaluateOverlayTransition_improved_sound`
     - `admitOverlayEdge_rejects_c4_violation`
-/

import LeanPoo.Evolution.Graph
import LeanPoo.Verification.JsonProto

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. JSON-POO Generation Floor Extraction -/

private def extractFloorNatE (cfg : Json) (primary fallback : String)
    (defaultVal : Nat) (ctx : String) : Except String Nat :=
  match cfg.getObjVal? primary with
  | .ok v =>
      match jNatOfJson? v with
      | some n => .ok n
      | none => .error s!"{ctx}: '{primary}' must be a non-negative integer"
  | .error _ =>
      match cfg.getObjVal? fallback with
      | .ok v =>
          match jNatOfJson? v with
          | some n => .ok n
          | none => .error s!"{ctx}: '{fallback}' must be a non-negative integer"
      | .error _ => .ok defaultVal

private def extractHeldOutFloorE (cfg : Json) (ctx : String) : Except String Nat :=
  match cfg.getObjVal? "minHeldOut" with
  | .ok v =>
      match jNatOfJson? v with
      | some n => .ok n
      | none => .error s!"{ctx}: 'minHeldOut' must be a non-negative integer"
  | .error _ =>
      match cfg.getObjVal? "params" with
      | .ok paramsObj =>
          match paramsObj.getObjVal? "minHeldOut" with
          | .ok v =>
              match jNatOfJson? v with
              | some n => .ok n
              | none => .error s!"{ctx}: 'params.minHeldOut' must be a non-negative integer"
          | .error _ => .ok 0
      | .error _ => .ok 0

private def extractRequiredPrototypesE (cfg : Json) (ctx : String) :
    Except String (List String) :=
  match cfg.getObjVal? "prototypes" with
  | .error _ => .ok []
  | .ok (.arr xs) =>
      xs.toList.mapM fun
        | .str s =>
            if s.isEmpty then .error s!"{ctx}: 'prototypes' entries must be non-empty"
            else .ok s
        | _ => .error s!"{ctx}: 'prototypes' elements must be strings"
  | .ok _ => .error s!"{ctx}: 'prototypes' must be a string array"

/-- Extract a `GenerationFloor` directly from a resolved JSON-POO prototype
configuration (`maxDepth`/`minDepth`, `maxExpanded`/`minExpanded`,
`minHeldOut`/`params.minHeldOut`, and `prototypes`). -/
def extractGenerationFloorE (cfg : Json) (ctx : String := "evolution-overlay") :
    Except String GenerationFloor := do
  let minDepth ← extractFloorNatE cfg "maxDepth" "minDepth" 0 ctx
  let minExpanded ← extractFloorNatE cfg "maxExpanded" "minExpanded" 0 ctx
  let minHeldOut ← extractHeldOutFloorE cfg ctx
  let requiredPrototypes ← extractRequiredPrototypesE cfg ctx
  .ok { minDepth, minExpanded, minHeldOut, requiredPrototypes }

/-! ## 2. C4 Checked-Merge to EvolutionStep Bridge -/

/-- Outcome of evaluating a declarative JSON-POO overlay patch against a base
configuration through the C4 checked-merge and evolution ratchet kernel. -/
structure OverlayTransitionResult where
  mergedConfig? : Option Json
  step : EvolutionStep
  verdict : EvolutionVerdict
  errorDetail? : Option String := none

private def emptyFloor : GenerationFloor :=
  { minDepth := 0, minExpanded := 0, minHeldOut := 0, requiredPrototypes := [] }

private def mkTamperedResult (kernelDigest : String) (generation : Nat)
    (baseFloor : GenerationFloor) (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (err : String) : OverlayTransitionResult :=
  let step : EvolutionStep :=
    { generation := generation
      boundary :=
        { kernelDigestBefore := kernelDigest
          kernelDigestAfter := kernelDigest
          sealedConstraintsPreserved := false }
      floorBefore := baseFloor
      floorAfter := baseFloor
      priorArchive := priorArchive
      newlyDiscovered := newlyDiscovered
      newlyRepairedCount := newlyRepairedCount }
  { mergedConfig? := none
    step := step
    verdict := adjudicateEvolution step
    errorDetail? := some err }

/-- Evaluate a candidate adaptive JSON-POO overlay patch `patchOverlay` on top
of `baseCfg` under C4 checked-merge enforcement (`jsonCheckedMergeE`) and
late-binding `${self.*}` resolution, producing a kernel-adjudicated
`EvolutionStep` and `EvolutionVerdict`. -/
def evaluateOverlayTransition
    (baseCfg patchOverlay : Json)
    (kernelDigest : String)
    (generation : Nat)
    (priorArchive : List ArchiveRecord)
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0)
    (ctx : String := "evolution-overlay") : OverlayTransitionResult :=
  match extractGenerationFloorE baseCfg s!"{ctx}.base" with
  | .error err =>
      mkTamperedResult kernelDigest generation emptyFloor priorArchive
        newlyDiscovered newlyRepairedCount err
  | .ok baseFloor =>
      match jsonCheckedMergeE baseCfg patchOverlay ctx with
      | .error err =>
          mkTamperedResult kernelDigest generation baseFloor priorArchive
            newlyDiscovered newlyRepairedCount err
      | .ok rawMerged =>
          match extractGenerationFloorE
              (interpolateProtoPaths "self" rawMerged rawMerged) s!"{ctx}.merged" with
          | .error err =>
              mkTamperedResult kernelDigest generation baseFloor priorArchive
                newlyDiscovered newlyRepairedCount err
          | .ok afterFloor =>
              let merged := interpolateProtoPaths "self" rawMerged rawMerged
              let step : EvolutionStep :=
                { generation := generation
                  boundary :=
                    { kernelDigestBefore := kernelDigest
                      kernelDigestAfter := kernelDigest
                      sealedConstraintsPreserved := true }
                  floorBefore := baseFloor
                  floorAfter := afterFloor
                  priorArchive := priorArchive
                  newlyDiscovered := newlyDiscovered
                  newlyRepairedCount := newlyRepairedCount }
              { mergedConfig? := some merged
                step := step
                verdict := adjudicateEvolution step
                errorDetail? := none }

/-! ## 3. Constructive C4-to-Ratchet Soundness Theorems -/

private theorem mkTamperedResult_verdict (kernelDigest : String) (generation : Nat)
    (baseFloor : GenerationFloor) (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (err : String) :
    (mkTamperedResult kernelDigest generation baseFloor priorArchive
      newlyDiscovered newlyRepairedCount err).verdict = .kernelTampered ∧
    (mkTamperedResult kernelDigest generation baseFloor priorArchive
      newlyDiscovered newlyRepairedCount err).mergedConfig? = none := by
  unfold mkTamperedResult
  refine ⟨?_, rfl⟩
  apply adjudicateEvolution_rejects_kernel_tampering
  simp [KernelBoundary.isIntact]

/-- **C4 Violation Rejection Theorem**: whenever C4 `jsonCheckedMergeE` rejects
`patchOverlay` against `baseCfg`, `evaluateOverlayTransition` unconditionally
produces `verdict = .kernelTampered` and `mergedConfig? = none`. -/
theorem evaluateOverlayTransition_rejects_c4_violation
    (baseCfg patchOverlay : Json)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hC4Fail : (jsonCheckedMergeE baseCfg patchOverlay ctx).isOk = false) :
    let res := evaluateOverlayTransition baseCfg patchOverlay kernelDigest
      generation priorArchive newlyDiscovered newlyRepairedCount ctx
    res.verdict = .kernelTampered ∧ res.mergedConfig? = none := by
  unfold evaluateOverlayTransition
  cases hBase : extractGenerationFloorE baseCfg s!"{ctx}.base" with
  | error err =>
      exact mkTamperedResult_verdict _ _ _ _ _ _ _
  | ok baseFloor =>
      cases hMerge : jsonCheckedMergeE baseCfg patchOverlay ctx with
      | ok _ =>
          rw [hMerge] at hC4Fail
          cases hC4Fail
      | error err =>
          exact mkTamperedResult_verdict _ _ _ _ _ _ _

/-- **C4 Sealed-Override Bridge Theorem**: any adaptive overlay attempting to
overwrite a `$sealed` key in `baseCfg` is rejected as `.kernelTampered` by
`evaluateOverlayTransition`. -/
theorem evaluateOverlayTransition_rejects_sealed_override
    (b o : Std.TreeMap.Raw String Json compare)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx k : String) (v : Json)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hSealed : (jMetaStringList (.obj b) "$sealed").contains k = true) :
    (evaluateOverlayTransition (.obj b) (.obj o) kernelDigest generation
      priorArchive newlyDiscovered newlyRepairedCount ctx).verdict = .kernelTampered :=
  (evaluateOverlayTransition_rejects_c4_violation (.obj b) (.obj o) kernelDigest
    generation priorArchive newlyDiscovered newlyRepairedCount ctx
    (jsonCheckedMergeE_rejects_sealed_override b o ctx k v hMem hNotMeta hNoPlus hSealed)).1

/-- **C4 Numeric-Floor Bridge Theorem**: any adaptive overlay attempting to
lower a `$min` floor in `baseCfg` is rejected as `.kernelTampered` by
`evaluateOverlayTransition`. -/
theorem evaluateOverlayTransition_rejects_below_min
    (b o : Std.TreeMap.Raw String Json compare)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx k : String) (v : Json) (floor n : Nat)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hFloor : lookupMin? (jMetaMinMap (.obj b)) k = some floor)
    (hVal : jNatOfJson? v = some n)
    (hLt : n < floor) :
    (evaluateOverlayTransition (.obj b) (.obj o) kernelDigest generation
      priorArchive newlyDiscovered newlyRepairedCount ctx).verdict = .kernelTampered :=
  (evaluateOverlayTransition_rejects_c4_violation (.obj b) (.obj o) kernelDigest
    generation priorArchive newlyDiscovered newlyRepairedCount ctx
    (jsonCheckedMergeE_rejects_below_min b o ctx k v floor n hMem hNotMeta hNoPlus hFloor hVal hLt)).1

/-- **Bridge Soundness Theorem**: whenever `evaluateOverlayTransition` accepts
an overlay as `.improved`, C4 `jsonCheckedMergeE` succeeded, both floors
extracted cleanly, and `baseFloor.monotoneLe afterFloor = true`. -/
theorem evaluateOverlayTransition_improved_sound
    (baseCfg patchOverlay : Json)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hImp : (evaluateOverlayTransition baseCfg patchOverlay kernelDigest
      generation priorArchive newlyDiscovered newlyRepairedCount ctx).verdict = .improved) :
    ∃ rawMerged baseFloor afterFloor,
      jsonCheckedMergeE baseCfg patchOverlay ctx = .ok rawMerged ∧
      extractGenerationFloorE baseCfg s!"{ctx}.base" = .ok baseFloor ∧
      extractGenerationFloorE (interpolateProtoPaths "self" rawMerged rawMerged)
        s!"{ctx}.merged" = .ok afterFloor ∧
      baseFloor.monotoneLe afterFloor = true := by
  unfold evaluateOverlayTransition at hImp
  cases hBase : extractGenerationFloorE baseCfg s!"{ctx}.base" with
  | error err =>
      rw [hBase] at hImp
      have hT := (mkTamperedResult_verdict kernelDigest generation emptyFloor
        priorArchive newlyDiscovered newlyRepairedCount err).1
      rw [hT] at hImp; cases hImp
  | ok baseFloor =>
      rw [hBase] at hImp
      cases hMerge : jsonCheckedMergeE baseCfg patchOverlay ctx with
      | error err =>
          rw [hMerge] at hImp
          have hT := (mkTamperedResult_verdict kernelDigest generation baseFloor
            priorArchive newlyDiscovered newlyRepairedCount err).1
          rw [hT] at hImp; cases hImp
      | ok rawMerged =>
          rw [hMerge] at hImp
          dsimp only at hImp
          cases hAfter : extractGenerationFloorE
              (interpolateProtoPaths "self" rawMerged rawMerged) s!"{ctx}.merged" with
          | error err =>
              rw [hAfter] at hImp
              have hT := (mkTamperedResult_verdict kernelDigest generation baseFloor
                priorArchive newlyDiscovered newlyRepairedCount err).1
              rw [hT] at hImp; cases hImp
          | ok afterFloor =>
              rw [hAfter] at hImp
              dsimp only at hImp
              have ⟨_, hMono, _, _, _⟩ := adjudicateEvolution_improved_guarantees _ hImp
              exact ⟨rawMerged, baseFloor, afterFloor, rfl, rfl, hAfter, hMono⟩

/-! ## 4. Direct Overlay-to-Graph Admission -/

/-- Admit a C4-evaluated JSON-POO overlay transition directly into an
`EvolutionGraph` as a child of `parentId`. -/
def EvolutionGraph.admitOverlayEdge
    (g : EvolutionGraph)
    (parentId childId reasoningTraceId rationale : String)
    (baseCfg patchOverlay : Json)
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0)
    (ctx : String := "evolution-overlay") : AdmissionResult :=
  match g.findNode? parentId with
  | none => .rejected .regressed s!"missing parent lineage node '{parentId}'"
  | some parent =>
      let res := evaluateOverlayTransition baseCfg patchOverlay parent.kernelDigest
        (parent.generation + 1) parent.archive newlyDiscovered newlyRepairedCount ctx
      let child : LineageNode :=
        { nodeId := childId
          parentId? := some parent.nodeId
          generation := parent.generation + 1
          reasoningTraceId := reasoningTraceId
          kernelDigest := parent.kernelDigest
          floor := res.step.floorAfter
          overlayPatch := patchOverlay
          archive := parent.archive ++ newlyDiscovered }
      let edge : LineageEdge :=
        { fromId := parent.nodeId
          toId := childId
          rationale := rationale
          step := res.step }
      g.admitEdge child edge

/-- `evaluateOverlayTransition` always sets `verdict = adjudicateEvolution step`. -/
theorem evaluateOverlayTransition_verdict_eq
    (baseCfg patchOverlay : Json)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String) :
    let res := evaluateOverlayTransition baseCfg patchOverlay kernelDigest
      generation priorArchive newlyDiscovered newlyRepairedCount ctx
    res.verdict = adjudicateEvolution res.step := by
  unfold evaluateOverlayTransition
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- **Overlay-Graph Admission Guard Theorem**: whenever C4 `jsonCheckedMergeE`
rejects `patchOverlay` against `baseCfg`, `admitOverlayEdge` NEVER admits a
new vertex or edge into the `EvolutionGraph`. -/
theorem admitOverlayEdge_rejects_c4_violation
    (g : EvolutionGraph)
    (parentId childId reasoningTraceId rationale : String)
    (baseCfg patchOverlay : Json)
    (newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hC4Fail : (jsonCheckedMergeE baseCfg patchOverlay ctx).isOk = false) :
    ∀ g', g.admitOverlayEdge parentId childId reasoningTraceId rationale
      baseCfg patchOverlay newlyDiscovered newlyRepairedCount ctx ≠ .admitted g' := by
  intro g' hAdm
  unfold EvolutionGraph.admitOverlayEdge at hAdm
  cases hPar : g.findNode? parentId with
  | none => rw [hPar] at hAdm; cases hAdm
  | some parent =>
      rw [hPar] at hAdm
      dsimp only at hAdm
      have hVer := (evaluateOverlayTransition_rejects_c4_violation baseCfg patchOverlay
        parent.kernelDigest (parent.generation + 1) parent.archive newlyDiscovered
        newlyRepairedCount ctx hC4Fail).1
      have hStepEq := evaluateOverlayTransition_verdict_eq baseCfg patchOverlay
        parent.kernelDigest (parent.generation + 1) parent.archive newlyDiscovered
        newlyRepairedCount ctx
      have hStepNotImp : adjudicateEvolution
          (evaluateOverlayTransition baseCfg patchOverlay parent.kernelDigest
            (parent.generation + 1) parent.archive newlyDiscovered
            newlyRepairedCount ctx).step ≠ .improved := by
        rw [← hStepEq, hVer]
        intro hC; cases hC
      exact admitEdge_rejects_non_improved g _ _ hStepNotImp g' hAdm

end LeanPoo.Evolution
