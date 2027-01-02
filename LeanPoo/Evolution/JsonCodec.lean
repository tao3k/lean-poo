/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open JSON Codec for `LeanPoo.Evolution` (`LeanPoo.Evolution.JsonCodec`).

  Pure, host-agnostic JSON decoders enabling external graph-loop reasoning
  engines, Quint schedulers, and FFI callers to submit `EvolutionStep`s,
  C4 overlay transitions, `EvolutionProbe`s, and complete `EvolutionGraph`s
  purely via portable JSON-POO prototypes without writing Lean code:

  - `decodeKernelBoundaryE`
  - `decodeGenerationFloorE`
  - `decodeArchiveRecordE`
  - `decodeEvolutionStepE`
  - `decodeEvolutionProbeE` (accepts either a direct `step` payload or a
    live C4 `baseConfig` + `overlayPatch` bridge request via
    `evaluateOverlayTransition`)
  - `decodeLineageNodeE`, `decodeLineageEdgeE`, `decodeEvolutionGraphE`
  - `decodeEvolutionProbesFieldE` (used by `LeanPoo.Challenge.JsonSchedule`
    to hydrate `"evolutionProbes"` additively without hardcoding domains)

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Evolution.OverlayBridge

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Primitive JSON Field Decoders -/

private def reqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then .error s!"{ctx}: '{k}' must be non-empty" else .ok s
  | _ => .error s!"{ctx}: missing or non-string '{k}'"

private def optStrE (j : Json) (k ctx : String) (d : String) : Except String String :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: '{k}' must be a string"

private def optStrOptionE (j : Json) (k ctx : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) => if s.isEmpty then .ok none else .ok (some s)
  | .ok _ => .error s!"{ctx}: '{k}' must be a string or null"

private def optBoolE (j : Json) (k ctx : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"{ctx}: '{k}' must be a boolean"

private def optNatE (j : Json) (k ctx : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok v =>
      match jNatOfJson? v with
      | some n => .ok n
      | none => .error s!"{ctx}: '{k}' must be a non-negative integer"

private def strListE (j : Json) (k ctx : String) : Except String (List String) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr xs) =>
      xs.toList.mapM fun
        | .str s => .ok s
        | _ => .error s!"{ctx}: '{k}' elements must be strings"
  | .ok _ => .error s!"{ctx}: '{k}' must be a string array"

/-! ## 2. Ratchet & Archive JSON Decoders -/

/-- Decode a `KernelBoundary` from JSON (`kernelDigestBefore`,
`kernelDigestAfter`, optional `sealedConstraintsPreserved`). -/
def decodeKernelBoundaryE (j : Json) (ctx : String := "evolution.boundary") :
    Except String KernelBoundary := do
  let before ← reqStrE j "kernelDigestBefore" ctx
  let after ← reqStrE j "kernelDigestAfter" ctx
  let sealed ← optBoolE j "sealedConstraintsPreserved" ctx true
  .ok { kernelDigestBefore := before
        kernelDigestAfter := after
        sealedConstraintsPreserved := sealed }

/-- Decode a `GenerationFloor` from JSON (`minDepth`, `minExpanded`,
`minHeldOut`, `requiredPrototypes`). -/
def decodeGenerationFloorE (j : Json) (ctx : String := "evolution.floor") :
    Except String GenerationFloor := do
  let minDepth ← optNatE j "minDepth" ctx 0
  let minExpanded ← optNatE j "minExpanded" ctx 0
  let minHeldOut ← optNatE j "minHeldOut" ctx 0
  let requiredPrototypes ← strListE j "requiredPrototypes" ctx
  .ok { minDepth, minExpanded, minHeldOut, requiredPrototypes }

/-- Decode one `ArchiveRecord` from JSON (`defectId`, optional
`kernelCertified`, `eliminatedAfter`). -/
def decodeArchiveRecordE (j : Json) (ctx : String := "evolution.archive") :
    Except String ArchiveRecord := do
  let defectId ← reqStrE j "defectId" ctx
  let kernelCertified ← optBoolE j "kernelCertified" ctx true
  let eliminatedAfter ← optBoolE j "eliminatedAfter" ctx true
  .ok { defectId, kernelCertified, eliminatedAfter }

private def decodeArchiveListE (j : Json) (k ctx : String) :
    Except String (List ArchiveRecord) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr xs) => xs.toList.mapM fun x => decodeArchiveRecordE x s!"{ctx}.{k}"
  | .ok _ => .error s!"{ctx}: '{k}' must be an array"

/-- Decode an `EvolutionStep` from JSON. -/
def decodeEvolutionStepE (j : Json) (ctx : String := "evolution.step") :
    Except String EvolutionStep := do
  let generation ← optNatE j "generation" ctx 0
  let boundaryJson ← match j.getObjVal? "boundary" with
    | .ok v => .ok v
    | .error _ => .error s!"{ctx}: missing 'boundary'"
  let boundary ← decodeKernelBoundaryE boundaryJson s!"{ctx}.boundary"
  let floorBeforeJson ← match j.getObjVal? "floorBefore" with
    | .ok v => .ok v
    | .error _ => .error s!"{ctx}: missing 'floorBefore'"
  let floorBefore ← decodeGenerationFloorE floorBeforeJson s!"{ctx}.floorBefore"
  let floorAfterJson ← match j.getObjVal? "floorAfter" with
    | .ok v => .ok v
    | .error _ => .error s!"{ctx}: missing 'floorAfter'"
  let floorAfter ← decodeGenerationFloorE floorAfterJson s!"{ctx}.floorAfter"
  let priorArchive ← decodeArchiveListE j "priorArchive" ctx
  let newlyDiscovered ← decodeArchiveListE j "newlyDiscovered" ctx
  let newlyRepairedCount ← optNatE j "newlyRepairedCount" ctx 0
  .ok { generation, boundary, floorBefore, floorAfter,
        priorArchive, newlyDiscovered, newlyRepairedCount }

/-! ## 3. Open EvolutionProbe Decoder (Direct Step OR Live C4 Overlay Bridge) -/

/-- Decode one `EvolutionProbe` from a JSON prototype element.
Supports two portable schemas:
1. **Live C4 Overlay Bridge**: supplies `"baseConfig"`, `"overlayPatch"`, and
   `"kernelDigest"`, adjudicated through `evaluateOverlayTransition`.
2. **Direct Step**: supplies `"step"` decoded via `decodeEvolutionStepE`. -/
def decodeEvolutionProbeE (j : Json) (ctx : String := "evolutionProbes") :
    Except String EvolutionProbe := do
  let label ← reqStrE j "label" ctx
  match j.getObjVal? "overlayPatch" with
  | .ok patchOverlay =>
      let baseCfg ← match j.getObjVal? "baseConfig" with
        | .ok b => .ok b
        | .error _ => .error s!"{ctx}: overlay probe '{label}' missing 'baseConfig'"
      let kernelDigest ← reqStrE j "kernelDigest" ctx
      let generation ← optNatE j "generation" ctx 1
      let priorArchive ← decodeArchiveListE j "priorArchive" ctx
      let newlyDiscovered ← decodeArchiveListE j "newlyDiscovered" ctx
      let newlyRepairedCount ← optNatE j "newlyRepairedCount" ctx 0
      let res := evaluateOverlayTransition baseCfg patchOverlay kernelDigest
        generation priorArchive newlyDiscovered newlyRepairedCount s!"{ctx}.{label}"
      .ok (EvolutionProbe.ofStep label res.step)
  | .error _ =>
      let stepJson ← match j.getObjVal? "step" with
        | .ok s => .ok s
        | .error _ => .error s!"{ctx}: probe '{label}' requires either 'step' or 'overlayPatch'"
      let step ← decodeEvolutionStepE stepJson s!"{ctx}.{label}"
      .ok (EvolutionProbe.ofStep label step)

/-- Decode a JSON array of `EvolutionProbe` entries for `Target` hydration. -/
def decodeEvolutionProbesFieldE (v : Json) (ctx : String := "evolutionProbes") :
    Except String (List EvolutionProbe) :=
  match v with
  | .arr xs => xs.toList.mapM fun x => decodeEvolutionProbeE x ctx
  | _ => .error s!"hydrator '{ctx}' expects a JSON array"

/-! ## 4. Full EvolutionGraph JSON Decoder -/

/-- Decode a `LineageNode` from JSON. -/
def decodeLineageNodeE (j : Json) (ctx : String := "evolution.node") :
    Except String LineageNode := do
  let nodeId ← reqStrE j "nodeId" ctx
  let parentId? ← optStrOptionE j "parentId" ctx
  let secondaryParentId? ← optStrOptionE j "secondaryParentId" ctx
  let generation ← optNatE j "generation" ctx 0
  let reasoningTraceId ← optStrE j "reasoningTraceId" ctx ""
  let kernelDigest ← reqStrE j "kernelDigest" ctx
  let floorJson ← match j.getObjVal? "floor" with
    | .ok f => .ok f
    | .error _ => .error s!"{ctx}: node '{nodeId}' missing 'floor'"
  let floor ← decodeGenerationFloorE floorJson s!"{ctx}.{nodeId}.floor"
  let overlayPatch := match j.getObjVal? "overlayPatch" with
    | .ok p => p
    | .error _ => Json.mkObj []
  let archive ← decodeArchiveListE j "archive" ctx
  .ok { nodeId, parentId?, secondaryParentId?, generation, reasoningTraceId,
        kernelDigest, floor, overlayPatch, archive }

/-- Decode a `LineageEdge` from JSON. -/
def decodeLineageEdgeE (j : Json) (ctx : String := "evolution.edge") :
    Except String LineageEdge := do
  let fromId ← reqStrE j "fromId" ctx
  let toId ← reqStrE j "toId" ctx
  let rationale ← optStrE j "rationale" ctx ""
  let stepJson ← match j.getObjVal? "step" with
    | .ok s => .ok s
    | .error _ => .error s!"{ctx}: edge '{fromId}->{toId}' missing 'step'"
  let step ← decodeEvolutionStepE stepJson s!"{ctx}.step"
  .ok { fromId, toId, rationale, step }

/-- Decode a complete `EvolutionGraph` from JSON so external reasoning engines
can submit full lineage DAGs for Lean 4 kernel certification. -/
def decodeEvolutionGraphE (j : Json) (ctx : String := "evolutionGraph") :
    Except String EvolutionGraph := do
  let rootId ← reqStrE j "rootId" ctx
  let nodes ← match j.getObjVal? "nodes" with
    | .ok (.arr xs) => xs.toList.mapM fun x => decodeLineageNodeE x s!"{ctx}.nodes"
    | _ => .error s!"{ctx}: missing or non-array 'nodes'"
  let edges ← match j.getObjVal? "edges" with
    | .ok (.arr xs) => xs.toList.mapM fun x => decodeLineageEdgeE x s!"{ctx}.edges"
    | _ => .error s!"{ctx}: missing or non-array 'edges'"
  .ok { rootId, nodes, edges }

/-! ## 5. Constructive Codec Soundness Theorem -/

/-- **Codec-to-Kernel Soundness**: any C4 overlay probe decoded by
`decodeEvolutionProbeE` whose `jsonCheckedMergeE` fails ALWAYS yields
`probe.verdict = .kernelTampered`. -/
theorem decodeEvolutionProbeE_c4_violation_tampered
    (j baseCfg patchOverlay : Json) (ctx label kernelDigest : String)
    (probe : EvolutionProbe)
    (hLabel : j.getObjVal? "label" = .ok (.str label))
    (hLabelNe : label.isEmpty = false)
    (hPatch : j.getObjVal? "overlayPatch" = .ok patchOverlay)
    (hBase : j.getObjVal? "baseConfig" = .ok baseCfg)
    (hDig : j.getObjVal? "kernelDigest" = .ok (.str kernelDigest))
    (hDigNe : kernelDigest.isEmpty = false)
    (hC4Fail : (jsonCheckedMergeE baseCfg patchOverlay s!"{ctx}.{label}").isOk = false)
    (hOk : decodeEvolutionProbeE j ctx = .ok probe) :
    probe.verdict = .kernelTampered := by
  have hReqLabel : reqStrE j "label" ctx = .ok label := by
    unfold reqStrE; rw [hLabel]; simp [hLabelNe]
  have hReqDig : reqStrE j "kernelDigest" ctx = .ok kernelDigest := by
    unfold reqStrE; rw [hDig]; simp [hDigNe]
  unfold decodeEvolutionProbeE at hOk
  rw [hReqLabel] at hOk
  dsimp only [bind, Except.bind] at hOk
  rw [hPatch, hBase, hReqDig] at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hGen : optNatE j "generation" ctx 1 with
  | error _ => rw [hGen] at hOk; cases hOk
  | ok gen =>
      rw [hGen] at hOk; dsimp only [bind, Except.bind] at hOk
      cases hPrior : decodeArchiveListE j "priorArchive" ctx with
      | error _ => rw [hPrior] at hOk; cases hOk
      | ok prior =>
          rw [hPrior] at hOk; dsimp only [bind, Except.bind] at hOk
          cases hNew : decodeArchiveListE j "newlyDiscovered" ctx with
          | error _ => rw [hNew] at hOk; cases hOk
          | ok newly =>
              rw [hNew] at hOk; dsimp only [bind, Except.bind] at hOk
              cases hRep : optNatE j "newlyRepairedCount" ctx 0 with
              | error _ => rw [hRep] at hOk; cases hOk
              | ok rep =>
                  rw [hRep] at hOk; dsimp only [bind, Except.bind] at hOk
                  injection hOk with hEq; subst hEq
                  dsimp only [EvolutionProbe.ofStep]
                  have hVer := (evaluateOverlayTransition_rejects_c4_violation
                    baseCfg patchOverlay kernelDigest gen prior newly rep
                    s!"{ctx}.{label}" hC4Fail).1
                  have hStepEq := evaluateOverlayTransition_verdict_eq
                    baseCfg patchOverlay kernelDigest gen prior newly rep
                    s!"{ctx}.{label}"
                  rw [← hStepEq, hVer]

end LeanPoo.Evolution
