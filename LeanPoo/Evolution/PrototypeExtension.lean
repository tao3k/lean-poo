/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Compositional JSON-POO Prototype Extension & Dual-Parent C4 Overlay Crossover
  (`LeanPoo.Evolution.PrototypeExtension`).

  Closes two multi-generation adaptive verification gaps exposed by late-2026
  self-modifying harness and open-ended co-evolution research (UCoE, VERSE,
  Habitats, MeMoDecode):

  1. **Homomorphic Multi-Delta C4 Overlay Chains (`composeOverlayChainE`)**:
     Applies an arbitrary sequence of LLM-proposed JSON-POO prototype deltas
     `baseCfg ▷ δ₁ ▷ δ₂ ▷ ... ▷ δ_k` under C4 `jsonCheckedMergeE`, with
     inductive Lean 4 kernel theorems (`composeOverlayChainE_append`,
     `composeOverlayChainE_cons_rejects_head_c4`,
     `composeOverlayChainE_rejects_prefix_failure`) guaranteeing that no
     subsequent delta can undo or bypass an earlier C4 contract violation.
  2. **Chain-to-Ratchet Adjudication (`evaluateOverlayChainTransition`)**:
     Projects a full multi-delta chain + `${self.*}` late-binding materialization
     directly into `EvolutionStep` and `adjudicateEvolution`
     (`evaluateOverlayChainTransition_rejects_chain_c4_violation`,
     `evaluateOverlayChainTransition_improved_sound`).
  3. **Concrete Dual-Parent C4 Overlay Crossover (`evaluateOverlayCrossover` &
     `EvolutionGraph.admitOverlayCrossoverEdge`)**:
     Validates a recombined `crossoverPatch` against BOTH parents' JSON-POO C4
     configurations `(cfgA, cfgB)` AND enforces `GenerationFloor.join` plus
     shadow-free `archiveUnion`. Violating EITHER parent's `$sealed`,
     `$appendOnly`, `$min`, or `$max` contracts unconditionally returns
     `EvolutionVerdict.kernelTampered` and blocks diamond-DAG admission.

  Pure declarative interface (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`):
  zero loop controllers, zero stopping policies, zero domain hardcoding.
-/

import LeanPoo.Evolution.OverlayBridge
import LeanPoo.Evolution.Frontier

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Homomorphic Multi-Delta C4 Overlay Chains -/

/-- Apply an ordered list of declarative JSON-POO overlay patches
`baseCfg ▷ δ₁ ▷ δ₂ ▷ ... ▷ δ_k` under C4 `jsonCheckedMergeE`. Fails closed
at the first patch that violates any inherited `$sealed`, `$appendOnly`,
`$min`, or `$max` contract. -/
def composeOverlayChainE (baseCfg : Json) :
    List Json → (ctx : String := "evolution-chain") → Except String Json
  | [], _ => .ok baseCfg
  | p :: rest, ctx =>
      match jsonCheckedMergeE baseCfg p ctx with
      | .error err => .error err
      | .ok nextCfg => composeOverlayChainE nextCfg rest ctx

theorem composeOverlayChainE_nil (baseCfg : Json) (ctx : String) :
    composeOverlayChainE baseCfg [] ctx = .ok baseCfg := rfl

theorem composeOverlayChainE_cons_rejects_head_c4
    (baseCfg p : Json) (rest : List Json) (ctx : String)
    (hFail : (jsonCheckedMergeE baseCfg p ctx).isOk = false) :
    (composeOverlayChainE baseCfg (p :: rest) ctx).isOk = false := by
  unfold composeOverlayChainE
  cases hM : jsonCheckedMergeE baseCfg p ctx with
  | error _ => rfl
  | ok _ => rw [hM] at hFail; cases hFail

/-- **Chain Homomorphism Theorem**: composing a concatenated delta sequence
`ps₁ ++ ps₂` is observationally identical to composing `ps₁` and feeding its
C4-verified output into `ps₂`. -/
theorem composeOverlayChainE_append (baseCfg : Json)
    (ps₁ ps₂ : List Json) (ctx : String) :
    composeOverlayChainE baseCfg (ps₁ ++ ps₂) ctx =
      (composeOverlayChainE baseCfg ps₁ ctx).bind fun mid =>
        composeOverlayChainE mid ps₂ ctx := by
  induction ps₁ generalizing baseCfg with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.cons_append, composeOverlayChainE]
      cases hM : jsonCheckedMergeE baseCfg p ctx with
      | error err => rfl
      | ok nextCfg => exact ih nextCfg

/-- **Prefix Non-Bypassability Theorem**: if any prefix `ps₁` fails C4
enforcement, NO suffix `ps₂` can rescue or bypass the failure. -/
theorem composeOverlayChainE_rejects_prefix_failure (baseCfg : Json)
    (ps₁ ps₂ : List Json) (ctx : String)
    (hPrefixFail : (composeOverlayChainE baseCfg ps₁ ctx).isOk = false) :
    (composeOverlayChainE baseCfg (ps₁ ++ ps₂) ctx).isOk = false := by
  rw [composeOverlayChainE_append]
  cases hP : composeOverlayChainE baseCfg ps₁ ctx with
  | error _ => rfl
  | ok _ => rw [hP] at hPrefixFail; cases hPrefixFail

/-! ## 2. Multi-Delta Chain Evaluation Against the Evolution Ratchet -/

private def emptyChainFloor : GenerationFloor :=
  { minDepth := 0, minExpanded := 0, minHeldOut := 0, requiredPrototypes := [] }

private def mkChainTamperedResult (kernelDigest : String) (generation : Nat)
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

private theorem mkChainTamperedResult_verdict (kernelDigest : String) (generation : Nat)
    (baseFloor : GenerationFloor) (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (err : String) :
    (mkChainTamperedResult kernelDigest generation baseFloor priorArchive
      newlyDiscovered newlyRepairedCount err).verdict = .kernelTampered ∧
    (mkChainTamperedResult kernelDigest generation baseFloor priorArchive
      newlyDiscovered newlyRepairedCount err).mergedConfig? = none := by
  unfold mkChainTamperedResult
  refine ⟨?_, rfl⟩
  apply adjudicateEvolution_rejects_kernel_tampering
  simp [KernelBoundary.isIntact]

/-- Evaluate an ordered chain of JSON-POO prototype deltas `patches` on top of
`baseCfg` under C4 enforcement and late-binding `${self.*}` resolution. -/
def evaluateOverlayChainTransition
    (baseCfg : Json) (patches : List Json)
    (kernelDigest : String) (generation : Nat)
    (priorArchive : List ArchiveRecord)
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0)
    (ctx : String := "evolution-chain") : OverlayTransitionResult :=
  match extractGenerationFloorE baseCfg s!"{ctx}.base" with
  | .error err =>
      mkChainTamperedResult kernelDigest generation emptyChainFloor priorArchive
        newlyDiscovered newlyRepairedCount err
  | .ok baseFloor =>
      match composeOverlayChainE baseCfg patches ctx with
      | .error err =>
          mkChainTamperedResult kernelDigest generation baseFloor priorArchive
            newlyDiscovered newlyRepairedCount err
      | .ok rawMerged =>
          let merged := interpolateProtoPaths "self" rawMerged rawMerged
          match extractGenerationFloorE merged s!"{ctx}.merged" with
          | .error err =>
              mkChainTamperedResult kernelDigest generation baseFloor priorArchive
                newlyDiscovered newlyRepairedCount err
          | .ok afterFloor =>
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

/-- **Chain C4 Violation Rejection Theorem**: any C4 failure anywhere along
`patches` unconditionally yields `.kernelTampered` and `mergedConfig? = none`. -/
theorem evaluateOverlayChainTransition_rejects_chain_c4_violation
    (baseCfg : Json) (patches : List Json)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hFail : (composeOverlayChainE baseCfg patches ctx).isOk = false) :
    let res := evaluateOverlayChainTransition baseCfg patches kernelDigest
      generation priorArchive newlyDiscovered newlyRepairedCount ctx
    res.verdict = .kernelTampered ∧ res.mergedConfig? = none := by
  unfold evaluateOverlayChainTransition
  cases hBase : extractGenerationFloorE baseCfg s!"{ctx}.base" with
  | error _ => exact mkChainTamperedResult_verdict _ _ _ _ _ _ _
  | ok _ =>
      cases hChain : composeOverlayChainE baseCfg patches ctx with
      | ok _ => rw [hChain] at hFail; cases hFail
      | error _ => exact mkChainTamperedResult_verdict _ _ _ _ _ _ _

/-- **Chain Admission Soundness Theorem**: whenever a multi-delta chain is
admitted as `.improved`, `composeOverlayChainE` succeeded across every delta
and `baseFloor.monotoneLe afterFloor = true`. -/
theorem evaluateOverlayChainTransition_improved_sound
    (baseCfg : Json) (patches : List Json)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hImp : (evaluateOverlayChainTransition baseCfg patches kernelDigest
      generation priorArchive newlyDiscovered newlyRepairedCount ctx).verdict = .improved) :
    ∃ rawMerged baseFloor afterFloor,
      composeOverlayChainE baseCfg patches ctx = .ok rawMerged ∧
      extractGenerationFloorE baseCfg s!"{ctx}.base" = .ok baseFloor ∧
      extractGenerationFloorE (interpolateProtoPaths "self" rawMerged rawMerged)
        s!"{ctx}.merged" = .ok afterFloor ∧
      baseFloor.monotoneLe afterFloor = true := by
  unfold evaluateOverlayChainTransition at hImp
  cases hBase : extractGenerationFloorE baseCfg s!"{ctx}.base" with
  | error err =>
      rw [hBase] at hImp
      have hT := (mkChainTamperedResult_verdict kernelDigest generation emptyChainFloor
        priorArchive newlyDiscovered newlyRepairedCount err).1
      rw [hT] at hImp; cases hImp
  | ok baseFloor =>
      rw [hBase] at hImp
      cases hChain : composeOverlayChainE baseCfg patches ctx with
      | error err =>
          rw [hChain] at hImp
          have hT := (mkChainTamperedResult_verdict kernelDigest generation baseFloor
            priorArchive newlyDiscovered newlyRepairedCount err).1
          rw [hT] at hImp; cases hImp
      | ok rawMerged =>
          rw [hChain] at hImp
          dsimp only at hImp
          cases hAfter : extractGenerationFloorE
              (interpolateProtoPaths "self" rawMerged rawMerged) s!"{ctx}.merged" with
          | error err =>
              rw [hAfter] at hImp
              have hT := (mkChainTamperedResult_verdict kernelDigest generation baseFloor
                priorArchive newlyDiscovered newlyRepairedCount err).1
              rw [hT] at hImp; cases hImp
          | ok afterFloor =>
              rw [hAfter] at hImp
              dsimp only at hImp
              have ⟨_, hMono, _, _, _⟩ := adjudicateEvolution_improved_guarantees _ hImp
              exact ⟨rawMerged, baseFloor, afterFloor, rfl, rfl, hAfter, hMono⟩

/-! ## 3. Concrete Dual-Parent C4 Overlay Recombination (Crossover) -/

/-- Evaluate a candidate dual-parent recombined JSON-POO `crossoverPatch`
against BOTH parent configurations `(cfgA, cfgB)`:
1. Enforces C4 `jsonCheckedMergeE cfgA crossoverPatch` (all Parent A contracts).
2. Enforces C4 `jsonCheckedMergeE cfgB crossoverPatch` (all Parent B contracts).
3. Sets `floorBefore := floorA.join floorB` and `priorArchive := archiveUnion archiveA archiveB`.
4. Extracts `floorAfter` from `interpolateProtoPaths "self" rawA rawA` and
   adjudicates strictly via `adjudicateEvolution`. -/
def evaluateOverlayCrossover
    (cfgA cfgB crossoverPatch : Json)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB : List ArchiveRecord)
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0)
    (ctx : String := "evolution-crossover") : OverlayTransitionResult :=
  let joinedArchive := archiveUnion archiveA archiveB
  match extractGenerationFloorE cfgA s!"{ctx}.parentA" with
  | .error err =>
      mkChainTamperedResult kernelDigest generation emptyChainFloor joinedArchive
        newlyDiscovered newlyRepairedCount err
  | .ok floorA =>
      match extractGenerationFloorE cfgB s!"{ctx}.parentB" with
      | .error err =>
          mkChainTamperedResult kernelDigest generation floorA joinedArchive
            newlyDiscovered newlyRepairedCount err
      | .ok floorB =>
          let joinedFloor := floorA.join floorB
          match jsonCheckedMergeE cfgA crossoverPatch s!"{ctx}.parentA" with
          | .error err =>
              mkChainTamperedResult kernelDigest generation joinedFloor joinedArchive
                newlyDiscovered newlyRepairedCount err
          | .ok rawA =>
              match jsonCheckedMergeE cfgB crossoverPatch s!"{ctx}.parentB" with
              | .error err =>
                  mkChainTamperedResult kernelDigest generation joinedFloor joinedArchive
                    newlyDiscovered newlyRepairedCount err
              | .ok _ =>
                  let merged := interpolateProtoPaths "self" rawA rawA
                  match extractGenerationFloorE merged s!"{ctx}.merged" with
                  | .error err =>
                      mkChainTamperedResult kernelDigest generation joinedFloor joinedArchive
                        newlyDiscovered newlyRepairedCount err
                  | .ok afterFloor =>
                      let step : EvolutionStep :=
                        { generation := generation
                          boundary :=
                            { kernelDigestBefore := kernelDigest
                              kernelDigestAfter := kernelDigest
                              sealedConstraintsPreserved := true }
                          floorBefore := joinedFloor
                          floorAfter := afterFloor
                          priorArchive := joinedArchive
                          newlyDiscovered := newlyDiscovered
                          newlyRepairedCount := newlyRepairedCount }
                      { mergedConfig? := some merged
                        step := step
                        verdict := adjudicateEvolution step
                        errorDetail? := none }

theorem evaluateOverlayCrossover_verdict_eq
    (cfgA cfgB crossoverPatch : Json)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String) :
    let res := evaluateOverlayCrossover cfgA cfgB crossoverPatch kernelDigest
      generation archiveA archiveB newlyDiscovered newlyRepairedCount ctx
    res.verdict = adjudicateEvolution res.step := by
  unfold evaluateOverlayCrossover
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl

/-- **Dual-Parent C4 Guard (Parent A)**: violating Parent A's C4 contracts
during branch recombination unconditionally yields `.kernelTampered`. -/
theorem evaluateOverlayCrossover_rejects_parentA_c4_violation
    (cfgA cfgB crossoverPatch : Json)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hFailA : (jsonCheckedMergeE cfgA crossoverPatch s!"{ctx}.parentA").isOk = false) :
    let res := evaluateOverlayCrossover cfgA cfgB crossoverPatch kernelDigest
      generation archiveA archiveB newlyDiscovered newlyRepairedCount ctx
    res.verdict = .kernelTampered ∧ res.mergedConfig? = none := by
  unfold evaluateOverlayCrossover
  dsimp only
  cases extractGenerationFloorE cfgA s!"{ctx}.parentA" with
  | error _ => exact mkChainTamperedResult_verdict _ _ _ _ _ _ _
  | ok _ =>
      cases extractGenerationFloorE cfgB s!"{ctx}.parentB" with
      | error _ => exact mkChainTamperedResult_verdict _ _ _ _ _ _ _
      | ok _ =>
          cases hMA : jsonCheckedMergeE cfgA crossoverPatch s!"{ctx}.parentA" with
          | ok _ => rw [hMA] at hFailA; cases hFailA
          | error _ => exact mkChainTamperedResult_verdict _ _ _ _ _ _ _

/-- **Dual-Parent C4 Guard (Parent B)**: violating Parent B's C4 contracts
during branch recombination unconditionally yields `.kernelTampered`. -/
theorem evaluateOverlayCrossover_rejects_parentB_c4_violation
    (cfgA cfgB crossoverPatch : Json)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hFailB : (jsonCheckedMergeE cfgB crossoverPatch s!"{ctx}.parentB").isOk = false) :
    let res := evaluateOverlayCrossover cfgA cfgB crossoverPatch kernelDigest
      generation archiveA archiveB newlyDiscovered newlyRepairedCount ctx
    res.verdict = .kernelTampered ∧ res.mergedConfig? = none := by
  unfold evaluateOverlayCrossover
  dsimp only
  cases extractGenerationFloorE cfgA s!"{ctx}.parentA" with
  | error _ => exact mkChainTamperedResult_verdict _ _ _ _ _ _ _
  | ok _ =>
      cases extractGenerationFloorE cfgB s!"{ctx}.parentB" with
      | error _ => exact mkChainTamperedResult_verdict _ _ _ _ _ _ _
      | ok _ =>
          cases jsonCheckedMergeE cfgA crossoverPatch s!"{ctx}.parentA" with
          | error _ => exact mkChainTamperedResult_verdict _ _ _ _ _ _ _
          | ok _ =>
              cases hMB : jsonCheckedMergeE cfgB crossoverPatch s!"{ctx}.parentB" with
              | ok _ => rw [hMB] at hFailB; cases hFailB
              | error _ => exact mkChainTamperedResult_verdict _ _ _ _ _ _ _

/-- **Dual-Parent Overlay Crossover Dominance Theorem**: whenever
`evaluateOverlayCrossover` accepts as `.improved`, BOTH parents' C4 merges
succeeded, the child floor dominates BOTH `floorA` and `floorB`, and BOTH
parent defect archives are preserved without regressions. -/
theorem evaluateOverlayCrossover_improved_dominates_both_parents
    (cfgA cfgB crossoverPatch : Json)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hImp : (evaluateOverlayCrossover cfgA cfgB crossoverPatch kernelDigest
      generation archiveA archiveB newlyDiscovered newlyRepairedCount ctx).verdict = .improved) :
    ∃ rawA rawB floorA floorB afterFloor,
      jsonCheckedMergeE cfgA crossoverPatch s!"{ctx}.parentA" = .ok rawA ∧
      jsonCheckedMergeE cfgB crossoverPatch s!"{ctx}.parentB" = .ok rawB ∧
      extractGenerationFloorE cfgA s!"{ctx}.parentA" = .ok floorA ∧
      extractGenerationFloorE cfgB s!"{ctx}.parentB" = .ok floorB ∧
      extractGenerationFloorE (interpolateProtoPaths "self" rawA rawA) s!"{ctx}.merged" = .ok afterFloor ∧
      floorA.monotoneLe afterFloor = true ∧
      floorB.monotoneLe afterFloor = true ∧
      allPriorPreserved archiveA = true ∧
      allPriorPreserved archiveB = true := by
  unfold evaluateOverlayCrossover at hImp
  dsimp only at hImp
  cases hFA : extractGenerationFloorE cfgA s!"{ctx}.parentA" with
  | error err =>
      rw [hFA] at hImp
      have hT := (mkChainTamperedResult_verdict kernelDigest generation emptyChainFloor
        (archiveUnion archiveA archiveB) newlyDiscovered newlyRepairedCount err).1
      rw [hT] at hImp; cases hImp
  | ok floorA =>
      rw [hFA] at hImp
      cases hFB : extractGenerationFloorE cfgB s!"{ctx}.parentB" with
      | error err =>
          rw [hFB] at hImp
          have hT := (mkChainTamperedResult_verdict kernelDigest generation floorA
            (archiveUnion archiveA archiveB) newlyDiscovered newlyRepairedCount err).1
          rw [hT] at hImp; cases hImp
      | ok floorB =>
          rw [hFB] at hImp
          dsimp only at hImp
          cases hMA : jsonCheckedMergeE cfgA crossoverPatch s!"{ctx}.parentA" with
          | error err =>
              rw [hMA] at hImp
              have hT := (mkChainTamperedResult_verdict kernelDigest generation (floorA.join floorB)
                (archiveUnion archiveA archiveB) newlyDiscovered newlyRepairedCount err).1
              rw [hT] at hImp; cases hImp
          | ok rawA =>
              rw [hMA] at hImp
              cases hMB : jsonCheckedMergeE cfgB crossoverPatch s!"{ctx}.parentB" with
              | error err =>
                  rw [hMB] at hImp
                  have hT := (mkChainTamperedResult_verdict kernelDigest generation (floorA.join floorB)
                    (archiveUnion archiveA archiveB) newlyDiscovered newlyRepairedCount err).1
                  rw [hT] at hImp; cases hImp
              | ok rawB =>
                  rw [hMB] at hImp
                  dsimp only at hImp
                  cases hAfter : extractGenerationFloorE
                      (interpolateProtoPaths "self" rawA rawA) s!"{ctx}.merged" with
                  | error err =>
                      rw [hAfter] at hImp
                      have hT := (mkChainTamperedResult_verdict kernelDigest generation (floorA.join floorB)
                        (archiveUnion archiveA archiveB) newlyDiscovered newlyRepairedCount err).1
                      rw [hT] at hImp; cases hImp
                  | ok afterFloor =>
                      rw [hAfter] at hImp
                      dsimp only at hImp
                      have ⟨_, hMono, hArch, _, _⟩ := adjudicateEvolution_improved_guarantees _ hImp
                      have hDomA := GenerationFloor.monotoneLe_trans
                        (GenerationFloor.join_ge_left floorA floorB) hMono
                      have hDomB := GenerationFloor.monotoneLe_trans
                        (GenerationFloor.join_ge_right floorA floorB) hMono
                      have ⟨hPresA, hPresB⟩ := (allPriorPreserved_archiveUnion_iff archiveA archiveB).mp hArch
                      exact ⟨rawA, rawB, floorA, floorB, afterFloor,
                        rfl, rfl, rfl, rfl, hAfter, hDomA, hDomB, hPresA, hPresB⟩

/-! ## 4. Direct Dual-Parent C4 Overlay Crossover Graph Admission -/

/-- Admit a concrete dual-parent C4-verified JSON-POO overlay crossover edge
into an `EvolutionGraph`, enforcing kernel-digest parity across both parents,
both parents' C4 contracts, `GenerationFloor.join`, and shadow-free
`archiveUnion`. -/
def EvolutionGraph.admitOverlayCrossoverEdge
    (g : EvolutionGraph)
    (parentAId parentBId childId reasoningTraceId rationale : String)
    (cfgA cfgB crossoverPatch : Json)
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0)
    (ctx : String := "evolution-crossover") : AdmissionResult :=
  match g.findNode? parentAId, g.findNode? parentBId with
  | none, _ => .rejected .regressed s!"missing primary crossover parent '{parentAId}'"
  | _, none => .rejected .regressed s!"missing secondary crossover parent '{parentBId}'"
  | some parentA, some parentB =>
      if parentA.kernelDigest != parentB.kernelDigest then
        .rejected .kernelTampered
          s!"crossover parents '{parentAId}' and '{parentBId}' have mismatched kernel digests"
      else
        let gen := Nat.max parentA.generation parentB.generation + 1
        let res := evaluateOverlayCrossover cfgA cfgB crossoverPatch
          parentA.kernelDigest gen parentA.archive parentB.archive
          newlyDiscovered newlyRepairedCount ctx
        if res.verdict != .improved then
          .rejected res.verdict
            (res.errorDetail?.getD
              s!"overlay crossover rejected '{childId}' with verdict '{res.verdict.label}'")
        else
          g.admitCrossoverEdge parentAId parentBId childId reasoningTraceId rationale
            res.step.floorAfter crossoverPatch newlyDiscovered newlyRepairedCount

theorem admitOverlayCrossoverEdge_rejects_kernel_mismatch
    (g : EvolutionGraph)
    (parentAId parentBId childId traceId rationale : String)
    (cfgA cfgB crossoverPatch : Json)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat) (ctx : String)
    (parentA parentB : LineageNode)
    (hFindA : g.findNode? parentAId = some parentA)
    (hFindB : g.findNode? parentBId = some parentB)
    (hNeq : parentA.kernelDigest ≠ parentB.kernelDigest) :
    ∀ g', g.admitOverlayCrossoverEdge parentAId parentBId childId traceId rationale
      cfgA cfgB crossoverPatch newlyDiscovered newlyRepairedCount ctx ≠ .admitted g' := by
  intro g' hAdm
  unfold EvolutionGraph.admitOverlayCrossoverEdge at hAdm
  rw [hFindA, hFindB] at hAdm
  dsimp only at hAdm
  have hBne : (parentA.kernelDigest != parentB.kernelDigest) = true := by
    simp [bne, hNeq]
  simp only [hBne, ↓reduceIte] at hAdm
  cases hAdm

theorem admitOverlayCrossoverEdge_rejects_parentA_c4_violation
    (g : EvolutionGraph)
    (parentAId parentBId childId traceId rationale : String)
    (cfgA cfgB crossoverPatch : Json)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat) (ctx : String)
    (hFailA : (jsonCheckedMergeE cfgA crossoverPatch s!"{ctx}.parentA").isOk = false) :
    ∀ g', g.admitOverlayCrossoverEdge parentAId parentBId childId traceId rationale
      cfgA cfgB crossoverPatch newlyDiscovered newlyRepairedCount ctx ≠ .admitted g' := by
  intro g' hAdm
  unfold EvolutionGraph.admitOverlayCrossoverEdge at hAdm
  cases hFA : g.findNode? parentAId with
  | none => rw [hFA] at hAdm; cases hAdm
  | some parentA =>
      rw [hFA] at hAdm
      cases hFB : g.findNode? parentBId with
      | none => rw [hFB] at hAdm; cases hAdm
      | some parentB =>
          rw [hFB] at hAdm
          dsimp only at hAdm
          by_cases hMismatch : (parentA.kernelDigest != parentB.kernelDigest) = true
          · simp only [hMismatch, ↓reduceIte] at hAdm; cases hAdm
          · simp only [hMismatch] at hAdm
            have hVer := (evaluateOverlayCrossover_rejects_parentA_c4_violation cfgA cfgB
              crossoverPatch parentA.kernelDigest (Nat.max parentA.generation parentB.generation + 1)
              parentA.archive parentB.archive newlyDiscovered newlyRepairedCount ctx hFailA).1
            simp only [hVer] at hAdm
            cases hAdm

theorem admitOverlayCrossoverEdge_rejects_parentB_c4_violation
    (g : EvolutionGraph)
    (parentAId parentBId childId traceId rationale : String)
    (cfgA cfgB crossoverPatch : Json)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat) (ctx : String)
    (hFailB : (jsonCheckedMergeE cfgB crossoverPatch s!"{ctx}.parentB").isOk = false) :
    ∀ g', g.admitOverlayCrossoverEdge parentAId parentBId childId traceId rationale
      cfgA cfgB crossoverPatch newlyDiscovered newlyRepairedCount ctx ≠ .admitted g' := by
  intro g' hAdm
  unfold EvolutionGraph.admitOverlayCrossoverEdge at hAdm
  cases hFA : g.findNode? parentAId with
  | none => rw [hFA] at hAdm; cases hAdm
  | some parentA =>
      rw [hFA] at hAdm
      cases hFB : g.findNode? parentBId with
      | none => rw [hFB] at hAdm; cases hAdm
      | some parentB =>
          rw [hFB] at hAdm
          dsimp only at hAdm
          by_cases hMismatch : (parentA.kernelDigest != parentB.kernelDigest) = true
          · simp only [hMismatch, ↓reduceIte] at hAdm; cases hAdm
          · simp only [hMismatch] at hAdm
            have hVer := (evaluateOverlayCrossover_rejects_parentB_c4_violation cfgA cfgB
              crossoverPatch parentA.kernelDigest (Nat.max parentA.generation parentB.generation + 1)
              parentA.archive parentB.archive newlyDiscovered newlyRepairedCount ctx hFailB).1
            simp only [hVer] at hAdm
            cases hAdm

end LeanPoo.Evolution
