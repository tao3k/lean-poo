-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.BaseContract

/-!
  # Slot-Guided Monotonic Mixin Evolution (`LeanPoo.Evolution.MixinEvolution`)

  Bridges four domain-agnostic kernel layers into a single atomic, pure
  functional evolution-step interface for external reasoning engines (e.g.,
  KONT, AI Agentic Lab, AMRR):

  1. **Hard Base-Contract Capability Anti-Escape (`LeanPoo.Verification.BaseContract`)**:
     Every required capability slot declared in the base contract's JSON
     extensions (e.g., external reasoning engines or bounded model checkers)
     MUST be explicitly declared without silent omission, bare booleans, or
     unjustified trigger bypasses — emitting structured Data JSON
     `capabilityGuides` on any violation.
  2. **Monotonic Base & Mixin Retention**: once a reusable domain base backbone
     is inherited or an optional POO mixin is adopted in generation `n`,
     generation `n + 1` can NEVER drop it (preventing task substitution and
     silent invariant regression).
  3. **Declarative POO Mixin Composition (`LeanPoo.Verification.PrototypeMixin`)**:
     evaluates the proposed generation's project-determined base backbones,
     optional POO mixin slot bindings, and adaptive specialization under C4
     non-weakening.
  4. **Constructive Non-Vacuity Gate (`LeanPoo.Verification.SpecSoundness`)**:
     blocks promotion whenever premises are uninhabited, mutants are not
     discriminated, or host differential drift is non-zero.

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

def mixinEvolutionSchema : String := "leanpoo.mixin-evolution-step.v1"

/-- Immutable snapshot of the previously committed prototype generation. -/
structure MixinGenerationState where
  generation : Nat
  inheritedBases : List String
  adoptedMixins : List String
  mergedPrototype : Json

/-- Proposed next generation submitted by an LLM or external reasoning engine. -/
structure MixinEvolutionProposal where
  projectId : String
  capabilityExtensions : List Json := []
  capabilityDecisions : Json := Json.mkObj []
  selectedBases : List String
  observedTriggers : List String
  verifiedTheorems : List String
  mixinDecisions : Json
  specialization : Json
  soundnessExtensions : List Json
  soundnessClaim : Json

inductive MixinEvolutionStatus where
  | committed
  | rejectedCapabilityEscape
  | rejectedBaseDrop
  | rejectedMixinDrop
  | rejectedMixinGaps
  | rejectedSpecSoundness
  deriving DecidableEq, Repr

def MixinEvolutionStatus.tag : MixinEvolutionStatus → String
  | .committed => "committed"
  | .rejectedCapabilityEscape => "rejected-capability-escape"
  | .rejectedBaseDrop => "rejected-base-drop"
  | .rejectedMixinDrop => "rejected-mixin-drop"
  | .rejectedMixinGaps => "rejected-mixin-gaps"
  | .rejectedSpecSoundness => "rejected-spec-soundness"

def MixinEvolutionStatus.isCommitted : MixinEvolutionStatus → Bool
  | .committed => true
  | _ => false

structure GuidedEvolutionVerdict where
  projectId : String
  fromGeneration : Nat
  toGeneration : Nat
  status : MixinEvolutionStatus
  droppedBases : List String
  droppedMixins : List String
  newlyAddedBases : List String
  newlyAdoptedMixins : List String
  capabilityGuides : List CapabilityGuide
  nextGuides : List MixinReasoningGuide
  capabilityVerdict : GateVerdict
  compositionVerdict : MixinCompositionVerdict
  soundnessVerdict : SpecSoundnessVerdict

def GuidedEvolutionVerdict.isCommitted (v : GuidedEvolutionVerdict) : Bool :=
  v.status.isCommitted

def GuidedEvolutionVerdict.toJson (v : GuidedEvolutionVerdict) : Json :=
  Json.mkObj
    [ ("schema", .str mixinEvolutionSchema),
      ("projectId", .str v.projectId),
      ("fromGeneration", Lean.toJson v.fromGeneration),
      ("toGeneration", Lean.toJson v.toGeneration),
      ("status", .str v.status.tag),
      ("committed", .bool v.isCommitted),
      ("droppedBases", .arr (v.droppedBases.map Json.str).toArray),
      ("droppedMixins", .arr (v.droppedMixins.map Json.str).toArray),
      ("newlyAddedBases", .arr (v.newlyAddedBases.map Json.str).toArray),
      ("newlyAdoptedMixins", .arr (v.newlyAdoptedMixins.map Json.str).toArray),
      ("capabilityGuides", .arr (v.capabilityGuides.map CapabilityGuide.toJson).toArray),
      ("nextGuides", .arr (v.nextGuides.map MixinReasoningGuide.toJson).toArray),
      ("capabilityVerdict", v.capabilityVerdict.toJson),
      ("compositionVerdict", v.compositionVerdict.toJson),
      ("soundnessVerdict", v.soundnessVerdict.toJson) ]

def droppedItems (prior next : List String) : List String :=
  prior.filter fun item => !next.contains item

def addedItems (prior next : List String) : List String :=
  next.filter fun item => !prior.contains item

def extractReasoningGuides (verdicts : List MixinEvalVerdict) :
    List MixinReasoningGuide :=
  verdicts.filterMap fun v => v.guide?

/-- Pure classification gate combining Base-Contract capability anti-escape,
monotonic base/mixin retention, declarative POO mixin completeness, and
`SpecSoundness` non-vacuity. -/
def classifyGuidedEvolutionWithCap
    (priorBases priorAdopted : List String)
    (fromGen : Nat)
    (cap : GateVerdict)
    (comp : MixinCompositionVerdict)
    (sound : SpecSoundnessVerdict) : GuidedEvolutionVerdict :=
  let dropB := droppedItems priorBases comp.inheritedBases
  let dropM := droppedItems priorAdopted comp.adoptedMixins
  let addB := addedItems priorBases comp.inheritedBases
  let addM := addedItems priorAdopted comp.adoptedMixins
  let capGuides := extractCapabilityGuides cap.verdicts
  let guides := extractReasoningGuides comp.mixinVerdicts
  let status : MixinEvolutionStatus :=
    if !cap.admitted then .rejectedCapabilityEscape
    else if !dropB.isEmpty then .rejectedBaseDrop
    else if !dropM.isEmpty then .rejectedMixinDrop
    else if !comp.admitted then .rejectedMixinGaps
    else if !sound.isAdmitted then .rejectedSpecSoundness
    else .committed
  { projectId := comp.projectId
    fromGeneration := fromGen
    toGeneration := if status.isCommitted then fromGen + 1 else fromGen
    status := status
    droppedBases := dropB
    droppedMixins := dropM
    newlyAddedBases := addB
    newlyAdoptedMixins := addM
    capabilityGuides := capGuides
    nextGuides := guides
    capabilityVerdict := cap
    compositionVerdict := comp
    soundnessVerdict := sound }

/-- Convenience wrapper when no extra capability slots are declared (trivially
admitted empty `GateVerdict`). -/
def emptyAdmittedGateVerdict : GateVerdict :=
  { admitted := true, minRationaleChars := 12, verdicts := [] }

def classifyGuidedEvolution
    (priorBases priorAdopted : List String)
    (fromGen : Nat)
    (comp : MixinCompositionVerdict)
    (sound : SpecSoundnessVerdict) : GuidedEvolutionVerdict :=
  classifyGuidedEvolutionWithCap priorBases priorAdopted fromGen emptyAdmittedGateVerdict comp sound

/-- Verify that a newly materialized prototype `next` monotonically refines a
previously materialized prototype `prior` on every `$sealed`, `$min`, and
`$appendOnly` contract slot without treating `next` as a raw delta patch. -/
def verifyMaterializedMonotonicE (prior next : Json) (ctx : String) :
    Except String Unit := do
  -- 1. All `$sealed` slots in `prior` must retain identical values in `next`
  match prior.getObjVal? "$sealed" with
  | .ok (.arr keys) =>
      for kJson in keys do
        match kJson.getStr? with
        | .ok k =>
            match prior.getObjVal? k, next.getObjVal? k with
            | .ok vPrior, .ok vNext =>
                if vPrior != vNext then
                  .error s!"{ctx}: '$sealed' slot '{k}' regressed from prior generation"
            | .ok _, .error _ =>
                .error s!"{ctx}: '$sealed' slot '{k}' missing in next generation"
            | _, _ => pure ()
        | .error _ => pure ()
  | _ => pure ()
  -- 2. All `$min` numeric floors in `prior` must satisfy next >= prior
  match prior.getObjVal? "$min" with
  | .ok (.obj minMap) =>
      for (k, _) in minMap.toList do
        match prior.getObjValAs? Nat k, next.getObjValAs? Nat k with
        | .ok pVal, .ok nVal =>
            if nVal < pVal then
              .error s!"{ctx}: '$min' slot '{k}' lowered ({nVal} < {pVal})"
        | .ok _, .error _ =>
            .error s!"{ctx}: '$min' slot '{k}' missing in next generation"
        | _, _ => pure ()
  | _ => pure ()
  -- 3. All `$appendOnly` array entries in `prior` must remain present in `next`
  match prior.getObjVal? "$appendOnly" with
  | .ok (.arr keys) =>
      for kJson in keys do
        match kJson.getStr? with
        | .ok k =>
            match prior.getObjVal? k, next.getObjVal? k with
            | .ok (.arr pArr), .ok (.arr nArr) =>
                for item in pArr do
                  if !nArr.contains item then
                    .error s!"{ctx}: '$appendOnly' slot '{k}' dropped prior entry {item.compress}"
            | .ok (.arr _), _ =>
                .error s!"{ctx}: '$appendOnly' slot '{k}' missing or non-array in next generation"
            | _, _ => pure ()
        | .error _ => pure ()
  | _ => pure ()

/-- End-to-end atomic slot-guided mixin evolution step:
1. Composes & evaluates the proposed POO base+mixin+specialization chain via
   `composeAndEvaluateMixinsE` (failing closed on bare booleans or C4 errors).
2. Evaluates `SpecSoundness` (`evaluateSpecSoundnessE`) on the proposed claim.
3. Classifies monotonic base/mixin retention, mixin slot completeness, and
   non-vacuity via `classifyGuidedEvolution`.
4. When committed, verifies `verifyMaterializedMonotonicE` against
   `prior.mergedPrototype` so no previously `$sealed`, `$min`, or `$appendOnly`
   slot regressed across generations. -/
def stepGuidedMixinEvolutionE
    (prior : MixinGenerationState)
    (baseCatalog : List BasePrototypeSpec)
    (mixinCatalog : List MixinSlotSpec)
    (proposal : MixinEvolutionProposal)
    (ctx : String := "mixin-evolution") :
    Except String (GuidedEvolutionVerdict × MixinGenerationState) := do
  let bc ← evaluateBaseContractE baseCatalog mixinCatalog
    { projectId := proposal.projectId
      capabilityExtensions := proposal.capabilityExtensions
      capabilityDecisions := proposal.capabilityDecisions
      selectedBases := proposal.selectedBases
      observedTriggers := proposal.observedTriggers
      verifiedTheorems := proposal.verifiedTheorems
      mixinDecisions := proposal.mixinDecisions
      specialization := proposal.specialization
      soundnessExtensions := proposal.soundnessExtensions
      soundnessClaim := proposal.soundnessClaim }
    s!"{ctx}.baseContract"
  let verdict := classifyGuidedEvolutionWithCap
    prior.inheritedBases prior.adoptedMixins prior.generation
    bc.capabilityVerdict bc.compositionVerdict bc.soundnessVerdict
  if verdict.isCommitted then
    verifyMaterializedMonotonicE prior.mergedPrototype bc.compositionVerdict.mergedPrototype s!"{ctx}.monotonic"
  let nextState : MixinGenerationState :=
    if verdict.isCommitted then
      { generation := prior.generation + 1
        inheritedBases := bc.compositionVerdict.inheritedBases
        adoptedMixins := bc.compositionVerdict.adoptedMixins
        mergedPrototype := bc.compositionVerdict.mergedPrototype }
    else
      prior
  .ok (verdict, nextState)

/-! ## Constructive Kernel Soundness Theorems -/

/-- **Theorem 0 (Hard Base-Contract Capability Anti-Escape)**: escaping ANY
required base-contract capability slot (`cap.admitted = false`) ALWAYS blocks
evolution commit as `.rejectedCapabilityEscape` without advancing generation. -/
theorem classifyGuidedEvolutionWithCap_rejects_capability_escape
    (priorB priorM : List String) (gen : Nat)
    (cap : GateVerdict) (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hCap : cap.admitted = false) :
    let v := classifyGuidedEvolutionWithCap priorB priorM gen cap comp sound
    v.status = .rejectedCapabilityEscape ∧ v.isCommitted = false ∧ v.toGeneration = gen := by
  dsimp only [classifyGuidedEvolutionWithCap]
  simp only [hCap, Bool.not_false, ↓reduceIte,
             GuidedEvolutionVerdict.isCommitted, MixinEvolutionStatus.isCommitted,
             Bool.false_eq_true, and_self]

/-- **Theorem 1 (Monotonic Base Backbone Retention)**: dropping ANY previously
inherited domain base backbone ALWAYS fails closed as `.rejectedBaseDrop`. -/
theorem classifyGuidedEvolution_rejects_base_drop
    (priorB priorM : List String) (gen : Nat)
    (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hDrop : (droppedItems priorB comp.inheritedBases).isEmpty = false) :
    let v := classifyGuidedEvolution priorB priorM gen comp sound
    v.status = .rejectedBaseDrop ∧ v.isCommitted = false ∧ v.toGeneration = gen := by
  dsimp only [classifyGuidedEvolution, classifyGuidedEvolutionWithCap, emptyAdmittedGateVerdict]
  simp only [hDrop, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
             GuidedEvolutionVerdict.isCommitted, MixinEvolutionStatus.isCommitted, and_self]

/-- **Theorem 2 (Monotonic Adopted-Mixin Retention)**: dropping ANY previously
adopted optional POO mixin ALWAYS fails closed as `.rejectedMixinDrop` once
bases are preserved (defeating task substitution). -/
theorem classifyGuidedEvolution_rejects_mixin_drop
    (priorB priorM : List String) (gen : Nat)
    (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hBaseOk : (droppedItems priorB comp.inheritedBases).isEmpty = true)
    (hDropM : (droppedItems priorM comp.adoptedMixins).isEmpty = false) :
    let v := classifyGuidedEvolution priorB priorM gen comp sound
    v.status = .rejectedMixinDrop ∧ v.isCommitted = false ∧ v.toGeneration = gen := by
  dsimp only [classifyGuidedEvolution, classifyGuidedEvolutionWithCap, emptyAdmittedGateVerdict]
  simp only [hBaseOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             hDropM, Bool.not_false,
             GuidedEvolutionVerdict.isCommitted, MixinEvolutionStatus.isCommitted, and_self]

/-- **Theorem 3 (No Vacuous Proof Promotion)**: even when bases, mixins, and
POO slots all pass, a non-admitted `SpecSoundnessVerdict` ALWAYS blocks
promotion as `.rejectedSpecSoundness`. -/
theorem classifyGuidedEvolution_rejects_vacuous_promotion
    (priorB priorM : List String) (gen : Nat)
    (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hBaseOk : (droppedItems priorB comp.inheritedBases).isEmpty = true)
    (hMixinOk : (droppedItems priorM comp.adoptedMixins).isEmpty = true)
    (hCompOk : comp.admitted = true)
    (hVac : sound.isAdmitted = false) :
    let v := classifyGuidedEvolution priorB priorM gen comp sound
    v.status = .rejectedSpecSoundness ∧ v.isCommitted = false ∧ v.toGeneration = gen := by
  dsimp only [classifyGuidedEvolution, classifyGuidedEvolutionWithCap, emptyAdmittedGateVerdict]
  simp only [hBaseOk, hMixinOk, hCompOk, hVac, Bool.not_true, Bool.not_false,
             Bool.false_eq_true, ↓reduceIte,
             GuidedEvolutionVerdict.isCommitted, MixinEvolutionStatus.isCommitted, and_self]

/-- **Theorem 4 (Committed Evolution Soundness)**: every `.committed` guided
evolution step provably satisfies the hard Base Contract (`cap.admitted = true`),
preserves ALL prior bases, preserves ALL prior adopted mixins, satisfies
`comp.admitted = true`, satisfies `sound.isAdmitted = true`, and advances
`toGeneration = gen + 1`. -/
theorem classifyGuidedEvolutionWithCap_committed_sound
    (priorB priorM : List String) (gen : Nat)
    (cap : GateVerdict) (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hComm : (classifyGuidedEvolutionWithCap priorB priorM gen cap comp sound).status = .committed) :
    cap.admitted = true ∧
    (∀ b ∈ priorB, comp.inheritedBases.contains b = true) ∧
    (∀ m ∈ priorM, comp.adoptedMixins.contains m = true) ∧
    comp.admitted = true ∧
    sound.isAdmitted = true ∧
    (classifyGuidedEvolutionWithCap priorB priorM gen cap comp sound).toGeneration = gen + 1 := by
  dsimp only [classifyGuidedEvolutionWithCap] at hComm ⊢
  split at hComm
  · cases hComm
  · next hCap =>
    split at hComm
    · cases hComm
    · next hNoDropB =>
      split at hComm
      · cases hComm
      · next hNoDropM =>
        split at hComm
        · cases hComm
        · next hComp =>
          split at hComm
          · cases hComm
          · next hSound =>
            have hCapT : cap.admitted = true := by
              cases hA : cap.admitted
              · exfalso; apply hCap; simp [hA]
              · rfl
            have hCompT : comp.admitted = true := by
              cases hC : comp.admitted
              · exfalso; apply hComp; simp [hC]
              · rfl
            have hSoundT : sound.isAdmitted = true := by
              cases hS : sound.isAdmitted
              · exfalso; apply hSound; simp [hS]
              · rfl
            have hDropBNil : droppedItems priorB comp.inheritedBases = [] := by
              apply List.isEmpty_iff.mp
              cases hE : (droppedItems priorB comp.inheritedBases).isEmpty
              · exfalso; apply hNoDropB; simp [hE]
              · rfl
            have hDropMNil : droppedItems priorM comp.adoptedMixins = [] := by
              apply List.isEmpty_iff.mp
              cases hE : (droppedItems priorM comp.adoptedMixins).isEmpty
              · exfalso; apply hNoDropM; simp [hE]
              · rfl
            refine ⟨hCapT, ?_, ?_, hCompT, hSoundT, ?_⟩
            · intro b hMem
              cases hC : comp.inheritedBases.contains b
              · exfalso
                have hIn : b ∈ droppedItems priorB comp.inheritedBases :=
                  List.mem_filter.mpr ⟨hMem, by rw [hC]; rfl⟩
                rw [hDropBNil] at hIn; cases hIn
              · rfl
            · intro m hMem
              cases hC : comp.adoptedMixins.contains m
              · exfalso
                have hIn : m ∈ droppedItems priorM comp.adoptedMixins :=
                  List.mem_filter.mpr ⟨hMem, by rw [hC]; rfl⟩
                rw [hDropMNil] at hIn; cases hIn
              · rfl
            · simp [hCap, hNoDropB, hNoDropM, hComp, hSound, MixinEvolutionStatus.isCommitted]

theorem classifyGuidedEvolution_committed_sound
    (priorB priorM : List String) (gen : Nat)
    (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hComm : (classifyGuidedEvolution priorB priorM gen comp sound).status = .committed) :
    (∀ b ∈ priorB, comp.inheritedBases.contains b = true) ∧
    (∀ m ∈ priorM, comp.adoptedMixins.contains m = true) ∧
    comp.admitted = true ∧
    sound.isAdmitted = true ∧
    (classifyGuidedEvolution priorB priorM gen comp sound).toGeneration = gen + 1 := by
  have h := classifyGuidedEvolutionWithCap_committed_sound priorB priorM gen
    emptyAdmittedGateVerdict comp sound hComm
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end LeanPoo.Evolution
