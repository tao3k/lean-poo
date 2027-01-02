-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.MixinEvolution

/-!
  # Declarative Reasoning Agenda Reflection & Parallel-Branch Mixin Reconciliation
    (`LeanPoo.Evolution.MixinReconciliation`)

  Domain-agnostic kernel layer completing the agentic POO evolution loop for
  external reasoning engines (KONT, AI Agentic Lab, AMRR):

  1. **Declarative Base-Contract & Catalog Reflection (`reflectReasoningAgendaE`)**:
     Given Layer-2 capability-gate extensions, reusable domain base prototypes,
     optional POO mixin specs, and objective `observedTriggers`, synthesizes a
     pure structured Data JSON **Reasoning Agenda** exposing:
     - Required base-contract capability slots (`whenToUse`, `activeTriggers`,
       `requiredObligations`, `entrypoints`, Data JSON `minimalTemplate`) so
       agents never suffer interface amnesia or silent escape.
     - Available reusable domain base backbones (`baseId`, `description`).
     - Triggered mandatory vs optional POO mixins (`description`,
       `reasoningPrompts`, `requiredSlots`, Data JSON `guideTemplate`).
  2. **Parallel-Branch Monotonic Mixin Reconciliation (`reconcileMixinGenerationsE`)**:
     When two parallel reasoning branches (`left`, `right : MixinGenerationState`)
     independently evolve from a common ancestor (e.g., Branch A adopts one
     backbone/mixin and binds its slots; Branch B adopts another), reconciles
     both branches into a single merged generation:
     - Rejects conflicting `$sealed` / `$min` / prototype values fail-closed via
       symmetric `verifyMaterializedMonotonicE` checks.
     - Monotonically unions all inherited bases and adopted mixins from BOTH
       branches (rejecting any dropped base or mixin from either branch).
     - Enforces the full unified `BaseContract` (`CapabilityGate` anti-escape +
       `PrototypeMixin` + `SpecSoundness`) on the merged generation.
     - Advances generation to `max left.generation right.generation + 1` ONLY
       when committed.

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

def reasoningAgendaSchema : String := "leanpoo.reasoning-agenda.v1"
def mixinReconciliationSchema : String := "leanpoo.mixin-reconciliation.v1"

/-! ## 1. Declarative Base-Contract & Catalog Reflection -/

structure CapabilityAgendaEntry where
  slotName : String
  whenToUse : String
  activeTriggers : List String
  mandatoryNow : Bool
  requiredObligations : List String
  entrypoints : List String
  minimalTemplate : Json
  hardChecksEnforced : List String

def CapabilityAgendaEntry.toJson (e : CapabilityAgendaEntry) : Json :=
  Json.mkObj
    [ ("slotName", .str e.slotName),
      ("whenToUse", .str e.whenToUse),
      ("activeTriggers", .arr (e.activeTriggers.map Json.str).toArray),
      ("mandatoryNow", .bool e.mandatoryNow),
      ("requiredObligations", .arr (e.requiredObligations.map Json.str).toArray),
      ("entrypoints", .arr (e.entrypoints.map Json.str).toArray),
      ("minimalTemplate", e.minimalTemplate),
      ("hardChecksEnforced", .arr (e.hardChecksEnforced.map Json.str).toArray) ]

structure MixinAgendaEntry where
  mixinId : String
  description : String
  whenToAdopt : String
  activeTriggers : List String
  mandatoryNow : Bool
  reasoningPrompts : List String
  requiredSlots : List String
  guideTemplate : Json

def MixinAgendaEntry.toJson (e : MixinAgendaEntry) : Json :=
  Json.mkObj
    [ ("mixinId", .str e.mixinId),
      ("description", .str e.description),
      ("whenToAdopt", .str e.whenToAdopt),
      ("activeTriggers", .arr (e.activeTriggers.map Json.str).toArray),
      ("mandatoryNow", .bool e.mandatoryNow),
      ("reasoningPrompts", .arr (e.reasoningPrompts.map Json.str).toArray),
      ("requiredSlots", .arr (e.requiredSlots.map Json.str).toArray),
      ("guideTemplate", e.guideTemplate) ]

structure BaseAgendaEntry where
  baseId : String
  description : String

def BaseAgendaEntry.toJson (e : BaseAgendaEntry) : Json :=
  Json.mkObj [("baseId", .str e.baseId), ("description", .str e.description)]

structure ReasoningAgenda where
  observedTriggers : List String
  capabilitySlots : List CapabilityAgendaEntry
  baseBackbones : List BaseAgendaEntry
  triggeredMixins : List MixinAgendaEntry
  optionalMixins : List MixinAgendaEntry

def ReasoningAgenda.toJson (a : ReasoningAgenda) : Json :=
  Json.mkObj
    [ ("schema", .str reasoningAgendaSchema),
      ("observedTriggers", .arr (a.observedTriggers.map Json.str).toArray),
      ("requiredCapabilitySlots", .arr (a.capabilitySlots.map CapabilityAgendaEntry.toJson).toArray),
      ("baseBackbones", .arr (a.baseBackbones.map BaseAgendaEntry.toJson).toArray),
      ("triggeredMixins", .arr (a.triggeredMixins.map MixinAgendaEntry.toJson).toArray),
      ("optionalMixins", .arr (a.optionalMixins.map MixinAgendaEntry.toJson).toArray) ]

private def mrOptStrList (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok v => (Lean.fromJson? (α := List String) v).toOption.getD []
  | .error _ => []

/-- Reflect all hard Base-Contract capability slots, reusable domain base
backbones, and optional POO mixins against `observedTriggers`, producing a
pure Data JSON `ReasoningAgenda` for dynamic LLM / KONT planning. -/
def reflectReasoningAgendaE
    (capabilityExtensions : List Json)
    (baseCatalog : List BasePrototypeSpec)
    (mixinCatalog : List MixinSlotSpec)
    (observedTriggers : List String)
    (ctx : String := "mixin-agenda") : Except String ReasoningAgenda := do
  let mergedCap ← extendCapabilityGatePrototypeE capabilityExtensions s!"{ctx}.cap"
  let reqSlots := mrOptStrList mergedCap "requiredSlots"
  let globalTrigs := mrOptStrList mergedCap "mandatoryTriggers"
  let specsObj ←
    match mergedCap.getObjVal? "slotSpecs" with
    | .ok (.obj m) => .ok m
    | _ => .error s!"{ctx}: 'slotSpecs' must be a JSON object"
  let capEntries ← reqSlots.mapM fun slotName => do
    let specJson ←
      match specsObj.get? slotName with
      | some sj => .ok sj
      | none => .error s!"{ctx}: required slot '{slotName}' missing from 'slotSpecs'"
    let raw ← decodeCapabilitySlotSpecE slotName specJson s!"{ctx}.slotSpecs.{slotName}"
    let full := { raw with mandatoryTriggers := raw.mandatoryTriggers ++ globalTrigs }
    let fired := activeTriggers full observedTriggers
    .ok
      { slotName := full.slotName
        whenToUse := full.whenToUse
        activeTriggers := fired
        mandatoryNow := !fired.isEmpty
        requiredObligations := full.requiredObligations
        entrypoints := full.entrypoints
        minimalTemplate := full.minimalTemplate
        hardChecksEnforced := full.hardChecksEnforced }
  let baseEntries : List BaseAgendaEntry :=
    baseCatalog.map fun b => { baseId := b.baseId, description := b.description }
  let allMixEntries : List MixinAgendaEntry :=
    mixinCatalog.map fun m =>
      let fired := mixinActiveTriggers m observedTriggers
      { mixinId := m.mixinId
        description := m.description
        whenToAdopt := m.whenToAdopt
        activeTriggers := fired
        mandatoryNow := !fired.isEmpty
        reasoningPrompts := m.reasoningPrompts
        requiredSlots := m.requiredSlots
        guideTemplate := m.guideTemplate }
  let trigMix := allMixEntries.filter fun e => e.mandatoryNow
  let optMix := allMixEntries.filter fun e => !e.mandatoryNow
  .ok
    { observedTriggers := observedTriggers
      capabilitySlots := capEntries
      baseBackbones := baseEntries
      triggeredMixins := trigMix
      optionalMixins := optMix }

/-! ## 2. Parallel-Branch Monotonic Mixin Reconciliation -/

def unionDedup (xs ys : List String) : List String :=
  ys.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) xs

/-- Merge two branch JSON decision objects fail-closed: identical keys with
divergent JSON values produce an explicit conflict error rather than silently
overwriting one branch's slot bindings or capability declarations. -/
def mergeDisjointJsonObjE (left right : Json) (ctx : String) : Except String Json :=
  match left, right with
  | .obj lm, .obj rm => do
      let mut out := lm
      for (k, rv) in rm.toList do
        match out.get? k with
        | none => out := out.insert k rv
        | some lv =>
            if lv != rv then
              .error s!"{ctx}: conflicting binding for key '{k}' across parallel branches"
      .ok (.obj out)
  | _, _ => .error s!"{ctx}: branch decision objects must be JSON objects"

structure MixinReconciliationProposal where
  projectId : String
  capabilityExtensions : List Json := []
  leftCapabilityDecisions : Json := Json.mkObj []
  rightCapabilityDecisions : Json := Json.mkObj []
  observedTriggers : List String
  verifiedTheorems : List String := []
  leftMixinDecisions : Json := Json.mkObj []
  rightMixinDecisions : Json := Json.mkObj []
  mergedSpecialization : Json := Json.mkObj []
  soundnessExtensions : List Json := []
  soundnessClaim : Json

structure MixinReconciliationVerdict where
  projectId : String
  leftGeneration : Nat
  rightGeneration : Nat
  mergedGeneration : Nat
  status : MixinEvolutionStatus
  droppedBases : List String
  droppedMixins : List String
  unionBases : List String
  unionMixins : List String
  capabilityGuides : List CapabilityGuide
  nextGuides : List MixinReasoningGuide
  capabilityVerdict : GateVerdict
  compositionVerdict : MixinCompositionVerdict
  soundnessVerdict : SpecSoundnessVerdict

def MixinReconciliationVerdict.isCommitted (v : MixinReconciliationVerdict) : Bool :=
  v.status.isCommitted

def MixinReconciliationVerdict.toJson (v : MixinReconciliationVerdict) : Json :=
  Json.mkObj
    [ ("schema", .str mixinReconciliationSchema),
      ("projectId", .str v.projectId),
      ("leftGeneration", Lean.toJson v.leftGeneration),
      ("rightGeneration", Lean.toJson v.rightGeneration),
      ("mergedGeneration", Lean.toJson v.mergedGeneration),
      ("status", .str v.status.tag),
      ("committed", .bool v.isCommitted),
      ("droppedBases", .arr (v.droppedBases.map Json.str).toArray),
      ("droppedMixins", .arr (v.droppedMixins.map Json.str).toArray),
      ("unionBases", .arr (v.unionBases.map Json.str).toArray),
      ("unionMixins", .arr (v.unionMixins.map Json.str).toArray),
      ("capabilityGuides", .arr (v.capabilityGuides.map CapabilityGuide.toJson).toArray),
      ("nextGuides", .arr (v.nextGuides.map MixinReasoningGuide.toJson).toArray),
      ("capabilityVerdict", v.capabilityVerdict.toJson),
      ("compositionVerdict", v.compositionVerdict.toJson),
      ("soundnessVerdict", v.soundnessVerdict.toJson) ]

/-- Pure classification gate reconciling two parallel branches against the
unified Base Contract (`CapabilityGate` + `PrototypeMixin` + `SpecSoundness`)
and monotonic preservation of BOTH branches' bases and adopted mixins. -/
def classifyReconciliation
    (leftBases rightBases leftAdopted rightAdopted : List String)
    (leftGen rightGen : Nat)
    (cap : GateVerdict)
    (comp : MixinCompositionVerdict)
    (sound : SpecSoundnessVerdict) : MixinReconciliationVerdict :=
  let reqBases := unionDedup leftBases rightBases
  let reqMixins := unionDedup leftAdopted rightAdopted
  let dropB := droppedItems reqBases comp.inheritedBases
  let dropM := droppedItems reqMixins comp.adoptedMixins
  let capGuides := extractCapabilityGuides cap.verdicts
  let guides := extractReasoningGuides comp.mixinVerdicts
  let status : MixinEvolutionStatus :=
    if !cap.admitted then .rejectedCapabilityEscape
    else if !dropB.isEmpty then .rejectedBaseDrop
    else if !dropM.isEmpty then .rejectedMixinDrop
    else if !comp.admitted then .rejectedMixinGaps
    else if !sound.isAdmitted then .rejectedSpecSoundness
    else .committed
  let baseGen := max leftGen rightGen
  { projectId := comp.projectId
    leftGeneration := leftGen
    rightGeneration := rightGen
    mergedGeneration := if status.isCommitted then baseGen + 1 else baseGen
    status := status
    droppedBases := dropB
    droppedMixins := dropM
    unionBases := reqBases
    unionMixins := reqMixins
    capabilityGuides := capGuides
    nextGuides := guides
    capabilityVerdict := cap
    compositionVerdict := comp
    soundnessVerdict := sound }

/-- End-to-end parallel-branch monotonic mixin reconciliation:
1. Merges `leftCapabilityDecisions` & `rightCapabilityDecisions` AND
   `leftMixinDecisions` & `rightMixinDecisions` fail-closed (any conflicting
   slot binding or capability decision aborts immediately).
2. Computes the union of inherited bases (`unionDedup left.inheritedBases right.inheritedBases`).
3. Evaluates the unified Hard Base Contract (`evaluateBaseContractE`) on the
   merged decisions and `mergedSpecialization`.
4. Classifies monotonic retention of BOTH branches + capability anti-escape +
   mixin completeness + non-vacuity via `classifyReconciliation`.
5. When committed, verifies `verifyMaterializedMonotonicE` against BOTH
   `left.mergedPrototype` AND `right.mergedPrototype` so no `$sealed`, `$min`,
   or `$appendOnly` invariant from either branch regressed. -/
def reconcileMixinGenerationsE
    (left right : MixinGenerationState)
    (baseCatalog : List BasePrototypeSpec)
    (mixinCatalog : List MixinSlotSpec)
    (proposal : MixinReconciliationProposal)
    (ctx : String := "mixin-reconciliation") :
    Except String (MixinReconciliationVerdict × MixinGenerationState) := do
  let mergedCapDec ← mergeDisjointJsonObjE
    proposal.leftCapabilityDecisions proposal.rightCapabilityDecisions s!"{ctx}.capDecisions"
  let mergedMixDec ← mergeDisjointJsonObjE
    proposal.leftMixinDecisions proposal.rightMixinDecisions s!"{ctx}.mixinDecisions"
  let reqBases := unionDedup left.inheritedBases right.inheritedBases
  let bc ← evaluateBaseContractE baseCatalog mixinCatalog
    { projectId := proposal.projectId
      capabilityExtensions := proposal.capabilityExtensions
      capabilityDecisions := mergedCapDec
      selectedBases := reqBases
      observedTriggers := proposal.observedTriggers
      verifiedTheorems := proposal.verifiedTheorems
      mixinDecisions := mergedMixDec
      specialization := proposal.mergedSpecialization
      soundnessExtensions := proposal.soundnessExtensions
      soundnessClaim := proposal.soundnessClaim }
    s!"{ctx}.baseContract"
  let verdict := classifyReconciliation
    left.inheritedBases right.inheritedBases
    left.adoptedMixins right.adoptedMixins
    left.generation right.generation
    bc.capabilityVerdict bc.compositionVerdict bc.soundnessVerdict
  if verdict.isCommitted then
    verifyMaterializedMonotonicE left.mergedPrototype bc.compositionVerdict.mergedPrototype s!"{ctx}.monotonic.left"
    verifyMaterializedMonotonicE right.mergedPrototype bc.compositionVerdict.mergedPrototype s!"{ctx}.monotonic.right"
  let mergedState : MixinGenerationState :=
    if verdict.isCommitted then
      { generation := verdict.mergedGeneration
        inheritedBases := bc.compositionVerdict.inheritedBases
        adoptedMixins := bc.compositionVerdict.adoptedMixins
        mergedPrototype := bc.compositionVerdict.mergedPrototype }
    else
      { generation := max left.generation right.generation
        inheritedBases := reqBases
        adoptedMixins := unionDedup left.adoptedMixins right.adoptedMixins
        mergedPrototype := left.mergedPrototype }
  .ok (verdict, mergedState)

/-! ## Constructive Zero-SMT Kernel Soundness Theorems -/

private theorem mem_unionDedup_left (xs ys : List String) (x : String) (h : x ∈ xs) :
    x ∈ unionDedup xs ys := by
  unfold unionDedup
  induction ys generalizing xs with
  | nil => exact h
  | cons y tl ih =>
      simp only [List.foldl_cons]
      split
      · exact ih xs h
      · exact ih (xs ++ [y]) (List.mem_append_left [y] h)

private theorem mem_unionDedup_right (xs ys : List String) (y : String) (h : y ∈ ys) :
    y ∈ unionDedup xs ys := by
  unfold unionDedup
  induction ys generalizing xs with
  | nil => cases h
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      cases h with
      | head =>
          split
          · next hC =>
            have hIn : y ∈ xs := List.elem_iff.mp hC
            exact mem_unionDedup_left xs tl y hIn
          · exact mem_unionDedup_left (xs ++ [y]) tl y (List.mem_append_right xs (List.mem_singleton_self y))
      | tail _ hTail =>
          split
          · exact ih xs hTail
          · exact ih (xs ++ [hd]) hTail

/-- **Theorem 1 (No Capability Escape in Reconciliation)**: if ANY required
base-contract capability slot fails (`cap.admitted = false`), reconciliation
ALWAYS fails closed as `.rejectedCapabilityEscape`. -/
theorem classifyReconciliation_rejects_capability_escape
    (lb rb lm rm : List String) (lg rg : Nat)
    (cap : GateVerdict) (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hCap : cap.admitted = false) :
    let v := classifyReconciliation lb rb lm rm lg rg cap comp sound
    v.status = .rejectedCapabilityEscape ∧ v.isCommitted = false := by
  dsimp only [classifyReconciliation]
  simp only [hCap, Bool.not_false, ↓reduceIte,
             MixinReconciliationVerdict.isCommitted, MixinEvolutionStatus.isCommitted, and_self]

/-- **Theorem 2 (No Vacuous Merge Promotion)**: a non-admitted `SpecSoundness`
verdict ALWAYS blocks branch reconciliation commit. -/
theorem classifyReconciliation_rejects_vacuous_merge
    (lb rb lm rm : List String) (lg rg : Nat)
    (cap : GateVerdict) (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hCap : cap.admitted = true)
    (hBase : (droppedItems (unionDedup lb rb) comp.inheritedBases).isEmpty = true)
    (hMix : (droppedItems (unionDedup lm rm) comp.adoptedMixins).isEmpty = true)
    (hComp : comp.admitted = true)
    (hSound : sound.isAdmitted = false) :
    let v := classifyReconciliation lb rb lm rm lg rg cap comp sound
    v.status = .rejectedSpecSoundness ∧ v.isCommitted = false := by
  dsimp only [classifyReconciliation]
  simp only [hCap, hBase, hMix, hComp, hSound, Bool.not_true, Bool.not_false,
             Bool.false_eq_true, ↓reduceIte,
             MixinReconciliationVerdict.isCommitted, MixinEvolutionStatus.isCommitted, and_self]

/-- **Theorem 3 (Symmetric Preservation of BOTH Parallel Branches)**: every
`.committed` reconciliation provably satisfies the hard Base Contract AND
preserves EVERY base backbone and EVERY adopted mixin from BOTH `left` and
`right`, advancing `mergedGeneration = max leftGen rightGen + 1`. -/
theorem classifyReconciliation_preserves_both_branches
    (lb rb lm rm : List String) (lg rg : Nat)
    (cap : GateVerdict) (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hComm : (classifyReconciliation lb rb lm rm lg rg cap comp sound).status = .committed) :
    cap.admitted = true ∧
    (∀ b ∈ lb, comp.inheritedBases.contains b = true) ∧
    (∀ b ∈ rb, comp.inheritedBases.contains b = true) ∧
    (∀ m ∈ lm, comp.adoptedMixins.contains m = true) ∧
    (∀ m ∈ rm, comp.adoptedMixins.contains m = true) ∧
    comp.admitted = true ∧
    sound.isAdmitted = true ∧
    (classifyReconciliation lb rb lm rm lg rg cap comp sound).mergedGeneration = max lg rg + 1 := by
  dsimp only [classifyReconciliation] at hComm ⊢
  split at hComm
  · cases hComm
  · next hCap =>
    split at hComm
    · cases hComm
    · next hDropB =>
      split at hComm
      · cases hComm
      · next hDropM =>
        split at hComm
        · cases hComm
        · next hComp =>
          split at hComm
          · cases hComm
          · next hSound =>
            have hCapT : cap.admitted = true := by
              cases h : cap.admitted
              · exfalso; apply hCap; simp [h]
              · rfl
            have hCompT : comp.admitted = true := by
              cases h : comp.admitted
              · exfalso; apply hComp; simp [h]
              · rfl
            have hSoundT : sound.isAdmitted = true := by
              cases h : sound.isAdmitted
              · exfalso; apply hSound; simp [h]
              · rfl
            have hBNil : droppedItems (unionDedup lb rb) comp.inheritedBases = [] := by
              apply List.isEmpty_iff.mp
              cases hE : (droppedItems (unionDedup lb rb) comp.inheritedBases).isEmpty
              · exfalso; apply hDropB; simp [hE]
              · rfl
            have hMNil : droppedItems (unionDedup lm rm) comp.adoptedMixins = [] := by
              apply List.isEmpty_iff.mp
              cases hE : (droppedItems (unionDedup lm rm) comp.adoptedMixins).isEmpty
              · exfalso; apply hDropM; simp [hE]
              · rfl
            have hAllB : ∀ b ∈ unionDedup lb rb, comp.inheritedBases.contains b = true := by
              intro b hMem
              cases hC : comp.inheritedBases.contains b
              · exfalso
                have hIn : b ∈ droppedItems (unionDedup lb rb) comp.inheritedBases :=
                  List.mem_filter.mpr ⟨hMem, by rw [hC]; rfl⟩
                rw [hBNil] at hIn; cases hIn
              · rfl
            have hAllM : ∀ m ∈ unionDedup lm rm, comp.adoptedMixins.contains m = true := by
              intro m hMem
              cases hC : comp.adoptedMixins.contains m
              · exfalso
                have hIn : m ∈ droppedItems (unionDedup lm rm) comp.adoptedMixins :=
                  List.mem_filter.mpr ⟨hMem, by rw [hC]; rfl⟩
                rw [hMNil] at hIn; cases hIn
              · rfl
            refine ⟨hCapT,
              fun b hb => hAllB b (mem_unionDedup_left lb rb b hb),
              fun b hb => hAllB b (mem_unionDedup_right lb rb b hb),
              fun m hm => hAllM m (mem_unionDedup_left lm rm m hm),
              fun m hm => hAllM m (mem_unionDedup_right lm rm m hm),
              hCompT, hSoundT, ?_⟩
            simp [hCap, hDropB, hDropM, hComp, hSound, MixinEvolutionStatus.isCommitted]

end LeanPoo.Evolution
