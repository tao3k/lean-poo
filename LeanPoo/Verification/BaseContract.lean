-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.CapabilityGate
import LeanPoo.Verification.PrototypeMixin
import LeanPoo.Verification.SpecSoundness

/-!
  # Unified Hard Base Contract (`LeanPoo.Verification.BaseContract`)

  Single non-escapable Layer-1 verification contract unifying the three
  domain-agnostic soundness pillars inside `LeanPoo.Verification`:

  1. **Declarative Capability Anti-Escape (`CapabilityGate`)**:
     Every required reasoning/verification capability slot declared in the
     base contract's Layer-2 JSON extensions (e.g., external reasoning engines
     or bounded model checkers) MUST receive an explicit declarative decision;
     omissions, bare booleans, unmet obligations, and triggered escapes ALWAYS
     fail closed and emit structured Data JSON `CapabilityGuide`s.
  2. **Reusable Base Prototypes + Optional POO Mixins (`PrototypeMixin`)**:
     Composes project-determined base backbones (0, 1, or N), selective
     optional POO mixins with `reasoningPrompts` and Scheme-POO-style
     `requiredSlots`, and adaptive project specialization under C4
     non-weakening, emitting structured Data JSON `MixinReasoningGuide`s on
     any gap.
  3. **Constructive Non-Vacuity (`SpecSoundness`)**:
     Blocks vacuous universal proofs (`False -> Q`), rubber-stamp
     postconditions (`P -> True`), and compiled-host differential drift.

  Domain-agnostic by construction: ZERO hardcoded tool or domain names appear
  anywhere in this module. Immutable hard constraints live inside compiled Lean
  `self` (`BaseContractSelf`); downstream JSON prototypes may ONLY extend from
  Slot `k+1` onward and can NEVER override or weaken built-in Slots `1..k`.

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace LeanPoo.Verification

open Lean (Json)

def baseContractSchema : String := "leanpoo.base-contract-verdict.v1"

/-- Unified Layer-1 C4 floor prototype uniting all three hard verification
pillars. Layer-2 domain base contracts extend this floor monotonically. -/
def baseContractFloorPrototype : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[
        .str "enforceCapabilityAntiEscape",
        .str "enforceMixinComposition",
        .str "enforceNonVacuity",
        .str "forbidBareBooleanEscape" ]),
      ("$appendOnly", .arr #[
        .str "requiredCapabilitySlots",
        .str "activeInvariants" ]),
      ("$min", Json.mkObj
        [ ("minRationaleChars", .num 12),
          ("minPremiseWitnesses", .num 1),
          ("minMutantRefutations", .num 1) ]),
      ("enforceCapabilityAntiEscape", .bool true),
      ("enforceMixinComposition", .bool true),
      ("enforceNonVacuity", .bool true),
      ("forbidBareBooleanEscape", .bool true),
      ("minRationaleChars", .num 12),
      ("minPremiseWitnesses", .num 1),
      ("minMutantRefutations", .num 1),
      ("requiredCapabilitySlots", .arr #[]),
      ("activeInvariants", .arr #[
        .str "no-capability-escape",
        .str "no-mixin-slot-escape",
        .str "constructive-non-vacuity" ]) ]

inductive BaseContractStatus where
  | admitted
  | rejectedCapabilityEscape
  | rejectedMixinGaps
  | rejectedSpecSoundness
  deriving DecidableEq, Repr

def BaseContractStatus.tag : BaseContractStatus → String
  | .admitted => "admitted"
  | .rejectedCapabilityEscape => "rejected-capability-escape"
  | .rejectedMixinGaps => "rejected-mixin-gaps"
  | .rejectedSpecSoundness => "rejected-spec-soundness"

def BaseContractStatus.isAdmitted : BaseContractStatus → Bool
  | .admitted => true
  | _ => false

/-- Input proposal evaluated against the unified Hard Base Contract. -/
structure BaseContractProposal where
  projectId : String
  capabilityExtensions : List Json := []
  capabilityDecisions : Json := Json.mkObj []
  selectedBases : List String
  observedTriggers : List String
  verifiedTheorems : List String := []
  mixinDecisions : Json := Json.mkObj []
  specialization : Json := Json.mkObj []
  soundnessExtensions : List Json := []
  soundnessClaim : Json

/-- Structured verdict returned by `evaluateBaseContractE`, preserving all
three sub-verdicts and surfacing both `capabilityGuides` and `mixinGuides`
as pure Data JSON for progressive LLM/KONT self-correction. -/
structure BaseContractVerdict where
  projectId : String
  status : BaseContractStatus
  capabilityVerdict : GateVerdict
  compositionVerdict : MixinCompositionVerdict
  soundnessVerdict : SpecSoundnessVerdict
  capabilityGuides : List CapabilityGuide
  mixinGuides : List MixinReasoningGuide

def BaseContractVerdict.isAdmitted (v : BaseContractVerdict) : Bool :=
  v.status.isAdmitted

def BaseContractVerdict.toJson (v : BaseContractVerdict) : Json :=
  Json.mkObj
    [ ("schema", .str baseContractSchema),
      ("projectId", .str v.projectId),
      ("status", .str v.status.tag),
      ("admitted", .bool v.isAdmitted),
      ("capabilityGuides", .arr (v.capabilityGuides.map CapabilityGuide.toJson).toArray),
      ("mixinGuides", .arr (v.mixinGuides.map MixinReasoningGuide.toJson).toArray),
      ("capabilityVerdict", v.capabilityVerdict.toJson),
      ("compositionVerdict", v.compositionVerdict.toJson),
      ("soundnessVerdict", v.soundnessVerdict.toJson) ]

def extractCapabilityGuides (verdicts : List SlotVerdict) : List CapabilityGuide :=
  verdicts.filterMap fun v => v.guide?

def extractMixinGuides (verdicts : List MixinEvalVerdict) : List MixinReasoningGuide :=
  verdicts.filterMap fun v => v.guide?

/-- Pure classifier combining all three non-escapable base-contract pillars.
Capability anti-escape is checked FIRST so an LLM can never silently omit or
bypass a mandatory capability slot even if mixins and soundness pass. -/
def classifyBaseContract
    (cap : GateVerdict)
    (comp : MixinCompositionVerdict)
    (sound : SpecSoundnessVerdict) : BaseContractVerdict :=
  let capGuides := extractCapabilityGuides cap.verdicts
  let mixGuides := extractMixinGuides comp.mixinVerdicts
  let status : BaseContractStatus :=
    if !cap.admitted then .rejectedCapabilityEscape
    else if !comp.admitted then .rejectedMixinGaps
    else if !sound.isAdmitted then .rejectedSpecSoundness
    else .admitted
  { projectId := comp.projectId
    status := status
    capabilityVerdict := cap
    compositionVerdict := comp
    soundnessVerdict := sound
    capabilityGuides := capGuides
    mixinGuides := mixGuides }

/-- End-to-end atomic evaluator for the unified Hard Base Contract:
1. Evaluates all required capability slots via `evaluateCapabilityGateE`
   (failing closed on bare booleans, omissions, unmet obligations, or
   triggered escape attempts).
2. Composes project-determined base prototypes + optional POO mixins +
   adaptive specialization via `composeAndEvaluateMixinsE`.
3. Evaluates constructive non-vacuity via `evaluateSpecSoundnessE`.
4. Classifies all three pillars atomically via `classifyBaseContract`. -/
def evaluateBaseContractE
    (baseCatalog : List BasePrototypeSpec)
    (mixinCatalog : List MixinSlotSpec)
    (proposal : BaseContractProposal)
    (ctx : String := "base-contract") :
    Except String BaseContractVerdict := do
  let cap ← evaluateCapabilityGateE
    proposal.capabilityExtensions
    proposal.observedTriggers
    proposal.verifiedTheorems
    proposal.capabilityDecisions
    s!"{ctx}.capability"
  let comp ← composeAndEvaluateMixinsE
    proposal.projectId
    baseCatalog
    mixinCatalog
    proposal.selectedBases
    proposal.observedTriggers
    proposal.verifiedTheorems
    proposal.mixinDecisions
    proposal.specialization
    s!"{ctx}.mixin"
  let sound ← evaluateSpecSoundnessE
    proposal.soundnessExtensions
    proposal.soundnessClaim
    s!"{ctx}.soundness"
  .ok (classifyBaseContract cap comp sound)

/-! ## Constructive Zero-SMT Kernel Soundness Theorems -/

/-- **Theorem 1 (No Capability Escape)**: whenever ANY required capability slot
fails `CapabilityGate` (`cap.admitted = false`), `classifyBaseContract` ALWAYS
fails closed as `.rejectedCapabilityEscape`, regardless of mixin or soundness
results. -/
theorem classifyBaseContract_rejects_capability_escape
    (cap : GateVerdict) (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hCap : cap.admitted = false) :
    let v := classifyBaseContract cap comp sound
    v.status = .rejectedCapabilityEscape ∧ v.isAdmitted = false := by
  dsimp only [classifyBaseContract]
  simp only [hCap, Bool.not_false, ↓reduceIte,
             BaseContractVerdict.isAdmitted, BaseContractStatus.isAdmitted, and_self]

/-- **Theorem 2 (No Mixin Slot Escape)**: when capabilities pass but ANY mixin
has unbound slots or a triggered escape (`comp.admitted = false`),
`classifyBaseContract` ALWAYS fails closed as `.rejectedMixinGaps`. -/
theorem classifyBaseContract_rejects_mixin_gaps
    (cap : GateVerdict) (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hCap : cap.admitted = true) (hComp : comp.admitted = false) :
    let v := classifyBaseContract cap comp sound
    v.status = .rejectedMixinGaps ∧ v.isAdmitted = false := by
  dsimp only [classifyBaseContract]
  simp only [hCap, hComp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
             BaseContractVerdict.isAdmitted, BaseContractStatus.isAdmitted, and_self]

/-- **Theorem 3 (No Vacuous Proof Admission)**: when capabilities and mixins
pass but `SpecSoundness` detects vacuity or host drift (`sound.isAdmitted = false`),
`classifyBaseContract` ALWAYS fails closed as `.rejectedSpecSoundness`. -/
theorem classifyBaseContract_rejects_spec_soundness
    (cap : GateVerdict) (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hCap : cap.admitted = true) (hComp : comp.admitted = true)
    (hSound : sound.isAdmitted = false) :
    let v := classifyBaseContract cap comp sound
    v.status = .rejectedSpecSoundness ∧ v.isAdmitted = false := by
  dsimp only [classifyBaseContract]
  simp only [hCap, hComp, hSound, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
             BaseContractVerdict.isAdmitted, BaseContractStatus.isAdmitted, and_self]

/-- **Theorem 4 (Unified Base-Contract Soundness)**: `status = .admitted` iff
ALL THREE hard pillars (`cap.admitted`, `comp.admitted`, `sound.isAdmitted`)
hold simultaneously. -/
theorem classifyBaseContract_admitted_sound
    (cap : GateVerdict) (comp : MixinCompositionVerdict) (sound : SpecSoundnessVerdict)
    (hAdm : (classifyBaseContract cap comp sound).status = .admitted) :
    cap.admitted = true ∧ comp.admitted = true ∧ sound.isAdmitted = true := by
  dsimp only [classifyBaseContract] at hAdm
  split at hAdm
  · cases hAdm
  · next hCap =>
    split at hAdm
    · cases hAdm
    · next hComp =>
      split at hAdm
      · cases hAdm
      · next hSound =>
        refine ⟨?_, ?_, ?_⟩
        · cases h : cap.admitted
          · exfalso; apply hCap; simp [h]
          · rfl
        · cases h : comp.admitted
          · exfalso; apply hComp; simp [h]
          · rfl
        · cases h : sound.isAdmitted
          · exfalso; apply hSound; simp [h]
          · rfl

/-! ## Immutable Lean `self` Anchor & Anti-Override Guard (Slot `k+1+` Only) -/

/-- Immutable Lean `self` root object anchoring built-in hard capability slots
(Slots `1..k`), built-in sealed base backbones, and built-in soundness floors
inside compiled Lean. Downstream user/LLM JSON prototypes may ONLY extend from
Slot `k+1` onward and can NEVER override or weaken built-in slots. -/
structure BaseContractSelf where
  builtInCapabilitySlots : List String
  builtInCapabilityExtensions : List Json
  builtInBases : List BasePrototypeSpec
  builtInSoundnessExtensions : List Json := []

/-- Pure boolean check detecting whether a downstream JSON extension attempts
to redefine ANY immutable built-in capability slot inside `slotSpecs`. -/
def hasBuiltInSlotOverride (builtInSlots : List String) (ext : Json) : Bool :=
  match ext.getObjVal? "slotSpecs" with
  | .ok (.obj m) => builtInSlots.any fun s => (m.get? s).isSome
  | _ => false

/-- Fail-closed guard rejecting any downstream JSON extension attempting to
override or weaken an immutable built-in capability slot (`1..k`) anchored in
Lean `self`. -/
def guardBuiltInCapabilitySlotsE
    (builtInSlots : List String) (ext : Json)
    (ctx : String := "base-contract-self") : Except String Unit :=
  if hasBuiltInSlotOverride builtInSlots ext then
    .error s!"{ctx}: downstream JSON cannot override immutable built-in capability slot in Lean self"
  else
    .ok ()

/-- Evaluate a downstream user/LLM proposal strictly ON TOP OF an immutable
Lean `BaseContractSelf`:
1. Rejects any downstream JSON extension attempting to override built-in
   Slots `1..k`.
2. Anchors `self.builtInCapabilityExtensions`, `self.builtInBases`, and
   `self.builtInSoundnessExtensions` FIRST so downstream JSON can ONLY extend
   monotonically from Slot `k+1` onward. -/
def BaseContractSelf.evaluateDownstreamE
    (self : BaseContractSelf)
    (extraCapabilityExtensions : List Json)
    (mixinCatalog : List MixinSlotSpec)
    (proposal : BaseContractProposal)
    (ctx : String := "base-contract-self") : Except String BaseContractVerdict := do
  for ext in extraCapabilityExtensions do
    guardBuiltInCapabilitySlotsE self.builtInCapabilitySlots ext s!"{ctx}.ext"
  for ext in proposal.capabilityExtensions do
    guardBuiltInCapabilitySlotsE self.builtInCapabilitySlots ext s!"{ctx}.proposal"
  let anchored : BaseContractProposal :=
    { proposal with
      capabilityExtensions :=
        self.builtInCapabilityExtensions ++ extraCapabilityExtensions ++ proposal.capabilityExtensions
      soundnessExtensions :=
        self.builtInSoundnessExtensions ++ proposal.soundnessExtensions }
  evaluateBaseContractE self.builtInBases mixinCatalog anchored ctx

/-- **Theorem 5 (Immutable Lean `self` Slot Anti-Override)**: whenever a
downstream JSON extension attempts to redefine any built-in slot anchored in
Lean `self` (`hasBuiltInSlotOverride builtInSlots ext = true`),
`guardBuiltInCapabilitySlotsE` ALWAYS fails closed. -/
theorem guardBuiltInCapabilitySlots_rejects_override
    (builtInSlots : List String) (ext : Json) (ctx : String)
    (hOver : hasBuiltInSlotOverride builtInSlots ext = true) :
    (guardBuiltInCapabilitySlotsE builtInSlots ext ctx).isOk = false := by
  simp [guardBuiltInCapabilitySlotsE, hOver, Except.isOk, Except.toBool]

end LeanPoo.Verification
