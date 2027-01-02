-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.JsonProto

/-!
  # Declarative POO Mixin Composition & Functional Slot-Guided Reasoning
    (`LeanPoo.Verification.PrototypeMixin`)

  Implements project-determined Reusable Base Prototype + Adaptive Project
  Specialization composition in a 100% domain-agnostic Lean 4 kernel module:

  1. **Base Backbones (project-determined shared invariants)**:
     Reusable, language-agnostic architectural base prototypes sealed via C4
     (`$sealed`, `$min`, `$appendOnly`). A downstream project may inherit zero,
     one, or multiple backbones via POO composition (`selectedBases`) according
     to its actual architecture — never a hardcoded reuse ratio.
  2. **Declarative Optional POO Mixins (functional slots + reasoning prompts)**:
     Each optional mathematical/verification mixin carries a rich semantic
     `description`, explicit `reasoningPrompts` that force deep LLM reasoning
     (preventing superficial translation or boilerplate), `mandatoryTriggers`,
     `requiredSlots` (Scheme-POO-style slots that MUST be bound when adopted),
     and a `guideTemplate` emitted whenever slots or reasoning are incomplete.
  3. **Project Specialization (adaptive custom POO extension)**:
     Merged monotonically on top of the immutable `baseMixinCompositionFloor`,
     inherited Base Backbones, and Adopted Mixins via C4 `jsonCheckedMergeE` —
     free to add custom project slots, invariants, and scales, while provably
     unable to weaken any inherited `$sealed` invariant or `$min` floor.
  4. **Anti-Boilerplate & Anti-Escape Equilibrium**:
     - Projects are NEVER forced to adopt irrelevant mixins globally: an
       untriggered mixin may be `.deferred` cleanly with structured reasoning.
     - Triggered mixins CANNOT be silently skipped or dismissed with bare
       booleans, and adopted mixins CANNOT leave required POO slots unbound.
     - Every rejection emits a deterministic `MixinReasoningGuide` feeding
       directly into external reasoning-evolution loops.

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace LeanPoo.Verification

open Lean (Json)

def mixinCompositionSchema : String := "leanpoo.mixin-composition-verdict.v1"

/-! ## 1. Layer 1: Universal C4 Floor for POO Mixin Composition -/

/-- Minimal universal C4 floor governing every composed prototype chain
(`self [bases..., adoptedMixins..., specialization]`). Prescribes ZERO
hardcoded domain checks — enforces only C4 monotonicity, declarative slot
honesty, and minimum reasoning depth. -/
def baseMixinCompositionFloor : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[
        .str "requireNonWeakeningComposition",
        .str "forbidBareBooleanMixinDecision",
        .str "requireBoundMixinSlots",
        .str "emitReasoningGuideOnGap" ]),
      ("$appendOnly", .arr #[
        .str "inheritedBases",
        .str "adoptedMixins",
        .str "activeInvariants" ]),
      ("$min", Json.mkObj [("minReasoningChars", .num 16)]),
      ("requireNonWeakeningComposition", .bool true),
      ("forbidBareBooleanMixinDecision", .bool true),
      ("requireBoundMixinSlots", .bool true),
      ("emitReasoningGuideOnGap", .bool true),
      ("minReasoningChars", .num 16),
      ("inheritedBases", .arr #[]),
      ("adoptedMixins", .arr #[]),
      ("activeInvariants", .arr #[]) ]

/-! ## 2. Declarative Base Backbone & Optional Mixin Specifications -/

/-- Reusable language-agnostic domain base backbone prototype (immutable Lean
base in Layer-2 `self`, or supplied via catalog over FFI; zero domain names
hardcoded in `LeanPoo`). -/
structure BasePrototypeSpec where
  baseId : String
  description : String
  prototype : Json

/-- Declarative optional POO mixin specification whose `description` and
`reasoningPrompts` guide LLMs and reasoning engines into deep analysis before
adopting or deferring the mixin. -/
structure MixinSlotSpec where
  mixinId : String
  description : String
  whenToAdopt : String
  reasoningPrompts : List String
  mandatoryTriggers : List String
  requiredSlots : List String
  prototype : Json
  guideTemplate : Json

/-- Closed functional decision for an optional POO mixin: bare booleans are
unrepresentable by construction. -/
inductive MixinDecision where
  | adopted
      (reasoning : String)
      (boundSlots : List (String × String))
      (specializationNotes : String)
  | deferred
      (reasoning : String)
      (inapplicabilityBasis : String)
      (overrideTheoremRef? : Option String := none)
  deriving DecidableEq, Repr

/-- Progressive-disclosure reasoning guide emitted when an optional mixin is
omitted under trigger, prematurely deferred, or adopted with unbound POO slots
or shallow reasoning. Feeds directly into `Evolution` / reasoning loops. -/
structure MixinReasoningGuide where
  mixinId : String
  description : String
  whenToAdopt : String
  reasoningPrompts : List String
  missingSlots : List String
  guideTemplate : Json

def MixinReasoningGuide.toJson (g : MixinReasoningGuide) : Json :=
  Json.mkObj
    [ ("mixinId", .str g.mixinId),
      ("description", .str g.description),
      ("whenToAdopt", .str g.whenToAdopt),
      ("reasoningPrompts", .arr (g.reasoningPrompts.map Json.str).toArray),
      ("missingSlots", .arr (g.missingSlots.map Json.str).toArray),
      ("guideTemplate", g.guideTemplate) ]

inductive MixinDecisionStatus where
  | admittedAdopted
  | admittedDeferred
  | rejectedOmittedTriggered
  | rejectedShallowReasoning
  | rejectedTriggerEscape
  | rejectedUnboundSlots
  deriving DecidableEq, Repr

def MixinDecisionStatus.tag : MixinDecisionStatus → String
  | .admittedAdopted => "admitted-adopted"
  | .admittedDeferred => "admitted-deferred"
  | .rejectedOmittedTriggered => "rejected-omitted-triggered"
  | .rejectedShallowReasoning => "rejected-shallow-reasoning"
  | .rejectedTriggerEscape => "rejected-trigger-escape"
  | .rejectedUnboundSlots => "rejected-unbound-slots"

def MixinDecisionStatus.isAdmitted : MixinDecisionStatus → Bool
  | .admittedAdopted => true
  | .admittedDeferred => true
  | _ => false

structure MixinEvalVerdict where
  mixinId : String
  status : MixinDecisionStatus
  triggeredBy : List String
  missingSlots : List String
  guide? : Option MixinReasoningGuide

def MixinEvalVerdict.isAdmitted (v : MixinEvalVerdict) : Bool :=
  v.status.isAdmitted

def MixinEvalVerdict.toJson (v : MixinEvalVerdict) : Json :=
  Json.mkObj
    [ ("mixinId", .str v.mixinId),
      ("status", .str v.status.tag),
      ("admitted", .bool v.isAdmitted),
      ("triggeredBy", .arr (v.triggeredBy.map Json.str).toArray),
      ("missingSlots", .arr (v.missingSlots.map Json.str).toArray),
      ("guide", match v.guide? with | some g => g.toJson | none => .null) ]

structure MixinCompositionVerdict where
  projectId : String
  admitted : Bool
  inheritedBases : List String
  adoptedMixins : List String
  deferredMixins : List String
  mixinVerdicts : List MixinEvalVerdict
  mergedPrototype : Json

def MixinCompositionVerdict.toJson (v : MixinCompositionVerdict) : Json :=
  Json.mkObj
    [ ("schema", .str mixinCompositionSchema),
      ("projectId", .str v.projectId),
      ("admitted", .bool v.admitted),
      ("inheritedBases", .arr (v.inheritedBases.map Json.str).toArray),
      ("adoptedMixins", .arr (v.adoptedMixins.map Json.str).toArray),
      ("deferredMixins", .arr (v.deferredMixins.map Json.str).toArray),
      ("mixinVerdicts", .arr (v.mixinVerdicts.map MixinEvalVerdict.toJson).toArray),
      ("mergedPrototype", v.mergedPrototype) ]

/-! ## 3. Pure Functional Mixin Evaluator & Reasoning Guide Emitter -/

def mixinTrimLen (s : String) : Nat :=
  s.trimAscii.toString.length

def mkMixinReasoningGuide (spec : MixinSlotSpec) (missing : List String) :
    MixinReasoningGuide :=
  { mixinId := spec.mixinId
    description := spec.description
    whenToAdopt := spec.whenToAdopt
    reasoningPrompts := spec.reasoningPrompts
    missingSlots := missing
    guideTemplate := spec.guideTemplate }

def mixinActiveTriggers (spec : MixinSlotSpec) (observedTriggers : List String) :
    List String :=
  spec.mandatoryTriggers.filter fun t => observedTriggers.contains t

def unboundSlotsOf (spec : MixinSlotSpec) (boundSlots : List (String × String)) :
    List String :=
  spec.requiredSlots.filter fun slot =>
    !(boundSlots.any fun kv => kv.1 == slot && mixinTrimLen kv.2 > 0)

def deferralOverridesTrigger (verifiedTheorems : List String)
    (overrideRef? : Option String) : Bool :=
  match overrideRef? with
  | some ref => verifiedTheorems.contains ref
  | none => false

/-- Evaluate one optional POO mixin declaratively:
- Untriggered omitted mixin -> cleanly `.admittedDeferred` (zero boilerplate!).
- Triggered omitted mixin -> fails closed `.rejectedOmittedTriggered` + Guide.
- `.deferred` with shallow reasoning -> `.rejectedShallowReasoning` + Guide.
- `.deferred` under active trigger without verified theorem override ->
  `.rejectedTriggerEscape` + Guide.
- `.adopted` with shallow reasoning -> `.rejectedShallowReasoning` + Guide.
- `.adopted` with missing/empty POO slots -> `.rejectedUnboundSlots` + Guide.
- `.adopted` with deep reasoning and all POO slots bound -> `.admittedAdopted`. -/
def evaluateMixinDecision (minReasoningChars : Nat)
    (spec : MixinSlotSpec)
    (observedTriggers : List String)
    (verifiedTheorems : List String)
    (decision? : Option MixinDecision) : MixinEvalVerdict :=
  let fired := mixinActiveTriggers spec observedTriggers
  match decision? with
  | none =>
      if !fired.isEmpty then
        { mixinId := spec.mixinId
          status := .rejectedOmittedTriggered
          triggeredBy := fired
          missingSlots := spec.requiredSlots
          guide? := some (mkMixinReasoningGuide spec spec.requiredSlots) }
      else
        { mixinId := spec.mixinId
          status := .admittedDeferred
          triggeredBy := []
          missingSlots := []
          guide? := none }
  | some (.deferred rat basis ov?) =>
      if mixinTrimLen rat < minReasoningChars || mixinTrimLen basis < minReasoningChars then
        { mixinId := spec.mixinId
          status := .rejectedShallowReasoning
          triggeredBy := fired
          missingSlots := []
          guide? := some (mkMixinReasoningGuide spec spec.requiredSlots) }
      else if !fired.isEmpty && !deferralOverridesTrigger verifiedTheorems ov? then
        { mixinId := spec.mixinId
          status := .rejectedTriggerEscape
          triggeredBy := fired
          missingSlots := spec.requiredSlots
          guide? := some (mkMixinReasoningGuide spec spec.requiredSlots) }
      else
        { mixinId := spec.mixinId
          status := .admittedDeferred
          triggeredBy := fired
          missingSlots := []
          guide? := none }
  | some (.adopted rat boundSlots _) =>
      let missing := unboundSlotsOf spec boundSlots
      if mixinTrimLen rat < minReasoningChars then
        { mixinId := spec.mixinId
          status := .rejectedShallowReasoning
          triggeredBy := fired
          missingSlots := missing
          guide? := some (mkMixinReasoningGuide spec missing) }
      else if !missing.isEmpty then
        { mixinId := spec.mixinId
          status := .rejectedUnboundSlots
          triggeredBy := fired
          missingSlots := missing
          guide? := some (mkMixinReasoningGuide spec missing) }
      else
        { mixinId := spec.mixinId
          status := .admittedAdopted
          triggeredBy := fired
          missingSlots := []
          guide? := none }

/-! ## 4. Fail-Closed JSON Decoders & C4 Multi-Inheritance Composition -/

private def pmReqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjValAs? String k with
  | .ok s => .ok s
  | .error e => .error s!"{ctx}: missing or non-string field '{k}': {e}"

private def pmOptStrListE (j : Json) (k ctx : String) : Except String (List String) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"{ctx}: field '{k}' must be string array: {e}"

def decodeBasePrototypeSpecE (j : Json) (ctx : String) :
    Except String BasePrototypeSpec := do
  let baseId ← pmReqStrE j "baseId" ctx
  let description ← pmReqStrE j "description" ctx
  let proto ←
    match j.getObjVal? "prototype" with
    | .ok p => .ok p
    | .error _ => .error s!"{ctx}: base prototype '{baseId}' missing 'prototype' object"
  .ok { baseId, description, prototype := proto }

def decodeMixinSlotSpecE (j : Json) (ctx : String) :
    Except String MixinSlotSpec := do
  let mixinId ← pmReqStrE j "mixinId" ctx
  let description ← pmReqStrE j "description" ctx
  let whenToAdopt ← pmReqStrE j "whenToAdopt" ctx
  let reasoningPrompts ← pmOptStrListE j "reasoningPrompts" ctx
  let mandatoryTriggers ← pmOptStrListE j "mandatoryTriggers" ctx
  let requiredSlots ← pmOptStrListE j "requiredSlots" ctx
  let guideTemplate ←
    match j.getObjVal? "guideTemplate" with
    | .ok g@(.obj _) => .ok g
    | .ok _ => .error s!"{ctx}: 'guideTemplate' must be a structured JSON object (no escaped JSON strings)"
    | .error _ => .error s!"{ctx}: missing required 'guideTemplate' JSON object"
  let proto :=
    match j.getObjVal? "prototype" with
    | .ok p => p
    | .error _ => Json.mkObj []
  .ok { mixinId, description, whenToAdopt, reasoningPrompts,
        mandatoryTriggers, requiredSlots, prototype := proto, guideTemplate }

/-- Strictly decode a `MixinDecision` from JSON, failing closed on bare
booleans (`true`/`false`). -/
def decodeMixinDecisionE (j : Json) (ctx : String) :
    Except String MixinDecision :=
  match j with
  | .bool b =>
      .error s!"{ctx}: bare boolean ({b}) is forbidden for mixin decision; declare mode 'adopted' or 'deferred' with reasoning"
  | .obj _ => do
      let mode ← pmReqStrE j "mode" ctx
      let reasoning ← pmReqStrE j "reasoning" ctx
      match mode with
      | "adopted" =>
          let notes := (j.getObjValAs? String "specializationNotes").toOption.getD ""
          let boundSlots ←
            match j.getObjVal? "boundSlots" with
            | .error _ => .ok []
            | .ok (.obj m) =>
                m.toList.mapM fun (k, v) =>
                  match v.getStr? with
                  | .ok sv => .ok (k, sv)
                  | .error _ => .ok (k, v.compress)
            | .ok _ => .error s!"{ctx}: 'boundSlots' must be a JSON object"
          .ok (.adopted reasoning boundSlots notes)
      | "deferred" =>
          let basis ← pmReqStrE j "inapplicabilityBasis" ctx
          let ov? := (j.getObjValAs? String "overrideTheoremRef").toOption
          .ok (.deferred reasoning basis ov?)
      | other => .error s!"{ctx}: invalid mixin mode '{other}' (expected 'adopted' or 'deferred')"
  | _ => .error s!"{ctx}: mixin decision must be a JSON object"

/-- End-to-end POO Base-Backbone + Declarative Optional Mixins + Project
Specialization composer:
1. Starts from immutable `baseMixinCompositionFloor` and composes all requested
   `selectedBases` (0, 1, or N — project-determined, never a hardcoded ratio)
   via C4 `jsonCheckedMergeE` (rejecting unknown bases or C4 conflicts).
2. Evaluates every registered optional mixin against `observedTriggers`,
   `verifiedTheorems`, and `mixinDecisionsJson` (rejecting bare booleans).
3. Merges every `.admittedAdopted` mixin's C4 prototype into the chain.
4. Merges the project's adaptive `specializationOverlay` on top via C4
   `jsonCheckedMergeE` (failing closed if specialization weakens ANY inherited
   `$sealed` or `$min` guarantee from the base floor, backbones, or mixins). -/
def composeAndEvaluateMixinsE
    (projectId : String)
    (baseCatalog : List BasePrototypeSpec)
    (mixinCatalog : List MixinSlotSpec)
    (selectedBases : List String)
    (observedTriggers : List String)
    (verifiedTheorems : List String)
    (mixinDecisionsJson : Json)
    (specializationOverlay : Json)
    (ctx : String := "mixin-composition") :
    Except String MixinCompositionVerdict := do
  let mut acc := baseMixinCompositionFloor
  -- 1. Compose project-determined inherited base backbones (0, 1, or N)
  for bId in selectedBases do
    match baseCatalog.find? (fun b => b.baseId == bId) with
    | none => .error s!"{ctx}: unknown base backbone '{bId}'"
    | some bSpec =>
        acc ← jsonCheckedMergeE acc bSpec.prototype s!"{ctx}.base.{bId}"
        acc ← jsonCheckedMergeE acc (Json.mkObj [("inheritedBases+", .arr #[.str bId])]) s!"{ctx}.baseTag.{bId}"
  let minChars := (acc.getObjValAs? Nat "minReasoningChars").toOption.getD 16
  -- 2. Evaluate all optional POO mixins
  let mut verdicts : List MixinEvalVerdict := []
  let mut adopted : List String := []
  let mut deferred : List String := []
  for mSpec in mixinCatalog do
    let dec? ←
      match mixinDecisionsJson.getObjVal? mSpec.mixinId with
      | .error _ => .ok none
      | .ok dj =>
          let d ← decodeMixinDecisionE dj s!"{ctx}.mixin.{mSpec.mixinId}"
          .ok (some d)
    let v := evaluateMixinDecision minChars mSpec observedTriggers verifiedTheorems dec?
    verdicts := verdicts ++ [v]
    match v.status with
    | .admittedAdopted =>
        adopted := adopted ++ [mSpec.mixinId]
        acc ← jsonCheckedMergeE acc mSpec.prototype s!"{ctx}.mixin.{mSpec.mixinId}"
        acc ← jsonCheckedMergeE acc (Json.mkObj [("adoptedMixins+", .arr #[.str mSpec.mixinId])]) s!"{ctx}.mixinTag.{mSpec.mixinId}"
    | .admittedDeferred =>
        deferred := deferred ++ [mSpec.mixinId]
    | _ => pure ()
  -- 3. Compose project-adaptive specialization overlay under C4 non-weakening
  acc ← jsonCheckedMergeE acc specializationOverlay s!"{ctx}.specialization"
  let allOk := verdicts.all MixinEvalVerdict.isAdmitted
  .ok { projectId := projectId
        admitted := allOk
        inheritedBases := selectedBases
        adoptedMixins := adopted
        deferredMixins := deferred
        mixinVerdicts := verdicts
        mergedPrototype := acc }

/-! ## 5. Constructive Kernel Soundness Theorems -/

/-- **Theorem 1 (Zero Boilerplate for Untriggered Optional Mixins)**: an
optional mixin whose triggers are NOT present in the project may be omitted
cleanly as `.admittedDeferred` with `guide? = none`. -/
theorem evaluateMixinDecision_untriggered_omitted_admitted
    (minChars : Nat) (spec : MixinSlotSpec) (obs ver : List String)
    (hNoTrig : (mixinActiveTriggers spec obs).isEmpty = true) :
    let v := evaluateMixinDecision minChars spec obs ver none
    v.status = .admittedDeferred ∧ v.isAdmitted = true ∧ v.guide? = none := by
  dsimp only [evaluateMixinDecision]
  simp only [hNoTrig, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             MixinEvalVerdict.isAdmitted, MixinDecisionStatus.isAdmitted, and_self]

/-- **Theorem 2 (No Silent Omission Under Objective Trigger)**: whenever an
optional mixin's structural trigger fires, omitting it ALWAYS fails closed and
emits a deterministic `MixinReasoningGuide`. -/
theorem evaluateMixinDecision_triggered_omitted_rejected_with_guide
    (minChars : Nat) (spec : MixinSlotSpec) (obs ver : List String)
    (hTrig : (mixinActiveTriggers spec obs).isEmpty = false) :
    let v := evaluateMixinDecision minChars spec obs ver none
    v.status = .rejectedOmittedTriggered ∧ v.isAdmitted = false ∧ v.guide?.isSome = true := by
  dsimp only [evaluateMixinDecision]
  simp only [hTrig, Bool.not_false, ↓reduceIte,
             MixinEvalVerdict.isAdmitted, MixinDecisionStatus.isAdmitted, Option.isSome_some, and_self]

/-- **Theorem 3 (No Trigger Escape via Shallow Deferral)**: deferring a
triggered mixin without a verified kernel theorem override ALWAYS fails closed
and emits `MixinReasoningGuide`. -/
theorem evaluateMixinDecision_trigger_escape_rejected
    (minChars : Nat) (spec : MixinSlotSpec) (obs ver : List String)
    (rat basis : String) (ov? : Option String)
    (hRat : ¬ (mixinTrimLen rat < minChars))
    (hBas : ¬ (mixinTrimLen basis < minChars))
    (hTrig : (mixinActiveTriggers spec obs).isEmpty = false)
    (hNoOv : deferralOverridesTrigger ver ov? = false) :
    let v := evaluateMixinDecision minChars spec obs ver (some (.deferred rat basis ov?))
    v.status = .rejectedTriggerEscape ∧ v.isAdmitted = false ∧ v.guide?.isSome = true := by
  dsimp only [evaluateMixinDecision]
  have hCond1 : (decide (mixinTrimLen rat < minChars) || decide (mixinTrimLen basis < minChars)) = false := by
    simp [hRat, hBas]
  simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hTrig, Bool.not_false, hNoOv,
             Bool.and_self, MixinEvalVerdict.isAdmitted, MixinDecisionStatus.isAdmitted,
             Option.isSome_some, and_self]

/-- **Theorem 4 (Adopted Mixins Require All POO Slots Bound)**: adopting a
mixin while leaving ANY required POO slot unbound ALWAYS fails closed as
`.rejectedUnboundSlots` and emits a deterministic `MixinReasoningGuide`. -/
theorem evaluateMixinDecision_adopted_unbound_slots_rejected_with_guide
    (minChars : Nat) (spec : MixinSlotSpec) (obs ver : List String)
    (rat notes : String) (bound : List (String × String))
    (hRat : ¬ (mixinTrimLen rat < minChars))
    (hMiss : (unboundSlotsOf spec bound).isEmpty = false) :
    let v := evaluateMixinDecision minChars spec obs ver (some (.adopted rat bound notes))
    v.status = .rejectedUnboundSlots ∧ v.isAdmitted = false ∧ v.guide?.isSome = true := by
  dsimp only [evaluateMixinDecision]
  simp only [hRat, ↓reduceIte, hMiss, Bool.not_false,
             MixinEvalVerdict.isAdmitted, MixinDecisionStatus.isAdmitted, Option.isSome_some, and_self]

/-- **Theorem 5 (Admitted-Adopted Completeness)**: whenever
`evaluateMixinDecision` returns `.admittedAdopted`, reasoning depth satisfies
`minChars` AND every required POO slot in `spec.requiredSlots` has a non-empty
binding in `bound`. -/
theorem evaluateMixinDecision_admitted_adopted_sound
    (minChars : Nat) (spec : MixinSlotSpec) (obs ver : List String)
    (rat notes : String) (bound : List (String × String))
    (hAdm : (evaluateMixinDecision minChars spec obs ver (some (.adopted rat bound notes))).status = .admittedAdopted) :
    minChars ≤ mixinTrimLen rat ∧
    ∀ slot ∈ spec.requiredSlots,
      bound.any (fun kv => kv.1 == slot && mixinTrimLen kv.2 > 0) = true := by
  dsimp only [evaluateMixinDecision] at hAdm
  split at hAdm
  · cases hAdm
  · next hRat =>
    split at hAdm
    · cases hAdm
    · next hNoMiss =>
      refine ⟨Nat.le_of_not_lt hRat, ?_⟩
      intro slot hMem
      have hEmpty : (unboundSlotsOf spec bound).isEmpty = true := by
        cases hE : (unboundSlotsOf spec bound).isEmpty
        · exfalso; apply hNoMiss; simp [hE]
        · rfl
      have hNil : unboundSlotsOf spec bound = [] := List.isEmpty_iff.mp hEmpty
      cases hAny : bound.any (fun kv => kv.1 == slot && mixinTrimLen kv.2 > 0)
      · exfalso
        have hIn : slot ∈ unboundSlotsOf spec bound := by
          unfold unboundSlotsOf
          exact List.mem_filter.mpr ⟨hMem, by rw [hAny]; rfl⟩
        rw [hNil] at hIn
        cases hIn
      · rfl

/-- **Theorem 6 (Bare Boolean Rejection)**: `decodeMixinDecisionE` rejects
every bare JSON boolean fail-closed. -/
theorem decodeMixinDecisionE_rejects_bare_bool (b : Bool) (ctx : String) :
    (decodeMixinDecisionE (.bool b) ctx).isOk = false := by
  rfl

end LeanPoo.Verification
