-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.JsonProto

/-!
  # Declarative, Functional Capability Gate (`LeanPoo.Verification.CapabilityGate`)

  Three-layer prototype-oriented architecture preventing LLM interface amnesia,
  vacuous boolean opt-out ("escape"), and hollow opt-in:

  1. **Base & Hard Constraints (Lean 4 kernel)**:
     `baseCapabilityGatePrototype` seals the core anti-escape invariants via C4
     (`$sealed`, `$appendOnly`, `$min`): explicit decision required, bare
     booleans forbidden, objective structural triggers enforced, and concise
     usage guides emitted whenever a hard obligation is unmet.
  2. **Scenario Extension Layer (JSON Prototype)**:
     Humans and LLMs monotonically extend `baseCapabilityGatePrototype` via
     `extendCapabilityGatePrototypeE` (C4 `jsonCheckedMergeE`), registering
     arbitrary scenario-specific capability slots (external reasoning engines,
     bounded model checkers, host oracles, etc.) with ZERO hardcoded domain or
     tool names inside `LeanPoo`.
  3. **Dependent Hard-Constraint Evaluation & Progressive-Disclosure Guide**:
     Enabling a slot immediately activates all `requiredObligations` and emits
     a deterministic, concise `CapabilityGuide` on any missing binding;
     disabling a slot requires BOTH a non-trivial rationale AND a structured
     `InapplicabilityBasis`, and fails closed whenever an objective structural
     trigger is present (unless superseded by a verified kernel theorem).

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace LeanPoo.Verification

open Lean (Json)

def capabilityGateSchema : String := "leanpoo.capability-gate-verdict.v1"

/-! ## 1. Layer 1 & 3: Base Hard-Constraint Prototype (C4-Sealed in Lean) -/

/-- Immutable Lean base prototype defining non-bypassable anti-escape and
hard-constraint contracts. Layer-2 JSON prototype extensions authored by humans
or LLMs merge on top of this base via C4 `jsonCheckedMergeE` (`$sealed`,
`$appendOnly`, `$min`). -/
def baseCapabilityGatePrototype : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[
        .str "requireExplicitDecision",
        .str "forbidBareBoolean",
        .str "enforceObjectiveTriggers",
        .str "emitGuideOnUnmetObligation" ]),
      ("$appendOnly", .arr #[
        .str "requiredSlots",
        .str "mandatoryTriggers",
        .str "hardConstraints" ]),
      ("$min", Json.mkObj [("minRationaleChars", .num 12)]),
      ("requireExplicitDecision", .bool true),
      ("forbidBareBoolean", .bool true),
      ("enforceObjectiveTriggers", .bool true),
      ("emitGuideOnUnmetObligation", .bool true),
      ("minRationaleChars", .num 12),
      ("requiredSlots", .arr #[]),
      ("mandatoryTriggers", .arr #[]),
      ("hardConstraints", .arr #[
        .str "no-omitted-slot",
        .str "no-bare-boolean-escape",
        .str "no-unjustified-trigger-bypass",
        .str "enabled-requires-all-obligations" ]),
      ("slotSpecs", Json.mkObj []) ]

/-- Monotonically compose Layer-2 JSON prototype extensions onto
`baseCapabilityGatePrototype` under C4 contracts. Any attempt to flip a
`$sealed` flag, shrink `$min`, or replace an `$appendOnly` list fails closed. -/
def extendCapabilityGatePrototypeE (extensions : List Json)
    (ctx : String := "capability-gate") : Except String Json :=
  extensions.foldlM (fun acc ext => jsonCheckedMergeE acc ext ctx)
    baseCapabilityGatePrototype

/-! ## 2. Closed Functional Types & Progressive-Disclosure Guide -/

/-- Structured, auditable basis explaining why a capability slot is genuinely
not applicable (forbids vacuous `"not needed"` excuses). -/
inductive InapplicabilityBasis where
  | pureStateless (evidence : String)
  | finiteExhaustedInKernel (stateCount : Nat) (evidence : String)
  | supersededByTheorem (theoremRef : String) (evidence : String)
  deriving DecidableEq, Repr

def InapplicabilityBasis.evidence : InapplicabilityBasis → String
  | .pureStateless ev => ev
  | .finiteExhaustedInKernel _ ev => ev
  | .supersededByTheorem _ ev => ev

def InapplicabilityBasis.toJson : InapplicabilityBasis → Json
  | .pureStateless ev =>
      Json.mkObj [("kind", .str "pure-stateless"), ("evidence", .str ev)]
  | .finiteExhaustedInKernel n ev =>
      Json.mkObj [("kind", .str "finite-exhausted-in-kernel"),
                  ("stateCount", Lean.toJson n), ("evidence", .str ev)]
  | .supersededByTheorem ref ev =>
      Json.mkObj [("kind", .str "superseded-by-theorem"),
                  ("theoremRef", .str ref), ("evidence", .str ev)]

/-- Concise, deterministic usage guide emitted ONLY when a slot is omitted,
improperly escaped, or enabled with missing hard obligations. -/
structure CapabilityGuide where
  slotName : String
  whenToUse : String
  entrypoints : List String
  missingObligations : List String
  minimalTemplate : Json
  hardChecksEnforced : List String

def CapabilityGuide.toJson (g : CapabilityGuide) : Json :=
  Json.mkObj
    [ ("slotName", .str g.slotName),
      ("whenToUse", .str g.whenToUse),
      ("entrypoints", .arr (g.entrypoints.map Json.str).toArray),
      ("missingObligations", .arr (g.missingObligations.map Json.str).toArray),
      ("minimalTemplate", g.minimalTemplate),
      ("hardChecksEnforced", .arr (g.hardChecksEnforced.map Json.str).toArray) ]

/-- Scenario-extensible specification of one capability slot (populated from
Layer-2 JSON prototypes; zero domain/tool names hardcoded in `LeanPoo`). -/
structure CapabilitySlotSpec where
  slotName : String
  whenToUse : String
  mandatoryTriggers : List String
  requiredObligations : List String
  entrypoints : List String
  minimalTemplate : Json
  hardChecksEnforced : List String

def CapabilitySlotSpec.toJson (s : CapabilitySlotSpec) : Json :=
  Json.mkObj
    [ ("slotName", .str s.slotName),
      ("whenToUse", .str s.whenToUse),
      ("mandatoryTriggers", .arr (s.mandatoryTriggers.map Json.str).toArray),
      ("requiredObligations", .arr (s.requiredObligations.map Json.str).toArray),
      ("entrypoints", .arr (s.entrypoints.map Json.str).toArray),
      ("minimalTemplate", s.minimalTemplate),
      ("hardChecksEnforced", .arr (s.hardChecksEnforced.map Json.str).toArray) ]

/-- Closed sum type for a slot decision: bare booleans are impossible by
construction. -/
inductive CapabilityDecision where
  | enabled
      (rationale : String)
      (targetHazards : List String)
      (providedObligations : List String)
  | disabled
      (rationale : String)
      (basis : InapplicabilityBasis)
  deriving DecidableEq, Repr

def CapabilityDecision.toJson : CapabilityDecision → Json
  | .enabled rat hazards obs =>
      Json.mkObj
        [ ("mode", .str "enabled"),
          ("rationale", .str rat),
          ("targetHazards", .arr (hazards.map Json.str).toArray),
          ("providedObligations", .arr (obs.map Json.str).toArray) ]
  | .disabled rat basis =>
      Json.mkObj
        [ ("mode", .str "disabled"),
          ("rationale", .str rat),
          ("basis", basis.toJson) ]

inductive SlotStatus where
  | admittedEnabled
  | admittedDisabled
  | rejectedOmitted
  | rejectedShortRationale
  | rejectedTriggerEscape
  | rejectedEmptyHazards
  | rejectedUnmetObligations
  deriving DecidableEq, Repr

def SlotStatus.tag : SlotStatus → String
  | .admittedEnabled => "admitted-enabled"
  | .admittedDisabled => "admitted-disabled"
  | .rejectedOmitted => "rejected-omitted"
  | .rejectedShortRationale => "rejected-short-rationale"
  | .rejectedTriggerEscape => "rejected-trigger-escape"
  | .rejectedEmptyHazards => "rejected-empty-hazards"
  | .rejectedUnmetObligations => "rejected-unmet-obligations"

def SlotStatus.isAdmitted : SlotStatus → Bool
  | .admittedEnabled => true
  | .admittedDisabled => true
  | _ => false

structure SlotVerdict where
  slotName : String
  status : SlotStatus
  triggeredBy : List String
  missingObligations : List String
  guide? : Option CapabilityGuide

def SlotVerdict.isAdmitted (v : SlotVerdict) : Bool :=
  v.status.isAdmitted

def SlotVerdict.toJson (v : SlotVerdict) : Json :=
  Json.mkObj
    [ ("slotName", .str v.slotName),
      ("status", .str v.status.tag),
      ("admitted", .bool v.isAdmitted),
      ("triggeredBy", .arr (v.triggeredBy.map Json.str).toArray),
      ("missingObligations", .arr (v.missingObligations.map Json.str).toArray),
      ("guide", match v.guide? with | some g => g.toJson | none => .null) ]

structure GateVerdict where
  admitted : Bool
  minRationaleChars : Nat
  verdicts : List SlotVerdict

def GateVerdict.toJson (g : GateVerdict) : Json :=
  Json.mkObj
    [ ("schema", .str capabilityGateSchema),
      ("admitted", .bool g.admitted),
      ("minRationaleChars", Lean.toJson g.minRationaleChars),
      ("verdicts", .arr (g.verdicts.map SlotVerdict.toJson).toArray) ]

/-! ## 3. Pure Functional Gate Evaluator -/

def trimmedLen (s : String) : Nat :=
  s.trimAscii.toString.length

def mkCapabilityGuide (spec : CapabilitySlotSpec) (missing : List String) :
    CapabilityGuide :=
  { slotName := spec.slotName
    whenToUse := spec.whenToUse
    entrypoints := spec.entrypoints
    missingObligations := missing
    minimalTemplate := spec.minimalTemplate
    hardChecksEnforced := spec.hardChecksEnforced }

/-- Active objective triggers intersecting `spec.mandatoryTriggers` and
`observedTriggers`. -/
def activeTriggers (spec : CapabilitySlotSpec) (observedTriggers : List String) :
    List String :=
  spec.mandatoryTriggers.filter fun t => observedTriggers.contains t

/-- Required obligations from `spec` absent from `providedObligations`. -/
def missingObligationsOf (spec : CapabilitySlotSpec) (providedObligations : List String) :
    List String :=
  spec.requiredObligations.filter fun ob => !providedObligations.contains ob

/-- Pure functional check determining whether a `.disabled` decision's basis
validly overrides active objective triggers. ONLY a `.supersededByTheorem`
whose `theoremRef` is verified in `verifiedTheorems` with sufficient evidence
may override a mandatory structural trigger. -/
def basisOverridesTrigger (minRationaleChars : Nat)
    (verifiedTheorems : List String) (basis : InapplicabilityBasis) : Bool :=
  match basis with
  | .supersededByTheorem ref ev =>
      verifiedTheorems.contains ref && decide (trimmedLen ev ≥ minRationaleChars)
  | _ => false

/-- Evaluate a single capability slot against objective `observedTriggers`,
kernel-`verifiedTheorems`, and an optional declarative `CapabilityDecision`. -/
def evaluateCapabilitySlot (minRationaleChars : Nat)
    (spec : CapabilitySlotSpec)
    (observedTriggers : List String)
    (verifiedTheorems : List String)
    (decision? : Option CapabilityDecision) : SlotVerdict :=
  let fired := activeTriggers spec observedTriggers
  match decision? with
  | none =>
      { slotName := spec.slotName
        status := .rejectedOmitted
        triggeredBy := fired
        missingObligations := spec.requiredObligations
        guide? := some (mkCapabilityGuide spec spec.requiredObligations) }
  | some (.disabled rat basis) =>
      if trimmedLen rat < minRationaleChars || trimmedLen basis.evidence < minRationaleChars then
        { slotName := spec.slotName
          status := .rejectedShortRationale
          triggeredBy := fired
          missingObligations := []
          guide? := some (mkCapabilityGuide spec spec.requiredObligations) }
      else if !fired.isEmpty && !basisOverridesTrigger minRationaleChars verifiedTheorems basis then
        { slotName := spec.slotName
          status := .rejectedTriggerEscape
          triggeredBy := fired
          missingObligations := spec.requiredObligations
          guide? := some (mkCapabilityGuide spec spec.requiredObligations) }
      else
        { slotName := spec.slotName
          status := .admittedDisabled
          triggeredBy := fired
          missingObligations := []
          guide? := none }
  | some (.enabled rat hazards provided) =>
      if trimmedLen rat < minRationaleChars then
        { slotName := spec.slotName
          status := .rejectedShortRationale
          triggeredBy := fired
          missingObligations := missingObligationsOf spec provided
          guide? := some (mkCapabilityGuide spec (missingObligationsOf spec provided)) }
      else if hazards.isEmpty then
        { slotName := spec.slotName
          status := .rejectedEmptyHazards
          triggeredBy := fired
          missingObligations := missingObligationsOf spec provided
          guide? := some (mkCapabilityGuide spec (missingObligationsOf spec provided)) }
      else
        let missing := missingObligationsOf spec provided
        if !missing.isEmpty then
          { slotName := spec.slotName
            status := .rejectedUnmetObligations
            triggeredBy := fired
            missingObligations := missing
            guide? := some (mkCapabilityGuide spec missing) }
        else
          { slotName := spec.slotName
            status := .admittedEnabled
            triggeredBy := fired
            missingObligations := []
            guide? := none }

/-! ## 4. Fail-Closed Layer-2 JSON Decoders (Rejecting Bare Booleans) -/

private def reqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjValAs? String k with
  | .ok s => .ok s
  | .error e => .error s!"{ctx}: missing or non-string field '{k}': {e}"

private def optStrListE (j : Json) (k ctx : String) : Except String (List String) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"{ctx}: field '{k}' must be string array: {e}"

def decodeInapplicabilityBasisE (j : Json) (ctx : String) :
    Except String InapplicabilityBasis := do
  let kind ← reqStrE j "kind" ctx
  let ev ← reqStrE j "evidence" ctx
  match kind with
  | "pure-stateless" => .ok (.pureStateless ev)
  | "finite-exhausted-in-kernel" =>
      match j.getObjValAs? Nat "stateCount" with
      | .ok n => .ok (.finiteExhaustedInKernel n ev)
      | .error e => .error s!"{ctx}: 'finite-exhausted-in-kernel' requires Nat 'stateCount': {e}"
  | "superseded-by-theorem" =>
      let ref ← reqStrE j "theoremRef" ctx
      .ok (.supersededByTheorem ref ev)
  | other => .error s!"{ctx}: unknown inapplicability basis kind '{other}'"

/-- Strictly decode a `CapabilityDecision` from JSON, failing closed on bare
booleans (`true`/`false`), missing `rationale`, or missing `basis`. -/
def decodeCapabilityDecisionE (j : Json) (ctx : String) :
    Except String CapabilityDecision :=
  match j with
  | .bool b =>
      .error s!"{ctx}: bare boolean ({b}) is forbidden; provide object with 'mode', 'rationale', and basis/obligations"
  | .obj _ => do
      let mode ← reqStrE j "mode" ctx
      let rat ← reqStrE j "rationale" ctx
      match mode with
      | "enabled" =>
          let hazards ← optStrListE j "targetHazards" ctx
          let obs ← optStrListE j "providedObligations" ctx
          .ok (.enabled rat hazards obs)
      | "disabled" =>
          match j.getObjVal? "basis" with
          | .error _ => .error s!"{ctx}: mode 'disabled' requires structured 'basis' object"
          | .ok bj =>
              let basis ← decodeInapplicabilityBasisE bj s!"{ctx}.basis"
              .ok (.disabled rat basis)
      | other => .error s!"{ctx}: invalid mode '{other}' (expected 'enabled' or 'disabled')"
  | _ => .error s!"{ctx}: capability decision must be a JSON object"

def decodeCapabilitySlotSpecE (slotName : String) (j : Json) (ctx : String) :
    Except String CapabilitySlotSpec := do
  let whenToUse ← reqStrE j "whenToUse" ctx
  let triggers ← optStrListE j "mandatoryTriggers" ctx
  let obligations ← optStrListE j "requiredObligations" ctx
  let entrypoints ← optStrListE j "entrypoints" ctx
  let tmpl ←
    match j.getObjVal? "minimalTemplate" with
    | .ok t@(.obj _) => .ok t
    | .ok _ => .error s!"{ctx}: 'minimalTemplate' must be a structured JSON object (no escaped JSON strings)"
    | .error _ => .error s!"{ctx}: missing required 'minimalTemplate' JSON object"
  let checks ← optStrListE j "hardChecksEnforced" ctx
  .ok { slotName := slotName
        whenToUse := whenToUse
        mandatoryTriggers := triggers
        requiredObligations := obligations
        entrypoints := entrypoints
        minimalTemplate := tmpl
        hardChecksEnforced := checks }

/-- End-to-end functional Layer-1/2/3 evaluator:
1. Merges `extensions` onto `baseCapabilityGatePrototype` under C4 contracts.
2. Reads `minRationaleChars`, `requiredSlots`, and `slotSpecs`.
3. Decodes each slot's decision from `decisionsJson` (rejecting bare booleans).
4. Evaluates every required slot against `observedTriggers` and `verifiedTheorems`. -/
def evaluateCapabilityGateE (extensions : List Json)
    (observedTriggers : List String)
    (verifiedTheorems : List String)
    (decisionsJson : Json)
    (ctx : String := "capability-gate") : Except String GateVerdict := do
  let merged ← extendCapabilityGatePrototypeE extensions ctx
  let minChars ←
    match merged.getObjValAs? Nat "minRationaleChars" with
    | .ok n => .ok n
    | .error e => .error s!"{ctx}: invalid minRationaleChars: {e}"
  let reqSlots ← optStrListE merged "requiredSlots" ctx
  let globalTriggers ← optStrListE merged "mandatoryTriggers" ctx
  let specsObj ←
    match merged.getObjVal? "slotSpecs" with
    | .ok (.obj m) => .ok m
    | _ => .error s!"{ctx}: missing object 'slotSpecs'"
  let verdicts ← reqSlots.mapM fun slotName => do
    let specJson ←
      match specsObj.get? slotName with
      | some sj => .ok sj
      | none => .error s!"{ctx}: required slot '{slotName}' missing from 'slotSpecs'"
    let rawSpec ← decodeCapabilitySlotSpecE slotName specJson s!"{ctx}.slotSpecs.{slotName}"
    let spec := { rawSpec with mandatoryTriggers := rawSpec.mandatoryTriggers ++ globalTriggers }
    let dec? ←
      match decisionsJson.getObjVal? slotName with
      | .error _ => .ok none
      | .ok dj =>
          let d ← decodeCapabilityDecisionE dj s!"{ctx}.decisions.{slotName}"
          .ok (some d)
    .ok (evaluateCapabilitySlot minChars spec observedTriggers verifiedTheorems dec?)
  .ok { admitted := verdicts.all SlotVerdict.isAdmitted
        minRationaleChars := minChars
        verdicts := verdicts }

/-! ## 5. Constructive Kernel Soundness & Anti-Escape Theorems -/

/-- **Theorem 1 (No Omission Amnesia)**: omitting any required slot always
fails closed as `.rejectedOmitted` AND emits a deterministic `CapabilityGuide`. -/
theorem evaluateCapabilitySlot_omitted_rejected_with_guide
    (minChars : Nat) (spec : CapabilitySlotSpec)
    (obs ver : List String) :
    let v := evaluateCapabilitySlot minChars spec obs ver none
    v.status = .rejectedOmitted ∧ v.isAdmitted = false ∧ v.guide?.isSome = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Theorem 2 (No Blank/Trivial Rationale)**: a rationale shorter than
`minChars` always fails closed on `.enabled`. -/
theorem evaluateCapabilitySlot_short_rationale_enabled_rejected
    (minChars : Nat) (spec : CapabilitySlotSpec)
    (obs ver : List String) (rat : String) (haz prov : List String)
    (hShort : trimmedLen rat < minChars) :
    (evaluateCapabilitySlot minChars spec obs ver (some (.enabled rat haz prov))).isAdmitted = false := by
  unfold evaluateCapabilitySlot
  simp only [hShort, ↓reduceIte, SlotVerdict.isAdmitted, SlotStatus.isAdmitted]

/-- **Theorem 3 (Anti-Escape Under Objective Triggers)**: whenever an objective
trigger `t ∈ spec.mandatoryTriggers` is observed in `obs`, declaring `.disabled`
with `.pureStateless` or `.finiteExhaustedInKernel` (or an unverified theorem)
ALWAYS fails closed with a non-empty `CapabilityGuide` — regardless of how long
the LLM's `rationale` text is. -/
theorem evaluateCapabilitySlot_trigger_escape_rejected
    (minChars : Nat) (spec : CapabilitySlotSpec)
    (obs ver : List String) (rat : String) (basis : InapplicabilityBasis)
    (hRat : ¬ (trimmedLen rat < minChars))
    (hEv : ¬ (trimmedLen basis.evidence < minChars))
    (hFired : (activeTriggers spec obs).isEmpty = false)
    (hNoOverride : basisOverridesTrigger minChars ver basis = false) :
    let v := evaluateCapabilitySlot minChars spec obs ver (some (.disabled rat basis))
    v.status = .rejectedTriggerEscape ∧ v.isAdmitted = false ∧ v.guide?.isSome = true := by
  dsimp only [evaluateCapabilitySlot]
  have hCond1 : (decide (trimmedLen rat < minChars) || decide (trimmedLen basis.evidence < minChars)) = false := by
    simp [hRat, hEv]
  simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hFired, Bool.not_false, hNoOverride,
             Bool.and_self, SlotVerdict.isAdmitted, SlotStatus.isAdmitted, Option.isSome_some, and_self]

/-- **Theorem 4 (Hard Constraint + Just-In-Time Guide on Enabled)**: enabling a
slot while missing ANY required obligation ALWAYS fails closed as
`.rejectedUnmetObligations` AND emits a deterministic `CapabilityGuide`. -/
theorem evaluateCapabilitySlot_enabled_missing_obligation_rejected_with_guide
    (minChars : Nat) (spec : CapabilitySlotSpec)
    (obs ver : List String) (rat : String) (haz prov : List String)
    (hRat : ¬ (trimmedLen rat < minChars))
    (hHaz : haz.isEmpty = false)
    (hMiss : (missingObligationsOf spec prov).isEmpty = false) :
    let v := evaluateCapabilitySlot minChars spec obs ver (some (.enabled rat haz prov))
    v.status = .rejectedUnmetObligations ∧ v.isAdmitted = false ∧ v.guide?.isSome = true := by
  dsimp only [evaluateCapabilitySlot]
  simp only [hRat, ↓reduceIte, hHaz, Bool.false_eq_true, hMiss, Bool.not_false,
             SlotVerdict.isAdmitted, SlotStatus.isAdmitted, Option.isSome_some, and_self]

/-- **Theorem 5 (Admitted-Enabled Soundness)**: whenever `evaluateCapabilitySlot`
returns `.admittedEnabled`, the decision provably satisfies `minChars`, has
non-empty `targetHazards`, and satisfies EVERY required obligation in
`spec.requiredObligations`. -/
theorem evaluateCapabilitySlot_admitted_enabled_sound
    (minChars : Nat) (spec : CapabilitySlotSpec)
    (obs ver : List String) (rat : String) (haz prov : List String)
    (hAdm : (evaluateCapabilitySlot minChars spec obs ver (some (.enabled rat haz prov))).status = .admittedEnabled) :
    minChars ≤ trimmedLen rat ∧ haz.isEmpty = false ∧
    ∀ ob ∈ spec.requiredObligations, prov.contains ob = true := by
  dsimp only [evaluateCapabilitySlot] at hAdm
  split at hAdm
  · cases hAdm
  · next hRat =>
    split at hAdm
    · cases hAdm
    · next hHaz =>
      split at hAdm
      · cases hAdm
      · next hNoMiss =>
        refine ⟨Nat.le_of_not_lt hRat, ?_, ?_⟩
        · cases hH : haz.isEmpty
          · rfl
          · exact False.elim (hHaz hH)
        · intro ob hMem
          have hEmpty : (missingObligationsOf spec prov).isEmpty = true := by
            cases hE : (missingObligationsOf spec prov).isEmpty
            · exfalso; apply hNoMiss; simp [hE]
            · rfl
          have hNil : missingObligationsOf spec prov = [] := List.isEmpty_iff.mp hEmpty
          cases hC : prov.contains ob
          · exfalso
            have hIn : ob ∈ missingObligationsOf spec prov := by
              unfold missingObligationsOf
              exact List.mem_filter.mpr ⟨hMem, by rw [hC]; rfl⟩
            rw [hNil] at hIn
            cases hIn
          · rfl

/-- **Theorem 6 (Bare Boolean Rejection)**: `decodeCapabilityDecisionE` rejects
every bare JSON boolean (`true` or `false`) fail-closed. -/
theorem decodeCapabilityDecisionE_rejects_bare_bool (b : Bool) (ctx : String) :
    (decodeCapabilityDecisionE (.bool b) ctx).isOk = false := by
  rfl

end LeanPoo.Verification
