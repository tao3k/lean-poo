-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.AdaptiveSpecialization

/-!
  # Zero-CLI C11 / JSON FFI Export for Project-Adaptive Specialization Coverage
    & Obligation Impact Diff (`LeanPoo.FFI.AdaptiveSpecializationExports`)

  Exposes `leanpoo_ffi_evolution_evaluate_adaptive_scope` (32nd C11/Bun FFI).
-/

namespace LeanPoo.FFI

open Lean (Json)
open LeanPoo.Verification
open LeanPoo.Evolution

private def asErrJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def asOkJson (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

private def asOptJsonListE (req : Json) (k : String) : Except String (List Json) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr a) => .ok a.toList
  | .ok _ => .error s!"evolution.adaptive_scope: field '{k}' must be JSON array"

private def asOptStrListE (req : Json) (k : String) : Except String (List String) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"evolution.adaptive_scope: field '{k}' must be string array: {e}"

private def decodeBaseTriggerEntryE (j : Json) : Except String BaseTriggerMapEntry := do
  let bId ←
    match j.getObjValAs? String "baseId" with
    | .ok s => .ok s
    | .error e => .error s!"evolution.adaptive_scope: baseTriggerCoverage missing 'baseId': {e}"
  let trigs ← asOptStrListE j "coveredTriggers"
  .ok { baseId := bId, coveredTriggers := trigs }

private def decodeGenStateOpt (j : Json) : Except String MixinGenerationState := do
  let gen := (j.getObjValAs? Nat "generation").toOption.getD 0
  let bases ← asOptStrListE j "inheritedBases"
  let mixins ← asOptStrListE j "adoptedMixins"
  let merged := (j.getObjVal? "mergedPrototype").toOption.getD (Json.mkObj [])
  .ok { generation := gen, inheritedBases := bases, adoptedMixins := mixins, mergedPrototype := merged }

@[export leanpoo_ffi_evolution_evaluate_adaptive_scope_json]
def evolutionEvaluateAdaptiveScopeJson (req : Json) : Json :=
  let parsed : Except String (AdaptiveScopeVerdict × Option ObligationImpactDiff) := do
    let rawBases ← asOptJsonListE req "baseCatalog"
    let baseCatalog ← rawBases.mapM fun bj => decodeBasePrototypeSpecE bj "evolution.adaptive.base"
    let rawMixins ← asOptJsonListE req "mixinCatalog"
    let mixinCatalog ← rawMixins.mapM fun mj => decodeMixinSlotSpecE mj "evolution.adaptive.mixin"
    let propJson ←
      match req.getObjVal? "proposal" with
      | .ok j => .ok j
      | .error _ => .error "evolution.adaptive_scope: missing 'proposal' object"
    let projectId ←
      match propJson.getObjValAs? String "projectId" with
      | .ok s => .ok s
      | .error e => .error s!"evolution.adaptive_scope: missing 'proposal.projectId': {e}"
    let capabilityExtensions ← asOptJsonListE propJson "capabilityExtensions"
    let capabilityDecisions := (propJson.getObjVal? "capabilityDecisions").toOption.getD (Json.mkObj [])
    let selectedBases ← asOptStrListE propJson "selectedBases"
    let observedTriggers ← asOptStrListE propJson "observedTriggers"
    let verifiedTheorems ← asOptStrListE propJson "verifiedTheorems"
    let mixinDecisions := (propJson.getObjVal? "mixinDecisions").toOption.getD (Json.mkObj [])
    let specialization := (propJson.getObjVal? "specialization").toOption.getD (Json.mkObj [])
    let soundnessExtensions ← asOptJsonListE propJson "soundnessExtensions"
    let soundnessClaim ←
      match propJson.getObjVal? "soundnessClaim" with
      | .ok j => .ok j
      | .error _ => .error "evolution.adaptive_scope: missing 'proposal.soundnessClaim' object"
    let rawBaseMap ← asOptJsonListE propJson "baseTriggerCoverage"
    let baseTriggerCoverage ← rawBaseMap.mapM decodeBaseTriggerEntryE
    let rawSpecCov ← asOptJsonListE propJson "specializedCoverages"
    let specializedCoverages ← rawSpecCov.mapM fun sj =>
      decodeTriggerCoverageBindingE sj "evolution.adaptive.specializedCoverages"
    let bcProp : BaseContractProposal :=
      { projectId, capabilityExtensions, capabilityDecisions,
        selectedBases, observedTriggers, verifiedTheorems,
        mixinDecisions, specialization, soundnessExtensions, soundnessClaim }
    let asProp : AdaptiveScopeProposal :=
      { baseProposal := bcProp, baseTriggerCoverage, specializedCoverages }
    let verdict ← evaluateAdaptiveScopeE baseCatalog mixinCatalog asProp "evolution-adaptive-ffi"
    let diff? ←
      match req.getObjVal? "prior" with
      | .error _ => .ok none
      | .ok priorJson =>
          let priorSt ← decodeGenStateOpt priorJson
          let nextSt : MixinGenerationState :=
            { generation := priorSt.generation + 1
              inheritedBases := verdict.baseContractVerdict.compositionVerdict.inheritedBases
              adoptedMixins := verdict.baseContractVerdict.compositionVerdict.adoptedMixins
              mergedPrototype := verdict.baseContractVerdict.compositionVerdict.mergedPrototype }
          let priorBindings := (req.getObjVal? "priorBindings").toOption.getD (Json.mkObj [])
          let nextBindings := (req.getObjVal? "nextBindings").toOption.getD mixinDecisions
          .ok (some (diffMixinObligations priorSt nextSt priorBindings nextBindings))
    .ok (verdict, diff?)
  match parsed with
  | .error e => asErrJson e
  | .ok (verdict, diff?) =>
      let diffField : List (String × Json) :=
        match diff? with
        | none => []
        | some d => [("obligationDiff", d.toJson)]
      asOkJson
        ([ ("admitted", .bool verdict.isAdmitted),
           ("verdict", verdict.toJson) ] ++ diffField)

@[export leanpoo_ffi_evolution_evaluate_adaptive_scope]
def exportEvolutionEvaluateAdaptiveScope (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (asErrJson e).compress
  | .ok req => (evolutionEvaluateAdaptiveScopeJson req).compress

end LeanPoo.FFI
