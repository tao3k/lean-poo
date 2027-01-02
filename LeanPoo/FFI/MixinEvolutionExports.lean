-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.MixinEvolution

/-!
  # Zero-CLI C11 / JSON FFI Export for Slot-Guided Monotonic Mixin Evolution
    (`LeanPoo.FFI.MixinEvolutionExports`)

  Exposes `leanpoo_ffi_evolution_step_guided_mixin` so external reasoning
  engines (KONT, AI Agentic Lab, AMRR) can drive multi-generation POO prototype
  evolution over C ABI, receiving atomic commit verdicts or deterministic
  `nextGuides` Data JSON on any gap.
-/

namespace LeanPoo.FFI

open Lean (Json)
open LeanPoo.Verification
open LeanPoo.Evolution

private def meErrJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def meOkJson (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

private def meOptJsonListE (req : Json) (k : String) : Except String (List Json) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr a) => .ok a.toList
  | .ok _ => .error s!"evolution.step_guided_mixin: field '{k}' must be JSON array"

private def meOptStrListE (req : Json) (k : String) : Except String (List String) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"evolution.step_guided_mixin: field '{k}' must be string array: {e}"

private def decodeGenerationStateE (j : Json) : Except String MixinGenerationState := do
  let gen := (j.getObjValAs? Nat "generation").toOption.getD 0
  let bases ← meOptStrListE j "inheritedBases"
  let mixins ← meOptStrListE j "adoptedMixins"
  let merged := (j.getObjVal? "mergedPrototype").toOption.getD (Json.mkObj [])
  .ok { generation := gen, inheritedBases := bases, adoptedMixins := mixins, mergedPrototype := merged }

private def encodeGenerationState (st : MixinGenerationState) : Json :=
  Json.mkObj
    [ ("generation", Lean.toJson st.generation),
      ("inheritedBases", .arr (st.inheritedBases.map Json.str).toArray),
      ("adoptedMixins", .arr (st.adoptedMixins.map Json.str).toArray),
      ("mergedPrototype", st.mergedPrototype) ]

@[export leanpoo_ffi_evolution_step_guided_mixin_json]
def evolutionStepGuidedMixinJson (req : Json) : Json :=
  let parsed : Except String (GuidedEvolutionVerdict × MixinGenerationState) := do
    let priorJson := (req.getObjVal? "prior").toOption.getD (Json.mkObj [])
    let prior ← decodeGenerationStateE priorJson
    let rawBases ← meOptJsonListE req "baseCatalog"
    let baseCatalog ← rawBases.mapM fun bj => decodeBasePrototypeSpecE bj "evolution.guided.base"
    let rawMixins ← meOptJsonListE req "mixinCatalog"
    let mixinCatalog ← rawMixins.mapM fun mj => decodeMixinSlotSpecE mj "evolution.guided.mixin"
    let propJson ←
      match req.getObjVal? "proposal" with
      | .ok j => .ok j
      | .error _ => .error "evolution.step_guided_mixin: missing 'proposal' object"
    let projectId ←
      match propJson.getObjValAs? String "projectId" with
      | .ok s => .ok s
      | .error e => .error s!"evolution.step_guided_mixin: missing 'proposal.projectId': {e}"
    let capabilityExtensions ← meOptJsonListE propJson "capabilityExtensions"
    let capabilityDecisions := (propJson.getObjVal? "capabilityDecisions").toOption.getD (Json.mkObj [])
    let selectedBases ← meOptStrListE propJson "selectedBases"
    let observedTriggers ← meOptStrListE propJson "observedTriggers"
    let verifiedTheorems ← meOptStrListE propJson "verifiedTheorems"
    let mixinDecisions := (propJson.getObjVal? "mixinDecisions").toOption.getD (Json.mkObj [])
    let specialization := (propJson.getObjVal? "specialization").toOption.getD (Json.mkObj [])
    let soundnessExtensions ← meOptJsonListE propJson "soundnessExtensions"
    let soundnessClaim ←
      match propJson.getObjVal? "soundnessClaim" with
      | .ok j => .ok j
      | .error _ => .error "evolution.step_guided_mixin: missing 'proposal.soundnessClaim' object"
    let prop : MixinEvolutionProposal :=
      { projectId, capabilityExtensions, capabilityDecisions,
        selectedBases, observedTriggers, verifiedTheorems,
        mixinDecisions, specialization, soundnessExtensions, soundnessClaim }
    stepGuidedMixinEvolutionE prior baseCatalog mixinCatalog prop "evolution-guided-ffi"
  match parsed with
  | .error e => meErrJson e
  | .ok (verdict, nextState) =>
      meOkJson
        [ ("committed", .bool verdict.isCommitted),
          ("verdict", verdict.toJson),
          ("nextState", encodeGenerationState nextState) ]

@[export leanpoo_ffi_evolution_step_guided_mixin]
def exportEvolutionStepGuidedMixin (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (meErrJson e).compress
  | .ok req => (evolutionStepGuidedMixinJson req).compress

end LeanPoo.FFI
