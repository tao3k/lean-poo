-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.MixinReconciliation

/-!
  # Zero-CLI C11 / JSON FFI Exports for Reasoning Agenda Reflection &
    Parallel-Branch Mixin Reconciliation (`LeanPoo.FFI.MixinReconciliationExports`)

  Exposes:
  - `leanpoo_ffi_evolution_reflect_agenda` (30th C11/Bun FFI)
  - `leanpoo_ffi_evolution_reconcile_mixins` (31st C11/Bun FFI)
-/

namespace LeanPoo.FFI

open Lean (Json)
open LeanPoo.Verification
open LeanPoo.Evolution

private def mrecErrJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def mrecOkJson (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

private def mrecOptJsonListE (req : Json) (k : String) : Except String (List Json) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr a) => .ok a.toList
  | .ok _ => .error s!"evolution.mixin_reconciliation: field '{k}' must be JSON array"

private def mrecOptStrListE (req : Json) (k : String) : Except String (List String) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"evolution.mixin_reconciliation: field '{k}' must be string array: {e}"

private def mrecDecodeStateE (j : Json) : Except String MixinGenerationState := do
  let gen := (j.getObjValAs? Nat "generation").toOption.getD 0
  let bases ← mrecOptStrListE j "inheritedBases"
  let mixins ← mrecOptStrListE j "adoptedMixins"
  let merged := (j.getObjVal? "mergedPrototype").toOption.getD (Json.mkObj [])
  .ok { generation := gen, inheritedBases := bases, adoptedMixins := mixins, mergedPrototype := merged }

private def mrecEncodeState (st : MixinGenerationState) : Json :=
  Json.mkObj
    [ ("generation", Lean.toJson st.generation),
      ("inheritedBases", .arr (st.inheritedBases.map Json.str).toArray),
      ("adoptedMixins", .arr (st.adoptedMixins.map Json.str).toArray),
      ("mergedPrototype", st.mergedPrototype) ]

@[export leanpoo_ffi_evolution_reflect_agenda_json]
def evolutionReflectAgendaJson (req : Json) : Json :=
  let parsed : Except String ReasoningAgenda := do
    let capExts ← mrecOptJsonListE req "capabilityExtensions"
    let rawBases ← mrecOptJsonListE req "baseCatalog"
    let baseCatalog ← rawBases.mapM fun bj => decodeBasePrototypeSpecE bj "evolution.agenda.base"
    let rawMixins ← mrecOptJsonListE req "mixinCatalog"
    let mixinCatalog ← rawMixins.mapM fun mj => decodeMixinSlotSpecE mj "evolution.agenda.mixin"
    let observedTriggers ← mrecOptStrListE req "observedTriggers"
    reflectReasoningAgendaE capExts baseCatalog mixinCatalog observedTriggers "evolution-agenda-ffi"
  match parsed with
  | .error e => mrecErrJson e
  | .ok agenda => mrecOkJson [("agenda", agenda.toJson)]

@[export leanpoo_ffi_evolution_reflect_agenda]
def exportEvolutionReflectAgenda (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (mrecErrJson e).compress
  | .ok req => (evolutionReflectAgendaJson req).compress

@[export leanpoo_ffi_evolution_reconcile_mixins_json]
def evolutionReconcileMixinsJson (req : Json) : Json :=
  let parsed : Except String (MixinReconciliationVerdict × MixinGenerationState) := do
    let leftJson ←
      match req.getObjVal? "left" with
      | .ok j => .ok j
      | .error _ => .error "evolution.reconcile_mixins: missing 'left' state object"
    let rightJson ←
      match req.getObjVal? "right" with
      | .ok j => .ok j
      | .error _ => .error "evolution.reconcile_mixins: missing 'right' state object"
    let left ← mrecDecodeStateE leftJson
    let right ← mrecDecodeStateE rightJson
    let rawBases ← mrecOptJsonListE req "baseCatalog"
    let baseCatalog ← rawBases.mapM fun bj => decodeBasePrototypeSpecE bj "evolution.reconcile.base"
    let rawMixins ← mrecOptJsonListE req "mixinCatalog"
    let mixinCatalog ← rawMixins.mapM fun mj => decodeMixinSlotSpecE mj "evolution.reconcile.mixin"
    let propJson ←
      match req.getObjVal? "proposal" with
      | .ok j => .ok j
      | .error _ => .error "evolution.reconcile_mixins: missing 'proposal' object"
    let projectId ←
      match propJson.getObjValAs? String "projectId" with
      | .ok s => .ok s
      | .error e => .error s!"evolution.reconcile_mixins: missing 'proposal.projectId': {e}"
    let capabilityExtensions ← mrecOptJsonListE propJson "capabilityExtensions"
    let leftCapabilityDecisions := (propJson.getObjVal? "leftCapabilityDecisions").toOption.getD (Json.mkObj [])
    let rightCapabilityDecisions := (propJson.getObjVal? "rightCapabilityDecisions").toOption.getD (Json.mkObj [])
    let observedTriggers ← mrecOptStrListE propJson "observedTriggers"
    let verifiedTheorems ← mrecOptStrListE propJson "verifiedTheorems"
    let leftMixinDecisions := (propJson.getObjVal? "leftMixinDecisions").toOption.getD (Json.mkObj [])
    let rightMixinDecisions := (propJson.getObjVal? "rightMixinDecisions").toOption.getD (Json.mkObj [])
    let mergedSpecialization := (propJson.getObjVal? "mergedSpecialization").toOption.getD (Json.mkObj [])
    let soundnessExtensions ← mrecOptJsonListE propJson "soundnessExtensions"
    let soundnessClaim ←
      match propJson.getObjVal? "soundnessClaim" with
      | .ok j => .ok j
      | .error _ => .error "evolution.reconcile_mixins: missing 'proposal.soundnessClaim' object"
    let prop : MixinReconciliationProposal :=
      { projectId, capabilityExtensions, leftCapabilityDecisions, rightCapabilityDecisions,
        observedTriggers, verifiedTheorems, leftMixinDecisions, rightMixinDecisions,
        mergedSpecialization, soundnessExtensions, soundnessClaim }
    reconcileMixinGenerationsE left right baseCatalog mixinCatalog prop "evolution-reconcile-ffi"
  match parsed with
  | .error e => mrecErrJson e
  | .ok (verdict, mergedState) =>
      mrecOkJson
        [ ("committed", .bool verdict.isCommitted),
          ("verdict", verdict.toJson),
          ("mergedState", mrecEncodeState mergedState) ]

@[export leanpoo_ffi_evolution_reconcile_mixins]
def exportEvolutionReconcileMixins (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (mrecErrJson e).compress
  | .ok req => (evolutionReconcileMixinsJson req).compress

end LeanPoo.FFI
