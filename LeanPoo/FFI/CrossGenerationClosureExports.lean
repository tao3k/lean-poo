-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.CrossGenerationClosure

/-!
  # Zero-CLI C11 / JSON FFI Export for Atomic Cross-Generation Transition
    Certifier (`LeanPoo.FFI.CrossGenerationClosureExports`)

  Exposes `leanpoo_ffi_evolution_certify_generation_transition` (34th C11/Bun FFI).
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
  | .ok _ => .error s!"evolution.cross_gen_closure: field '{k}' must be JSON array"

private def asOptStrListE (req : Json) (k : String) : Except String (List String) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"evolution.cross_gen_closure: field '{k}' must be string array: {e}"

private def reqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjValAs? String k with
  | .ok s => .ok s
  | .error e => .error s!"{ctx}: missing '{k}': {e}"

private def decodeBaseTriggerEntryE (j : Json) : Except String BaseTriggerMapEntry := do
  let bId ← reqStrE j "baseId" "baseTriggerCoverage"
  let trigs ← asOptStrListE j "coveredTriggers"
  .ok { baseId := bId, coveredTriggers := trigs }

private def decodePriorGenStateE (j : Json) : Except String MixinGenerationState := do
  let gen := (j.getObjValAs? Nat "generation").toOption.getD 0
  let bases ← asOptStrListE j "inheritedBases"
  let mixins ← asOptStrListE j "adoptedMixins"
  let merged := (j.getObjVal? "mergedPrototype").toOption.getD (Json.mkObj [])
  .ok { generation := gen, inheritedBases := bases, adoptedMixins := mixins, mergedPrototype := merged }

private def decodeLedgerEntryE (j : Json) : Except String CertificateLedgerEntry := do
  let oid ← reqStrE j "obligationId" "priorLedger"
  let kindStr ← reqStrE j "kind" "priorLedger"
  let kind ← decodeObligationKindE kindStr "priorLedger"
  let digest ← reqStrE j "bindingDigest" "priorLedger"
  let thmRef ← reqStrE j "theoremRef" "priorLedger"
  let kHash ← reqStrE j "kernelHash" "priorLedger"
  .ok { obligationId := oid, kind, bindingDigest := digest, theoremRef := thmRef, kernelHash := kHash }

private def decodeExpectedE (j : Json) : Except String ExpectedObligation := do
  let oid ← reqStrE j "obligationId" "specializedExpected"
  let kindStr ← reqStrE j "kind" "specializedExpected"
  let kind ← decodeObligationKindE kindStr "specializedExpected"
  let digest ← reqStrE j "bindingDigest" "specializedExpected"
  let clsStr ← reqStrE j "changeClass" "specializedExpected"
  let cls ← decodeObligationChangeClassE clsStr "specializedExpected"
  .ok { obligationId := oid, kind, bindingDigest := digest, changeClass := cls }

private def decodeReproofReceiptE (j : Json) : Except String ReproofReceipt := do
  let oid ← reqStrE j "obligationId" "reproofReceipts"
  let kindStr ← reqStrE j "kind" "reproofReceipts"
  let kind ← decodeObligationKindE kindStr "reproofReceipts"
  let digest ← reqStrE j "bindingDigest" "reproofReceipts"
  let thmRef ← reqStrE j "theoremRef" "reproofReceipts"
  let kHash ← reqStrE j "kernelHash" "reproofReceipts"
  let sound ←
    match j.getObjValAs? Bool "soundnessAdmitted" with
    | .ok b => .ok b
    | .error e => .error s!"reproofReceipts: missing bool 'soundnessAdmitted': {e}"
  .ok { obligationId := oid, kind, bindingDigest := digest,
        theoremRef := thmRef, kernelHash := kHash, soundnessAdmitted := sound }

@[export leanpoo_ffi_evolution_certify_generation_transition_json]
def evolutionCertifyGenerationTransitionJson (req : Json) : Json :=
  let parsed : Except String GenerationTransitionVerdict := do
    let builtInSlots ← asOptStrListE req "builtInCapabilitySlots"
    let builtInCapExts ← asOptJsonListE req "builtInCapabilityExtensions"
    let builtInSoundExts ← asOptJsonListE req "builtInSoundnessExtensions"
    let rawBases ← asOptJsonListE req "baseCatalog"
    let baseCatalog ← rawBases.mapM fun bj => decodeBasePrototypeSpecE bj "cross_gen.base"
    let rawMixins ← asOptJsonListE req "mixinCatalog"
    let mixinCatalog ← rawMixins.mapM fun mj => decodeMixinSlotSpecE mj "cross_gen.mixin"
    let priorJson ←
      match req.getObjVal? "prior" with
      | .ok j => .ok j
      | .error _ => .error "evolution.cross_gen_closure: missing 'prior' object"
    let prior ← decodePriorGenStateE priorJson
    let priorBindings := (req.getObjVal? "priorBindings").toOption.getD (Json.mkObj [])
    let rawPriorLedger ← asOptJsonListE req "priorLedger"
    let priorLedger ← rawPriorLedger.mapM decodeLedgerEntryE
    let propJson ←
      match req.getObjVal? "proposal" with
      | .ok j => .ok j
      | .error _ => .error "evolution.cross_gen_closure: missing 'proposal' object"
    let projectId ← reqStrE propJson "projectId" "evolution.cross_gen_closure.proposal"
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
      | .error _ => .error "evolution.cross_gen_closure: missing 'proposal.soundnessClaim' object"
    let rawBaseMap ← asOptJsonListE propJson "baseTriggerCoverage"
    let baseTriggerCoverage ← rawBaseMap.mapM decodeBaseTriggerEntryE
    let rawSpecCov ← asOptJsonListE propJson "specializedCoverages"
    let specializedCoverages ← rawSpecCov.mapM fun sj =>
      decodeTriggerCoverageBindingE sj "cross_gen.specializedCoverages"
    let bcProp : BaseContractProposal :=
      { projectId, capabilityExtensions, capabilityDecisions,
        selectedBases, observedTriggers, verifiedTheorems,
        mixinDecisions, specialization, soundnessExtensions, soundnessClaim }
    let asProp : AdaptiveScopeProposal :=
      { baseProposal := bcProp, baseTriggerCoverage, specializedCoverages }
    let bindingDigests := (req.getObjVal? "bindingDigests").toOption.getD (Json.mkObj [])
    let rawSpecExp ← asOptJsonListE req "specializedExpected"
    let specializedExpected ← rawSpecExp.mapM decodeExpectedE
    let rawReproofs ← asOptJsonListE req "reproofReceipts"
    let reproofs ← rawReproofs.mapM decodeReproofReceiptE
    certifyGenerationTransitionE
      builtInSlots builtInCapExts builtInSoundExts
      baseCatalog mixinCatalog
      prior priorBindings priorLedger
      asProp bindingDigests specializedExpected reproofs
      "evolution-cross-gen-ffi"
  match parsed with
  | .error e => asErrJson e
  | .ok verdict =>
      asOkJson
        [ ("certified", .bool verdict.isCertified),
          ("verdict", verdict.toJson) ]

@[export leanpoo_ffi_evolution_certify_generation_transition]
def exportEvolutionCertifyGenerationTransition (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (asErrJson e).compress
  | .ok req => (evolutionCertifyGenerationTransitionJson req).compress

end LeanPoo.FFI
