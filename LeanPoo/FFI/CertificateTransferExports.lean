-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.CertificateTransfer

/-!
  # Zero-CLI C11 / JSON FFI Export for Kernel-Certified Proof-Certificate
    Transfer & Selective Re-Verification Gate
    (`LeanPoo.FFI.CertificateTransferExports`)

  Exposes `leanpoo_ffi_evolution_evaluate_certificate_transfer` (33rd C11/Bun FFI).
-/

namespace LeanPoo.FFI

open Lean (Json)
open LeanPoo.Evolution

private def asErrJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def asOkJson (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

private def asOptJsonListE (req : Json) (k : String) : Except String (List Json) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr a) => .ok a.toList
  | .ok _ => .error s!"evolution.certificate_transfer: field '{k}' must be JSON array"

private def asOptStrListE (req : Json) (k : String) : Except String (List String) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"evolution.certificate_transfer: field '{k}' must be string array: {e}"

private def reqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjValAs? String k with
  | .ok s => .ok s
  | .error e => .error s!"{ctx}: missing '{k}': {e}"

private def decodeLedgerEntryE (j : Json) : Except String CertificateLedgerEntry := do
  let oid ← reqStrE j "obligationId" "priorLedger"
  let kindStr ← reqStrE j "kind" "priorLedger"
  let kind ← decodeObligationKindE kindStr "priorLedger"
  let digest ← reqStrE j "bindingDigest" "priorLedger"
  let thmRef ← reqStrE j "theoremRef" "priorLedger"
  let kHash ← reqStrE j "kernelHash" "priorLedger"
  .ok { obligationId := oid, kind := kind, bindingDigest := digest,
        theoremRef := thmRef, kernelHash := kHash }

private def decodeExpectedE (j : Json) : Except String ExpectedObligation := do
  let oid ← reqStrE j "obligationId" "expectedObligations"
  let kindStr ← reqStrE j "kind" "expectedObligations"
  let kind ← decodeObligationKindE kindStr "expectedObligations"
  let digest ← reqStrE j "bindingDigest" "expectedObligations"
  let clsStr ← reqStrE j "changeClass" "expectedObligations"
  let cls ← decodeObligationChangeClassE clsStr "expectedObligations"
  .ok { obligationId := oid, kind := kind, bindingDigest := digest, changeClass := cls }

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
  .ok { obligationId := oid, kind := kind, bindingDigest := digest,
        theoremRef := thmRef, kernelHash := kHash, soundnessAdmitted := sound }

private def decodeImpactDiffE (j : Json) : Except String ObligationImpactDiff := do
  let fg := (j.getObjValAs? Nat "fromGeneration").toOption.getD 0
  let tg := (j.getObjValAs? Nat "toGeneration").toOption.getD (fg + 1)
  let pb ← asOptStrListE j "preservedBases"
  let ib ← asOptStrListE j "invalidatedBases"
  let nb ← asOptStrListE j "newlyRequiredBases"
  let pm ← asOptStrListE j "preservedMixins"
  let im ← asOptStrListE j "invalidatedMixins"
  let nm ← asOptStrListE j "newlyRequiredMixins"
  .ok { fromGeneration := fg, toGeneration := tg,
        preservedBases := pb, invalidatedBases := ib, newlyRequiredBases := nb,
        preservedMixins := pm, invalidatedMixins := im, newlyRequiredMixins := nm }

@[export leanpoo_ffi_evolution_evaluate_certificate_transfer_json]
def evolutionEvaluateCertificateTransferJson (req : Json) : Json :=
  let parsed : Except String CertificateTransferVerdict := do
    let projectId ← reqStrE req "projectId" "evolution.certificate_transfer"
    let fromGen := (req.getObjValAs? Nat "fromGeneration").toOption.getD 0
    let toGen := (req.getObjValAs? Nat "toGeneration").toOption.getD (fromGen + 1)
    let rawPrior ← asOptJsonListE req "priorLedger"
    let priorLedger ← rawPrior.mapM decodeLedgerEntryE
    let rawReproofs ← asOptJsonListE req "reproofReceipts"
    let reproofs ← rawReproofs.mapM decodeReproofReceiptE
    let rawExplicit ← asOptJsonListE req "expectedObligations"
    let explicitExpected ← rawExplicit.mapM decodeExpectedE
    let expected ←
      match req.getObjVal? "obligationDiff" with
      | .error _ => .ok explicitExpected
      | .ok diffJson =>
          let diff ← decodeImpactDiffE diffJson
          let digests := (req.getObjVal? "bindingDigests").toOption.getD (Json.mkObj [])
          .ok (expectedObligationsFromDiff diff digests explicitExpected)
    evaluateCertificateTransferE projectId fromGen toGen priorLedger expected reproofs
      "evolution-cert-transfer-ffi"
  match parsed with
  | .error e => asErrJson e
  | .ok verdict =>
      asOkJson
        [ ("admitted", .bool verdict.isAdmitted),
          ("verdict", verdict.toJson) ]

@[export leanpoo_ffi_evolution_evaluate_certificate_transfer]
def exportEvolutionEvaluateCertificateTransfer (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (asErrJson e).compress
  | .ok req => (evolutionEvaluateCertificateTransferJson req).compress

end LeanPoo.FFI
