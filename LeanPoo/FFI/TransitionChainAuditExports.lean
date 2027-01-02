-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.TransitionChainAudit

/-!
  # Zero-CLI C11 / JSON FFI Export for Inductive Multi-Generation Transition
    Chain Certifier (`LeanPoo.FFI.TransitionChainAuditExports`)

  Exposes `leanpoo_ffi_evolution_verify_transition_chain` (35th C11/Bun FFI).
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
  | .ok _ => .error s!"evolution.transition_chain: field '{k}' must be JSON array"

private def asOptStrListE (req : Json) (k : String) : Except String (List String) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"evolution.transition_chain: field '{k}' must be string array: {e}"

private def reqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjValAs? String k with
  | .ok s => .ok s
  | .error e => .error s!"{ctx}: missing '{k}': {e}"

private def reqNatE (j : Json) (k ctx : String) : Except String Nat :=
  match j.getObjValAs? Nat k with
  | .ok n => .ok n
  | .error e => .error s!"{ctx}: missing Nat '{k}': {e}"

private def decodeChainLedgerEntryE (j : Json) (ctx : String) :
    Except String CertificateLedgerEntry := do
  let oid ← reqStrE j "obligationId" ctx
  let kindStr ← reqStrE j "kind" ctx
  let kind ← decodeObligationKindE kindStr ctx
  let digest ← reqStrE j "bindingDigest" ctx
  let thmRef ← reqStrE j "theoremRef" ctx
  let kHash ← reqStrE j "kernelHash" ctx
  .ok { obligationId := oid, kind, bindingDigest := digest, theoremRef := thmRef, kernelHash := kHash }

private def decodeChainStepE (j : Json) : Except String TransitionChainStep := do
  let fromGen ← reqNatE j "fromGeneration" "transitionChain.step"
  let toGen ← reqNatE j "toGeneration" "transitionChain.step"
  let statusStr ← reqStrE j "status" "transitionChain.step"
  let status ← decodeGenerationTransitionStatusE statusStr "transitionChain.step"
  let rawPrior ← asOptJsonListE j "priorLedger"
  let priorLedger ← rawPrior.mapM (fun e => decodeChainLedgerEntryE e "transitionChain.step.priorLedger")
  let rawNext ← asOptJsonListE j "nextLedger"
  let nextLedger ← rawNext.mapM (fun e => decodeChainLedgerEntryE e "transitionChain.step.nextLedger")
  let transferred ← asOptStrListE j "transferredObligations"
  let reproved ← asOptStrListE j "reprovedObligations"
  let bases ← asOptStrListE j "inheritedBases"
  let mixins ← asOptStrListE j "adoptedMixins"
  .ok {
    fromGeneration := fromGen
    toGeneration := toGen
    status
    priorLedger
    nextLedger
    transferredObligations := transferred
    reprovedObligations := reproved
    inheritedBases := bases
    adoptedMixins := mixins }

@[export leanpoo_ffi_evolution_verify_transition_chain_json]
def evolutionVerifyTransitionChainJson (req : Json) : Json :=
  let parsed : Except String TransitionChainVerdict := do
    let projectId ← reqStrE req "projectId" "evolution.transition_chain"
    let genesisGeneration := (req.getObjValAs? Nat "genesisGeneration").toOption.getD 0
    let rawGenesis ← asOptJsonListE req "genesisLedger"
    let genesisLedger ← rawGenesis.mapM (fun e => decodeChainLedgerEntryE e "evolution.transition_chain.genesisLedger")
    let rawSteps ← asOptJsonListE req "steps"
    let steps ← rawSteps.mapM decodeChainStepE
    verifyTransitionChainE projectId genesisGeneration genesisLedger steps "evolution-transition-chain-ffi"
  match parsed with
  | .error e => asErrJson e
  | .ok verdict =>
      asOkJson
        [ ("certified", .bool verdict.isCertified),
          ("verdict", verdict.toJson) ]

@[export leanpoo_ffi_evolution_verify_transition_chain]
def exportEvolutionVerifyTransitionChain (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (asErrJson e).compress
  | .ok req => (evolutionVerifyTransitionChainJson req).compress

end LeanPoo.FFI
