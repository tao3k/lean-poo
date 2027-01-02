-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.TransitionChainAudit
import LeanPoo.FFI.TransitionChainAuditExports

/-!
  # Inductive Multi-Generation Transition Chain Tests (`Tests.TransitionChainAudit`)

  Verifies:
  1. Empty trajectory fails closed as `.rejectedEmptyChain`.
  2. Uncertified hop fails closed as `.rejectedUncertifiedHop` pinning exact `hopIndex`.
  3. Generation index skip fails closed as `.rejectedGenerationGap`.
  4. Out-of-band inter-hop ledger tampering (dropped/drifted obligation) fails
     closed as `.rejectedLedgerTamper`.
  5. Unprovenanced forged entry in `nextLedger` fails closed as
     `.rejectedUnprovenancedEntry`.
  6. Multi-hop `Gen 1 -> Gen 2 -> Gen 3` chain certifies cleanly via both pure
     Lean API and the 35th C11/Bun FFI (`exportEvolutionVerifyTransitionChain`).
  7. All six kernel theorems depend only on standard Lean axioms (`0 sorryAx`,
     `0 native_decide`, `0 Lean.ofReduceBool`).
-/

namespace Tests.TransitionChainAudit

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def baseEntryV1 : CertificateLedgerEntry :=
  { obligationId := "base-alpha"
    kind := .base
    bindingDigest := "sha256:alpha-v1"
    theoremRef := "Proj.Alpha.v1"
    kernelHash := "lean4:k1" }

private def mixinNiV1 : CertificateLedgerEntry :=
  { obligationId := "mixin-ni"
    kind := .mixin
    bindingDigest := "sha256:ni-v1"
    theoremRef := "Proj.Ni.v1"
    kernelHash := "lean4:k1" }

private def mixinMigV2 : CertificateLedgerEntry :=
  { obligationId := "mixin-mig"
    kind := .mixin
    bindingDigest := "sha256:mig-v2"
    theoremRef := "Proj.Mig.v2"
    kernelHash := "lean4:k2" }

private def mixinNiV3 : CertificateLedgerEntry :=
  { obligationId := "mixin-ni"
    kind := .mixin
    bindingDigest := "sha256:ni-v3"
    theoremRef := "Proj.Ni.v3"
    kernelHash := "lean4:k3" }

private def genesisLedger : List CertificateLedgerEntry :=
  [baseEntryV1, mixinNiV1]

private def ledgerGen2 : List CertificateLedgerEntry :=
  [baseEntryV1, mixinNiV1, mixinMigV2]

private def ledgerGen3 : List CertificateLedgerEntry :=
  [baseEntryV1, mixinNiV3, mixinMigV2]

private def step1To2 : TransitionChainStep :=
  { fromGeneration := 1
    toGeneration := 2
    status := .certified
    priorLedger := genesisLedger
    nextLedger := ledgerGen2
    transferredObligations := ["base-alpha", "mixin-ni"]
    reprovedObligations := ["mixin-mig"]
    inheritedBases := ["base-alpha"]
    adoptedMixins := ["mixin-ni", "mixin-mig"] }

private def step2To3 : TransitionChainStep :=
  { fromGeneration := 2
    toGeneration := 3
    status := .certified
    priorLedger := ledgerGen2
    nextLedger := ledgerGen3
    transferredObligations := ["base-alpha", "mixin-mig"]
    reprovedObligations := ["mixin-ni"]
    inheritedBases := ["base-alpha"]
    adoptedMixins := ["mixin-ni", "mixin-mig"] }

-- 1. Empty chain rejected
#guard
  match verifyTransitionChainE "chain-proj" 1 genesisLedger [] with
  | .ok v => v.status == .rejectedEmptyChain && !v.isCertified && v.finalLedger.isEmpty
  | .error _ => false

-- 2. Uncertified second hop rejected with hopIndex = 1
#guard
  let badStep2 : TransitionChainStep := { step2To3 with status := .rejectedCertificateTransfer }
  match verifyTransitionChainE "chain-proj" 1 genesisLedger [step1To2, badStep2] with
  | .ok v =>
      v.status == .rejectedUncertifiedHop && !v.isCertified && v.finalLedger.isEmpty &&
      (match v.firstBreak with | some d => d.hopIndex == 1 | none => false)
  | .error _ => false

-- 3. Generation skip (2 -> 4) rejected as rejectedGenerationGap
#guard
  let skipStep2 : TransitionChainStep := { step2To3 with toGeneration := 4 }
  match verifyTransitionChainE "chain-proj" 1 genesisLedger [step1To2, skipStep2] with
  | .ok v =>
      v.status == .rejectedGenerationGap && !v.isCertified && v.finalLedger.isEmpty &&
      (match v.firstBreak with | some d => d.hopIndex == 1 | none => false)
  | .error _ => false

-- 4. Inter-hop ledger tamper (dropping mixin-mig before hop 2) fails closed
#guard
  let tamperedStep2 : TransitionChainStep := { step2To3 with priorLedger := [baseEntryV1, mixinNiV1] }
  match verifyTransitionChainE "chain-proj" 1 genesisLedger [step1To2, tamperedStep2] with
  | .ok v =>
      v.status == .rejectedLedgerTamper && !v.isCertified && v.finalLedger.isEmpty &&
      (match v.firstBreak with
       | some d => d.hopIndex == 1 && d.offendingObligations == ["mixin-mig"]
       | none => false)
  | .error _ => false

-- 5. Unprovenanced forged entry in nextLedger fails closed
#guard
  let forgedEntry : CertificateLedgerEntry :=
    { obligationId := "mixin-ghost", kind := .mixin,
      bindingDigest := "sha256:ghost", theoremRef := "Proj.Ghost", kernelHash := "lean4:k9" }
  let forgedStep2 : TransitionChainStep :=
    { step2To3 with nextLedger := ledgerGen3 ++ [forgedEntry] }
  match verifyTransitionChainE "chain-proj" 1 genesisLedger [step1To2, forgedStep2] with
  | .ok v =>
      v.status == .rejectedUnprovenancedEntry && !v.isCertified && v.finalLedger.isEmpty &&
      (match v.firstBreak with
       | some d => d.hopIndex == 1 && d.offendingObligations == ["mixin-ghost"]
       | none => false)
  | .error _ => false

-- 6. Clean Gen 1 -> Gen 2 -> Gen 3 multi-hop trajectory certifies completely
#guard
  match verifyTransitionChainE "chain-proj" 1 genesisLedger [step1To2, step2To3] with
  | .ok v =>
      v.status == .certified && v.isCertified &&
      v.genesisGeneration == 1 && v.finalGeneration == 3 &&
      v.hopCount == 2 && v.provenanceAttestedCount == 3 &&
      v.finalLedger == ledgerGen3 && v.firstBreak.isNone
  | .error _ => false

-- 7. Live JSON FFI roundtrip (`exportEvolutionVerifyTransitionChain`)
private def stepToJson (s : TransitionChainStep) : Json :=
  Json.mkObj
    [ ("fromGeneration", Lean.toJson s.fromGeneration),
      ("toGeneration", Lean.toJson s.toGeneration),
      ("status", .str s.status.tag),
      ("priorLedger", .arr (s.priorLedger.map CertificateLedgerEntry.toJson).toArray),
      ("nextLedger", .arr (s.nextLedger.map CertificateLedgerEntry.toJson).toArray),
      ("transferredObligations", .arr (s.transferredObligations.map Json.str).toArray),
      ("reprovedObligations", .arr (s.reprovedObligations.map Json.str).toArray),
      ("inheritedBases", .arr (s.inheritedBases.map Json.str).toArray),
      ("adoptedMixins", .arr (s.adoptedMixins.map Json.str).toArray) ]

#guard
  let req := Json.mkObj
    [ ("projectId", .str "chain-ffi"),
      ("genesisGeneration", .num 1),
      ("genesisLedger", .arr (genesisLedger.map CertificateLedgerEntry.toJson).toArray),
      ("steps", .arr #[stepToJson step1To2, stepToJson step2To3]) ]
  let resp := exportEvolutionVerifyTransitionChain req.compress
  (resp.splitOn "\"certified\":true").length > 1 &&
  (resp.splitOn "\"finalGeneration\":3").length > 1 &&
  (resp.splitOn "\"provenanceAttestedCount\":3").length > 1

#print axioms verifyTransitionChain_rejects_empty
#print axioms verifyStepsAux_rejects_uncertified_head
#print axioms verifyStepsAux_rejects_generation_gap_head
#print axioms verifyStepsAux_rejects_ledger_tamper_head
#print axioms verifyStepsAux_ok_inductive_sound
#print axioms verifyTransitionChain_certified_complete

end Tests.TransitionChainAudit
