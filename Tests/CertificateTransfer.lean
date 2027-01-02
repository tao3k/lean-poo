-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.CertificateTransfer
import LeanPoo.FFI.CertificateTransferExports

/-!
  # Tests for Proof-Certificate Transfer & Selective Re-Verification Gate
    (`Tests.CertificateTransfer`)

  Verifies:
  1. Valid certificate transfer for unchanged `preserved` obligations + fresh
     non-vacuous re-proofs for `invalidated` & `newlyRequired` obligations
     yields `.admitted` and mints the complete `nextLedger`.
  2. Forged/stale digest mismatch on a `preserved` obligation fails closed as
     `.rejectedStaleCertificate` with empty `nextLedger` and Data JSON guide.
  3. Missing re-proof or vacuous (`soundnessAdmitted = false`) receipt on an
     `invalidated` / `newlyRequired` obligation fails closed as
     `.rejectedMissingReproof` with pure Data JSON `ReproofObligationGuide`.
  4. Direct `expectedObligationsFromDiff` + 33rd FFI
     (`exportEvolutionEvaluateCertificateTransfer`) roundtrip.
  5. `#print axioms` audit on all 5 constructive zero-SMT kernel theorems.
-/

namespace LeanPoo.Tests.CertificateTransfer

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

private def priorLedgerFixture : List CertificateLedgerEntry :=
  [ { obligationId := "base-alpha"
      kind := .base
      bindingDigest := "sha256:base-alpha-v1"
      theoremRef := "Proj.BaseAlpha.sound"
      kernelHash := "lean4-kernel:abc111" },
    { obligationId := "mixin-unchanged"
      kind := .mixin
      bindingDigest := "sha256:mix-unchanged-v1"
      theoremRef := "Proj.MixinUnchanged.sound"
      kernelHash := "lean4-kernel:abc222" },
    { obligationId := "mixin-mutated"
      kind := .mixin
      bindingDigest := "sha256:mix-mutated-v1"
      theoremRef := "Proj.MixinMutated.sound_v1"
      kernelHash := "lean4-kernel:abc333" } ]

private def impactDiffFixture : ObligationImpactDiff :=
  { fromGeneration := 1
    toGeneration := 2
    preservedBases := ["base-alpha"]
    invalidatedBases := []
    newlyRequiredBases := []
    preservedMixins := ["mixin-unchanged"]
    invalidatedMixins := ["mixin-mutated"]
    newlyRequiredMixins := ["mixin-added"] }

private def nextDigestsOk : Json :=
  Json.mkObj
    [ ("base-alpha", .str "sha256:base-alpha-v1"),
      ("mixin-unchanged", .str "sha256:mix-unchanged-v1"),
      ("mixin-mutated", .str "sha256:mix-mutated-v2"),
      ("mixin-added", .str "sha256:mix-added-v1") ]

private def reproofsOk : List ReproofReceipt :=
  [ { obligationId := "mixin-mutated"
      kind := .mixin
      bindingDigest := "sha256:mix-mutated-v2"
      theoremRef := "Proj.MixinMutated.sound_v2"
      kernelHash := "lean4-kernel:def444"
      soundnessAdmitted := true },
    { obligationId := "mixin-added"
      kind := .mixin
      bindingDigest := "sha256:mix-added-v1"
      theoremRef := "Proj.MixinAdded.sound_v1"
      kernelHash := "lean4-kernel:def555"
      soundnessAdmitted := true } ]

-- 1. Positive: full selective transfer + fresh non-vacuous re-proof admitted
#guard
  let expected := expectedObligationsFromDiff impactDiffFixture nextDigestsOk
  match evaluateCertificateTransferE "proj-cert-ok" 1 2 priorLedgerFixture expected reproofsOk with
  | .ok v =>
      v.status == .admitted && v.isAdmitted &&
      v.transferredObligations == ["base-alpha", "mixin-unchanged"] &&
      v.reprovedObligations == ["mixin-mutated", "mixin-added"] &&
      v.staleGuides.isEmpty && v.missingReproofGuides.isEmpty &&
      v.nextLedger.length == 4
  | .error _ => false

-- 2. Negative: drifted/forged bindingDigest on a `preserved` obligation fails closed
#guard
  let driftedDigests := Json.mkObj
    [ ("base-alpha", .str "sha256:base-alpha-v1"),
      ("mixin-unchanged", .str "sha256:mix-unchanged-TAMPERED"),
      ("mixin-mutated", .str "sha256:mix-mutated-v2"),
      ("mixin-added", .str "sha256:mix-added-v1") ]
  let expected := expectedObligationsFromDiff impactDiffFixture driftedDigests
  match evaluateCertificateTransferE "proj-cert-stale" 1 2 priorLedgerFixture expected reproofsOk with
  | .ok v =>
      v.status == .rejectedStaleCertificate && !v.isAdmitted &&
      v.staleGuides.length == 1 && v.nextLedger.isEmpty
  | .error _ => false

-- 3. Negative: vacuous (`soundnessAdmitted = false`) re-proof fails closed as missing reproof
#guard
  let vacuousReproofs : List ReproofReceipt :=
    [ { obligationId := "mixin-mutated"
        kind := .mixin
        bindingDigest := "sha256:mix-mutated-v2"
        theoremRef := "Proj.MixinMutated.vacuous"
        kernelHash := "lean4-kernel:def444"
        soundnessAdmitted := false },
      { obligationId := "mixin-added"
        kind := .mixin
        bindingDigest := "sha256:mix-added-v1"
        theoremRef := "Proj.MixinAdded.sound_v1"
        kernelHash := "lean4-kernel:def555"
        soundnessAdmitted := true } ]
  let expected := expectedObligationsFromDiff impactDiffFixture nextDigestsOk
  match evaluateCertificateTransferE "proj-cert-vacuous" 1 2 priorLedgerFixture expected vacuousReproofs with
  | .ok v =>
      v.status == .rejectedMissingReproof && !v.isAdmitted &&
      v.missingReproofGuides.length == 1 && v.nextLedger.isEmpty
  | .error _ => false

-- 4. 33rd FFI JSON roundtrip (both admitted and fail-closed)
#guard
  let req := Json.mkObj
    [ ("projectId", .str "proj-ffi-cert"),
      ("fromGeneration", .num 1),
      ("toGeneration", .num 2),
      ("priorLedger", .arr (priorLedgerFixture.map CertificateLedgerEntry.toJson).toArray),
      ("obligationDiff", impactDiffFixture.toJson),
      ("bindingDigests", nextDigestsOk),
      ("reproofReceipts", .arr #[
        Json.mkObj
          [ ("obligationId", .str "mixin-mutated"),
            ("kind", .str "mixin"),
            ("bindingDigest", .str "sha256:mix-mutated-v2"),
            ("theoremRef", .str "Proj.MixinMutated.sound_v2"),
            ("kernelHash", .str "lean4-kernel:def444"),
            ("soundnessAdmitted", .bool true) ],
        Json.mkObj
          [ ("obligationId", .str "mixin-added"),
            ("kind", .str "mixin"),
            ("bindingDigest", .str "sha256:mix-added-v1"),
            ("theoremRef", .str "Proj.MixinAdded.sound_v1"),
            ("kernelHash", .str "lean4-kernel:def555"),
            ("soundnessAdmitted", .bool true) ] ]) ]
  let resp := exportEvolutionEvaluateCertificateTransfer req.compress
  (resp.splitOn "\"ok\":true").length > 1 &&
  (resp.splitOn "\"admitted\":true").length > 1 &&
  (resp.splitOn "\"leanpoo.certificate-transfer-verdict.v1\"").length > 1

#print axioms LeanPoo.Evolution.classifyCertificateTransfer_rejects_stale_certificate
#print axioms LeanPoo.Evolution.classifyCertificateTransfer_rejects_missing_reproof
#print axioms LeanPoo.Evolution.classifyCertificateTransfer_admitted_complete
#print axioms LeanPoo.Evolution.isValidPriorTransfer_sound
#print axioms LeanPoo.Evolution.isValidFreshReproof_requires_non_vacuity

end LeanPoo.Tests.CertificateTransfer
