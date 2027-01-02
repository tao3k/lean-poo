-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.CrossGenerationClosure
import LeanPoo.FFI.CrossGenerationClosureExports

/-!
  # Tests for Indivisible Atomic Cross-Generation Transition Certifier
    (`Tests.CrossGenerationClosure`)

  Verifies:
  1. Built-in slot override fails closed as `.rejectedBuiltInSlotOverride` (`nextLedger = []`).
  2. Adaptive scope failure (uncovered trigger) fails closed as `.rejectedBaseOrScope`.
  3. Kernel-computed `diffMixinObligations` catches a newly required mixin missing its
     re-proof receipt and fails closed as `.rejectedCertificateTransfer`.
  4. Forged/drifted `bindingDigest` on a preserved base fails closed as
     `.rejectedCertificateTransfer` (`nextLedger = []`).
  5. Full atomic Gen 1 -> Gen 2 transition succeeds with `certified = true`,
     `nextState = some`, and exact `nextLedger` closure.
  6. Axiom hygiene (`#print axioms`) on all 5 constructive zero-SMT theorems.
-/

namespace Tests.CrossGenerationClosure

open Lean (Json)
open LeanPoo.Verification
open LeanPoo.Evolution
open LeanPoo.FFI

private def capSlotExt : Json :=
  Json.mkObj
    [ ("requiredSlots+", .arr #[.str "reasoner-a"]),
      ("slotSpecs", Json.mkObj
        [ ("reasoner-a", Json.mkObj
            [ ("whenToUse", .str "Enable primary deductive reasoner on state transitions."),
              ("mandatoryTriggers", .arr #[.str "state-transition"]),
              ("requiredObligations", .arr #[.str "record-lineage"]),
              ("entrypoints", .arr #[.str "LeanPoo.Evolution"]),
              ("minimalTemplate", Json.mkObj
                [ ("mode", .str "enabled"),
                  ("rationale", .str "<why reasoner-a is needed>"),
                  ("targetHazards", .arr #[.str "<hazard>"]),
                  ("providedObligations", .arr #[.str "record-lineage"]) ]),
              ("hardChecksEnforced", .arr #[.str "no-omitted-slot"]) ]) ]) ]

private def baseAlpha : BasePrototypeSpec :=
  { baseId := "base-alpha"
    description := "Generic transition base"
    prototype := Json.mkObj
      [ ("$sealed", .arr #[.str "atomicCommit"]),
        ("atomicCommit", .bool true),
        ("activeInvariants+", .arr #[.str "alpha-core"]) ] }

private def mixinNi : MixinSlotSpec :=
  { mixinId := "mixin-ni"
    description := "Non-interference mixin"
    whenToAdopt := "Multi-domain isolation"
    mandatoryTriggers := ["domain-isolation"]
    requiredSlots := ["securityLattice"]
    reasoningPrompts := ["Name the lattice."]
    guideTemplate := Json.mkObj
      [ ("mode", .str "adopted"),
        ("reasoning", .str "<why non-interference is needed>"),
        ("boundSlots", Json.mkObj [("securityLattice", .str "<lattice>")]) ]
    prototype := Json.mkObj [("activeInvariants+", .arr #[.str "ni-preserved"])] }

private def mixinMig : MixinSlotSpec :=
  { mixinId := "mixin-mig"
    description := "Migration witness mixin"
    whenToAdopt := "Schema upgrade"
    mandatoryTriggers := ["schema-upgrade"]
    requiredSlots := ["migrationWitness"]
    reasoningPrompts := ["Provide upgrade witness."]
    guideTemplate := Json.mkObj
      [ ("mode", .str "adopted"),
        ("reasoning", .str "<why migration witness is needed>"),
        ("boundSlots", Json.mkObj [("migrationWitness", .str "<witness>")]) ]
    prototype := Json.mkObj [("activeInvariants+", .arr #[.str "mig-witness"])] }

private def baseSelf : BaseContractSelf :=
  { builtInCapabilitySlots := ["reasoner-a"]
    builtInCapabilityExtensions := [capSlotExt]
    builtInBases := [baseAlpha]
    builtInSoundnessExtensions := [] }

private def priorGen1 : MixinGenerationState :=
  { generation := 1
    inheritedBases := ["base-alpha"]
    adoptedMixins := ["mixin-ni"]
    mergedPrototype := Json.mkObj [("activeInvariants", .arr #[.str "alpha-core", .str "ni-preserved"])] }

private def niBindingV1 : Json :=
  Json.mkObj
    [ ("mode", .str "adopted"),
      ("reasoning", .str "Domain isolation is active with lattice L0."),
      ("boundSlots", Json.mkObj [("securityLattice", .str "L0")]) ]

private def migBindingV2 : Json :=
  Json.mkObj
    [ ("mode", .str "adopted"),
      ("reasoning", .str "Schema migration witness W2 verified."),
      ("boundSlots", Json.mkObj [("migrationWitness", .str "W2")]) ]

private def priorBindings1 : Json :=
  Json.mkObj [("mixin-ni", niBindingV1)]

private def priorLedger1 : List CertificateLedgerEntry :=
  [ { obligationId := "base-alpha", kind := .base, bindingDigest := "sha256:alpha-v1",
      theoremRef := "Proj.Alpha.v1", kernelHash := "lean4:k1" },
    { obligationId := "mixin-ni", kind := .mixin, bindingDigest := "sha256:ni-v1",
      theoremRef := "Proj.Ni.v1", kernelHash := "lean4:k1" } ]

private def okCapDecisions : Json :=
  Json.mkObj
    [ ("reasoner-a", Json.mkObj
        [ ("mode", .str "enabled"),
          ("rationale", .str "Enabled deductive reasoner with full lineage tracking."),
          ("targetHazards", .arr #[.str "floor-weakening"]),
          ("providedObligations", .arr #[.str "record-lineage"]) ]) ]

private def okSoundClaim : Json :=
  Json.mkObj
    [ ("targetId", .str "proj-atomic"),
      ("premiseWitnessCount", .num 2),
      ("uninhabitedPremises", .arr #[]),
      ("mutantRefutationCount", .num 2),
      ("hostDifferentialMismatches", .num 0),
      ("providedWitnessClasses", .arr #[]) ]

private def mkNextProposal
    (extraCapExts : List Json := [])
    (extraTriggers : List String := [])
    (nextMixinDecs : Json := Json.mkObj [("mixin-ni", niBindingV1), ("mixin-mig", migBindingV2)]) :
    AdaptiveScopeProposal :=
  { baseProposal :=
      { projectId := "proj-atomic"
        capabilityExtensions := extraCapExts
        capabilityDecisions := okCapDecisions
        selectedBases := ["base-alpha"]
        observedTriggers := ["state-transition", "domain-isolation", "schema-upgrade"] ++ extraTriggers
        verifiedTheorems := []
        mixinDecisions := nextMixinDecs
        specialization := Json.mkObj [("activeInvariants+", .arr #[.str "proj-spec-v2"])]
        soundnessExtensions := []
        soundnessClaim := okSoundClaim }
    baseTriggerCoverage := [{ baseId := "base-alpha", coveredTriggers := ["state-transition"] }]
    specializedCoverages := [] }

private def digestsV2 : Json :=
  Json.mkObj
    [ ("base-alpha", .str "sha256:alpha-v1"),
      ("mixin-ni", .str "sha256:ni-v1"),
      ("mixin-mig", .str "sha256:mig-v2") ]

private def reproofsV2 : List ReproofReceipt :=
  [ { obligationId := "mixin-mig", kind := .mixin, bindingDigest := "sha256:mig-v2",
      theoremRef := "Proj.Mig.v2", kernelHash := "lean4:k2", soundnessAdmitted := true } ]

-- 1. Built-in slot override fails closed atomically
#guard
  let badExt := Json.mkObj [("slotSpecs", Json.mkObj [("reasoner-a", Json.mkObj [])])]
  match certifyDownstreamTransitionE baseSelf [mixinNi, mixinMig] priorGen1 priorBindings1
          priorLedger1 (mkNextProposal (extraCapExts := [badExt])) digestsV2 [] reproofsV2 with
  | .ok v =>
      v.status == .rejectedBuiltInSlotOverride && !v.isCertified &&
      v.builtInSlotOverrideDetected && v.nextState.isNone && v.nextLedger.isEmpty
  | .error _ => false

-- 2. Uncovered trigger fails closed as .rejectedBaseOrScope
#guard
  match certifyDownstreamTransitionE baseSelf [mixinNi, mixinMig] priorGen1 priorBindings1
          priorLedger1 (mkNextProposal (extraTriggers := ["unhandled-trigger"])) digestsV2 [] reproofsV2 with
  | .ok v =>
      v.status == .rejectedBaseOrScope && !v.isCertified &&
      v.nextState.isNone && v.nextLedger.isEmpty
  | .error _ => false

-- 3. Kernel-computed diff catches missing reproof for newly required mixin-mig
#guard
  match certifyDownstreamTransitionE baseSelf [mixinNi, mixinMig] priorGen1 priorBindings1
          priorLedger1 (mkNextProposal) digestsV2 [] [] with
  | .ok v =>
      v.status == .rejectedCertificateTransfer && !v.isCertified &&
      v.nextState.isNone && v.nextLedger.isEmpty
  | .error _ => false

-- 4. Forged stale digest on preserved base-alpha fails closed
#guard
  let forgedDigests := Json.mkObj
    [ ("base-alpha", .str "sha256:forged-v9"),
      ("mixin-ni", .str "sha256:ni-v1"),
      ("mixin-mig", .str "sha256:mig-v2") ]
  match certifyDownstreamTransitionE baseSelf [mixinNi, mixinMig] priorGen1 priorBindings1
          priorLedger1 (mkNextProposal) forgedDigests [] reproofsV2 with
  | .ok v =>
      v.status == .rejectedCertificateTransfer && !v.isCertified &&
      v.nextState.isNone && v.nextLedger.isEmpty
  | .error _ => false

-- 5. Full atomic Gen 1 -> Gen 2 closure succeeds and mints certified nextLedger (3 entries)
#guard
  match certifyDownstreamTransitionE baseSelf [mixinNi, mixinMig] priorGen1 priorBindings1
          priorLedger1 (mkNextProposal) digestsV2 [] reproofsV2 with
  | .ok v =>
      v.status == .certified && v.isCertified &&
      v.nextState.isSome && v.nextLedger.length == 3
  | .error _ => false

#print axioms LeanPoo.Evolution.classifyGenerationTransition_rejects_override
#print axioms LeanPoo.Evolution.classifyGenerationTransition_rejects_scope_failure
#print axioms LeanPoo.Evolution.classifyGenerationTransition_rejects_transfer_failure
#print axioms LeanPoo.Evolution.classifyGenerationTransition_certified_complete
#print axioms LeanPoo.Evolution.classifyGenerationTransition_certified_zero_gaps

end Tests.CrossGenerationClosure
