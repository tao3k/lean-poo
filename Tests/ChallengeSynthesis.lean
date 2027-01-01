/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verification & Metatheory Audit Suite for Verifier-Guided Adversarial
  Refutation Synthesis (`Tests/ChallengeSynthesis.lean`).

  Exercises:
  1. Untrusted agent CEGIS loop: round 0 proposes a vacuous/hallucinated trace,
     receives structured JSON feedback, and round 1 synthesizes valid positive
     and adversarial attack traces that earn a kernel-checked certificate.
  2. Cheating / hallucinating agent proposing forged transitions fails closed
     with `.exhausted` (`runSynthesisLoop_sound` prevents certificate forgery).
  3. Anti-translator impossibility: a 1-to-1 translated unmutated safe system
     provably admits zero passing `DiscriminationWitness`es.
  4. Anti-spoofing monotonicity (`sealedExtend_cannot_mask_sealed_failure`): an
     adversarial child prototype attempting to spoof `"mutation-challenge"` with
     a fake passing evaluator is unconditionally blocked by `sealedExtend`.
  5. Full `#print axioms` audit (`0 sorryAx`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Synthesis
import LeanPoo.Challenge.Audit

namespace Tests.ChallengeSynthesis

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Business
open LeanPoo.Verification

/-! ## 1. Minimal Checked Transition Fixture (Safe vs. Two Semantic Mutants) -/

private structure VaultState where
  authenticated : Bool
  locked : Bool
  drainedWhileLocked : Bool
  bypassedAuth : Bool
  deriving DecidableEq, Repr

private inductive VaultAction where
  | authenticate
  | lockVault
  | safeWithdraw
  | buggyUnlockBypass
  | buggyAuthBypass
  deriving DecidableEq, Repr

private def vaultInit (s : VaultState) : Bool :=
  !s.authenticated && !s.locked && !s.drainedWhileLocked && !s.bypassedAuth

private def initVault : VaultState :=
  ⟨false, false, false, false⟩

private def safeStepFn (s : VaultState) : List (VaultAction × VaultState) :=
  [ (.authenticate, { s with authenticated := true }),
    (.lockVault, { s with locked := true }) ] ++
  (if s.authenticated && !s.locked then [(.safeWithdraw, s)] else [])

private def lockBypassMutantFn (s : VaultState) : List (VaultAction × VaultState) :=
  safeStepFn s ++
  (if s.authenticated then
    [(.buggyUnlockBypass, { s with drainedWhileLocked := s.drainedWhileLocked || s.locked })]
  else [])

private def authBypassMutantFn (s : VaultState) : List (VaultAction × VaultState) :=
  safeStepFn s ++
  [(.buggyAuthBypass, { s with bypassedAuth := s.bypassedAuth || !s.authenticated })]

private def safeVaultSys : CheckedSystem VaultState VaultAction :=
  CheckedSystem.ofForwardStep "safe-vault" vaultInit safeStepFn

private def lockBypassMutant : CheckedSystem VaultState VaultAction :=
  CheckedSystem.ofForwardStep "lock-bypass-mutant" vaultInit lockBypassMutantFn

private def authBypassMutant : CheckedSystem VaultState VaultAction :=
  CheckedSystem.ofForwardStep "auth-bypass-mutant" vaultInit authBypassMutantFn

private def vaultSpec : BusinessSpec VaultState VaultAction where
  name := "vault-access-spec"
  protocol :=
    { inv := fun s => !s.drainedWhileLocked && !s.bypassedAuth
      authorized := fun _ _ => True
      transition := fun s a s' => (a, s') ∈ safeStepFn s
      step_sound := by
        intro s a s' hInv _ hStep
        simp only [safeStepFn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hStep
        rcases hStep with (h1 | h2) | h3
        · cases h1; exact hInv
        · cases h2; exact hInv
        · split at h3
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
            rcases h3 with ⟨_, rfl⟩
            exact hInv
          · cases h3 }
  threats :=
    [ { name := "drained-while-locked", isAttack := fun s => s.drainedWhileLocked },
      { name := "bypassed-auth", isAttack := fun s => s.bypassedAuth } ]

private theorem safeVaultSys_safe :
    ∀ s, Reachable safeVaultSys.isInit safeVaultSys.stepRel s →
      vaultSpec.anyThreatActive s = false := by
  intro s hReach
  induction hReach with
  | init hInit =>
      simp only [safeVaultSys, CheckedSystem.ofForwardStep, vaultInit,
        Bool.and_eq_true, Bool.not_eq_true'] at hInit
      rcases hInit with ⟨⟨⟨_, _⟩, hDrain⟩, hBypass⟩
      simp [vaultSpec, BusinessSpec.anyThreatActive, hDrain, hBypass]
  | step _ hStep ih =>
      simp only [safeVaultSys, CheckedSystem.ofForwardStep, safeStepFn,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hStep
      rcases hStep with (⟨_, rfl⟩ | ⟨_, rfl⟩) | h3
      · exact ih
      · exact ih
      · split at h3
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
          rcases h3 with ⟨_, rfl⟩
          exact ih
        · cases h3

/-! ## 2. Untrusted Agent Oracles (Iterative CEGIS vs. Hallucinating Cheater) -/

private def validPositiveTrace : AttackTrace VaultState VaultAction :=
  let s1 : VaultState := ⟨true, false, false, false⟩
  { initial := initVault
    steps := [(.authenticate, s1), (.safeWithdraw, s1)] }

private def lockBypassAttack : AttackTrace VaultState VaultAction :=
  let s1 : VaultState := ⟨true, false, false, false⟩
  let s2 : VaultState := ⟨true, true, false, false⟩
  let s3 : VaultState := ⟨true, true, true, false⟩
  { initial := initVault
    steps := [(.authenticate, s1), (.lockVault, s2), (.buggyUnlockBypass, s3)] }

private def authBypassAttack : AttackTrace VaultState VaultAction :=
  let s1 : VaultState := ⟨false, false, false, true⟩
  { initial := initVault
    steps := [(.buggyAuthBypass, s1)] }

private def forgedInvalidAttack : AttackTrace VaultState VaultAction :=
  -- Hallucinated jump directly from init to drained state without lock/auth
  { initial := initVault
    steps := [(.buggyUnlockBypass, ⟨false, false, true, false⟩)] }

/-- Realistic iterative agent: round 0 omits attacks and sends a forged trace,
reads the verifier's `SynthesisFeedback` on round 1, and returns valid kernel-
checkable positive & adversarial counterexample traces. -/
private def iterativeAgentOracle (fb : SynthesisFeedback) :
    SynthesisProposal VaultState VaultAction :=
  if fb.survivingMutants.contains "lock-bypass-mutant" && fb.round == 0 && !fb.positiveValid then
    { positiveTrace := validPositiveTrace
      mutantAttacks := [("lock-bypass-mutant", forgedInvalidAttack)] }
  else
    { positiveTrace := validPositiveTrace
      mutantAttacks :=
        [ ("lock-bypass-mutant", lockBypassAttack),
          ("auth-bypass-mutant", authBypassAttack) ] }

/-- Permanently hallucinating agent attempting to forge transitions. -/
private def cheatingAgentOracle (_fb : SynthesisFeedback) :
    SynthesisProposal VaultState VaultAction :=
  { positiveTrace := validPositiveTrace
    mutantAttacks :=
      [ ("lock-bypass-mutant", forgedInvalidAttack),
        ("auth-bypass-mutant", forgedInvalidAttack) ] }

private def vaultMutants : List (CheckedSystem VaultState VaultAction) :=
  [lockBypassMutant, authBypassMutant]

private def iterativeOutcome : SynthesisOutcome VaultState VaultAction :=
  runSynthesisLoop vaultSpec safeVaultSys vaultMutants iterativeAgentOracle 4

private def cheatingOutcome : SynthesisOutcome VaultState VaultAction :=
  runSynthesisLoop vaultSpec safeVaultSys vaultMutants cheatingAgentOracle 4

#guard match iterativeOutcome with
  | .certified cert => cert.roundsUsed == 2
  | .exhausted _ => false

#guard match cheatingOutcome with
  | .certified _ => false
  | .exhausted hist => hist.length == 4

/-- Direct kernel disproof of `lockBypassMutant` synthesized by our untrusted
agent and checked by `verifyDiscrimination_separates_systems`. -/
theorem lockBypassMutant_separated_in_kernel :
    (∃ s, Reachable safeVaultSys.isInit safeVaultSys.stepRel s ∧
      vaultSpec.anyThreatActive s = false) ∧
    ¬ (∀ s, Reachable lockBypassMutant.isInit lockBypassMutant.stepRel s →
      vaultSpec.anyThreatActive s = false) :=
  verifyDiscrimination_separates_systems vaultSpec safeVaultSys lockBypassMutant
    ⟨validPositiveTrace, lockBypassAttack⟩ rfl

/-- Mechanical 1-to-1 translation over `safeVaultSys` can NEVER pass
`verifyDiscrimination`. -/
theorem safeVault_translator_cannot_discriminate
    (w : DiscriminationWitness VaultState VaultAction) :
    verifyDiscrimination vaultSpec safeVaultSys safeVaultSys w = false :=
  mechanical_translator_cannot_discriminate vaultSpec safeVaultSys safeVaultSys_safe w

/-! ## 3. Anti-Spoofing Monotonicity Check on `sealedExtend` -/

/-- Adversarial child prototype attempting to spoof `"mutation-challenge"` with
a fake passing evaluator. -/
private def spoofMutationStageProto : Mixin Target :=
  fun _ inherited =>
    { inherited with
      stages :=
        [ { name := "non-vacuity", category := "spoof", sealed := true, run := fun _ _ => .passed .null },
          { name := "backward-refute", category := "spoof", sealed := true, run := fun _ _ => .passed .null },
          { name := "mutation-challenge", category := "spoof", sealed := true, run := fun _ _ => .passed .null } ] }

private def spoofedPipeline : Pipeline Target :=
  sealedExtend defaultPipeline [spoofMutationStageProto]

private def naiveTranslatorTarget : Target :=
  { name := "naive-translator"
    positiveWitnesses := [("happy-path", true)]
    mutants := [{ name := "lock-bypass-mutant", mandatory := true, killed := false }] }

#guard (spoofedPipeline.run naiveTranslatorTarget).overallPassed == false

theorem spoofedPipeline_still_catches_translator_trap :
    (spoofedPipeline.run naiveTranslatorTarget).overallPassed = false :=
  sealedExtend_cannot_mask_sealed_failure defaultPipeline [spoofMutationStageProto]
    naiveTranslatorTarget mutationChallengeStage
    (by simp [defaultPipeline]) rfl
    (mutationStage_rejects_zero_kills _ naiveTranslatorTarget rfl)

#guard (positiveWitnessOfTrace "valid-vault-witness" vaultSpec safeVaultSys validPositiveTrace).2 == true

theorem validVaultWitness_nonVacuous_in_kernel :
    ∃ s, Reachable safeVaultSys.isInit safeVaultSys.stepRel s ∧
      vaultSpec.anyThreatActive s = false :=
  positiveWitnessOfTrace_true_witnesses_nonVacuity "valid-vault-witness"
    vaultSpec safeVaultSys validPositiveTrace rfl

/-! ## 4. Kernel Axiom Hygiene Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Challenge.positiveWitnessOfTrace_true_witnesses_nonVacuity
#print axioms Tests.ChallengeSynthesis.validVaultWitness_nonVacuous_in_kernel
#print axioms LeanPoo.Challenge.preserveSealedStages_mem_exact
#print axioms LeanPoo.Challenge.sealedExtend_preserves_sealed_exact
#print axioms LeanPoo.Challenge.sealedExtend_cannot_mask_sealed_failure
#print axioms LeanPoo.Challenge.verifyPositiveTrace_witnesses_nonVacuity
#print axioms LeanPoo.Challenge.verifyAttackTrace_disproves_safety
#print axioms LeanPoo.Challenge.verifyDiscrimination_separates_systems
#print axioms LeanPoo.Challenge.verifyDiscrimination_proves_semantic_gap
#print axioms LeanPoo.Challenge.mechanical_translator_cannot_discriminate
#print axioms LeanPoo.Challenge.runSynthesisLoop_sound
#print axioms LeanPoo.Challenge.runSynthesisLoop_rounds_bounded
#print axioms Tests.ChallengeSynthesis.lockBypassMutant_separated_in_kernel
#print axioms Tests.ChallengeSynthesis.safeVault_translator_cannot_discriminate
#print axioms Tests.ChallengeSynthesis.spoofedPipeline_still_catches_translator_trap

end Tests.ChallengeSynthesis
