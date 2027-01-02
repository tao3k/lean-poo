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

/-! ## 4. Closed-Loop Multi-Round Overlay × Backward Escalation & Reproducer Schema -/

private def encodeVaultState (s : VaultState) : Json :=
  Json.mkObj
    [ ("authenticated", .bool s.authenticated),
      ("locked", .bool s.locked),
      ("drainedWhileLocked", .bool s.drainedWhileLocked),
      ("bypassedAuth", .bool s.bypassedAuth) ]

private def encodeVaultAction : VaultAction → Json
  | .authenticate => .str "authenticate"
  | .lockVault => .str "lockVault"
  | .safeWithdraw => .str "safeWithdraw"
  | .buggyUnlockBypass => .str "buggyUnlockBypass"
  | .buggyAuthBypass => .str "buggyAuthBypass"

private def allVaultStates : List VaultState :=
  (List.flatMap (fun a =>
    List.flatMap (fun l =>
      List.flatMap (fun d =>
        [false, true].map fun b => ⟨a, l, d, b⟩) [false, true]) [false, true]) [false, true])

private def safeVaultBackSys : BackwardSystem VaultState VaultAction :=
  BackwardSystem.ofForwardStep vaultInit allVaultStates safeStepFn

private def lockBypassBackSys : BackwardSystem VaultState VaultAction :=
  BackwardSystem.ofForwardStep vaultInit allVaultStates lockBypassMutantFn

private def vaultThreatCatalog : List (ThreatGoal VaultState) :=
  [ { name := "armed-and-locked-corner"
      isAttack := fun s => s.authenticated && s.locked } ]

/-- Round 0 runs at depth 1 (too shallow for the 3-step `lockBypassMutant`
attack: `authenticate → lockVault → buggyUnlockBypass`); Round 1 deepens to
depth 4 and immediately catches the concrete 3-step counterexample with a
kernel-certified `"leanpoo.reproducer.v1"` JSON payload! -/
private def vaultEscalationRounds : List OverlayBackwardPolicy :=
  [ { minDepth := 1, minExpanded := 16, extraThreats := [] },
    { minDepth := 4, minExpanded := 64, extraThreats := [] } ]

private def lockBypassLadderOutcome : OverlayLadderOutcome VaultState VaultAction :=
  runOverlayBackwardLadder vaultSpec vaultThreatCatalog lockBypassBackSys allVaultStates
    { maxDepth := 1, maxExpanded := 16 } encodeVaultState encodeVaultAction vaultEscalationRounds

#guard match lockBypassLadderOutcome with
  | .refuted round _ tr rep =>
      round == 1 && tr.steps.length == 3 &&
      ((rep.getObjVal? "reproducer" |>.bind (fun r => r.getObjValAs? String "schema")).toOption == some "leanpoo.reproducer.v1")
  | .exhaustedFrontier _ _ _ _ => false

/-- Round 0 checks only base threats (passes on `safeVaultBackSys`); Round 1
monotonically activates `"armed-and-locked-corner"` from the catalog via
`$appendOnly` join and refutes `safeVaultBackSys` on round 1! -/
private def catalogEscalationRounds : List OverlayBackwardPolicy :=
  [ { minDepth := 2, minExpanded := 32, extraThreats := [] },
    { minDepth := 4, minExpanded := 64, extraThreats := ["armed-and-locked-corner"] } ]

private def catalogLadderOutcome : OverlayLadderOutcome VaultState VaultAction :=
  runOverlayBackwardLadder vaultSpec vaultThreatCatalog safeVaultBackSys allVaultStates
    { maxDepth := 2, maxExpanded := 32 } encodeVaultState encodeVaultAction catalogEscalationRounds

#guard match catalogLadderOutcome with
  | .refuted round pol tr _ =>
      round == 1 && pol.extraThreats == ["armed-and-locked-corner"] && tr.steps.length == 2
  | .exhaustedFrontier _ _ _ _ => false

/-- Kernel disproof directly via `runOverlayBackwardLadder_refuted_disproves`
on the 3-step `lockBypassBackSys` counterexample discovered on round 1. -/
theorem lockBypass_ladder_disproved_in_kernel :
    ∃ (hitRound : Nat) (hitPolicy : OverlayBackwardPolicy),
      hitRound = 1 ∧
      ¬ (∀ s, Reachable lockBypassBackSys.isInit lockBypassBackSys.stepRel s →
          (extendSpecWithOverlayThreats vaultSpec vaultThreatCatalog hitPolicy.extraThreats).anyThreatActive s = false) := by
  cases h : lockBypassLadderOutcome with
  | refuted hitRound hitPolicy tr rep =>
      have hRound : (match lockBypassLadderOutcome with | .refuted r _ _ _ => r | _ => 99) = 1 := by decide
      rw [h] at hRound
      exact ⟨hitRound, hitPolicy, hRound,
        runOverlayBackwardLadder_refuted_disproves vaultSpec vaultThreatCatalog
          lockBypassBackSys allVaultStates { maxDepth := 1, maxExpanded := 16 }
          encodeVaultState encodeVaultAction vaultEscalationRounds {}
          hitRound hitPolicy tr rep h⟩
  | exhaustedFrontier _ _ _ _ =>
      have hIsRef : (match lockBypassLadderOutcome with | .refuted _ _ _ _ => true | _ => false) = true := by decide
      rw [h] at hIsRef
      cases hIsRef

/-- Exhausted ladder on `safeVaultBackSys` without extra catalog threats emits
the structured `"leanpoo.overlay-ladder-frontier.v1"` payload listing
`"armed-and-locked-corner"` in `unselectedCatalogThreats`. -/
private def safeFrontierOutcome : OverlayLadderOutcome VaultState VaultAction :=
  runOverlayBackwardLadder vaultSpec vaultThreatCatalog safeVaultBackSys allVaultStates
    { maxDepth := 2, maxExpanded := 32 } encodeVaultState encodeVaultAction
    [{ minDepth := 4, minExpanded := 64, extraThreats := [] }]

#guard match safeFrontierOutcome with
  | .exhaustedFrontier rounds _ _ frontier =>
      rounds == 1 &&
      (frontier.getObjValAs? String "schema").toOption == some "leanpoo.overlay-ladder-frontier.v1" &&
      (frontier.getObjValAs? (List String) "unselectedCatalogThreats").toOption == some ["armed-and-locked-corner"]
  | .refuted _ _ _ _ => false

#guard match iterativeOutcome with
  | .certified cert =>
      let bundle := cert.toReproducerBundleJson encodeVaultState encodeVaultAction
      (bundle.getObjValAs? String "schema").toOption == some "leanpoo.reproducer-bundle.v1"
  | .exhausted _ => false

/-! ## 5. Kernel Axiom Hygiene Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Challenge.OverlayBackwardPolicy.join_monotone
#print axioms LeanPoo.Challenge.extendSpecWithOverlayThreats_join_preserves
#print axioms LeanPoo.Challenge.runOverlayBackwardLadder_refuted_disproves
#print axioms Tests.ChallengeSynthesis.lockBypass_ladder_disproved_in_kernel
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
