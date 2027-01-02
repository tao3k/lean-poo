/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verifier-Guided Adversarial Refutation Synthesis & Anti-Translator
  Discrimination (`LeanPoo.Challenge.Synthesis`).

  Formalizes how an untrusted synthesis agent (LLM, fuzzing loop, Quint/TLC
  explorer, or backward search oracle) produces **kernel-certified adversarial
  refutations** without ever placing the agent inside the trusted computing base:

  1. **Checked Trace Verification (`CheckedSystem`, `verifyPositiveTrace`,
     `verifyAttackTrace`)**: turns arbitrary untrusted candidate `AttackTrace`s
     into constructive Lean 4 kernel proofs of non-vacuous reachability or
     safety disproof (`verifyAttackTrace_disproves_safety`).
  2. **Anti-Translator Specification Discrimination (`verifyDiscrimination`,
     `verifyDiscrimination_separates_systems`,
     `verifyDiscrimination_proves_semantic_gap`,
     `mechanical_translator_cannot_discriminate`)**: proves mathematically that
     a specification genuinely separates safe behavior from semantic fault
     mutants — and that a 1-to-1 mechanical translator over a safe system can
     never forge a passing discrimination witness.
  3. **Counterexample-Guided Adversarial Synthesis Loop (`runSynthesisLoop`,
     `runSynthesisLoop_sound`, `runSynthesisLoop_rounds_bounded`)**: models an
     iterative untrusted agent oracle receiving structured `Lean.Data.Json`
     rejection feedback and proves unconditionally that NO arbitrary or
     hallucinating agent can ever forge a `.certified` result unless every
     non-vacuity and mutant-refutation obligation holds in the Lean 4 kernel.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Challenge.Contract
import LeanPoo.Business.Combinators

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification

/-! ## 1. Executable Checked Transition Systems & Trace Verification -/

/-- Transition system paired with a sound boolean transition checker so that
arbitrary untrusted candidate traces can be audited constructively inside the
Lean 4 kernel. -/
structure CheckedSystem (S A : Type) where
  name : String
  isInit : S → Bool
  stepRel : S → A → S → Prop
  stepCheck : S → A → S → Bool
  stepCheck_sound : ∀ s a s', stepCheck s a s' = true → stepRel s a s'

/-- Construct a `CheckedSystem` directly from any finite forward step function
`stepFn : S → List (A × S)` (matching `BackwardSystem.ofForwardStep`). -/
def CheckedSystem.ofForwardStep {S A : Type} [DecidableEq S] [DecidableEq A]
    (name : String) (isInit : S → Bool) (stepFn : S → List (A × S)) :
    CheckedSystem S A where
  name := name
  isInit := isInit
  stepRel s a s' := (a, s') ∈ stepFn s
  stepCheck s a s' := (stepFn s).any fun p => p.1 == a && p.2 == s'
  stepCheck_sound s a s' h := by
    have ⟨⟨a0, s0⟩, hMem, hEq⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact hMem

/-- Decidable forward step-sequence checker. -/
def checkTraceSteps {S A : Type} (stepCheck : S → A → S → Bool) :
    S → List (A × S) → Bool
  | _, [] => true
  | cur, (a, next) :: rest =>
      stepCheck cur a next && checkTraceSteps stepCheck next rest

theorem checkTraceSteps_sound {S A : Type}
    (stepRel : S → A → S → Prop) (stepCheck : S → A → S → Bool)
    (hSound : ∀ s a s', stepCheck s a s' = true → stepRel s a s') :
    ∀ (steps : List (A × S)) (cur : S),
      checkTraceSteps stepCheck cur steps = true →
      traceStepsValid stepRel cur steps
  | [], _, _ => trivial
  | (a, next) :: rest, cur, hCheck => by
      simp only [checkTraceSteps, Bool.and_eq_true] at hCheck
      exact ⟨hSound cur a next hCheck.1,
        checkTraceSteps_sound stepRel stepCheck hSound rest next hCheck.2⟩

/-- Check whether an untrusted candidate trace is a valid transition sequence in
`sys` starting from an initial state. -/
def verifyTrace {S A : Type} (sys : CheckedSystem S A)
    (tr : AttackTrace S A) : Bool :=
  sys.isInit tr.initial && checkTraceSteps sys.stepCheck tr.initial tr.steps

theorem verifyTrace_reachable {S A : Type} (sys : CheckedSystem S A)
    (tr : AttackTrace S A) (hOk : verifyTrace sys tr = true) :
    Reachable sys.isInit sys.stepRel tr.finalState := by
  unfold verifyTrace at hOk
  simp only [Bool.and_eq_true] at hOk
  exact AttackTrace.valid_reachable sys.isInit sys.stepRel tr hOk.1
    (checkTraceSteps_sound sys.stepRel sys.stepCheck sys.stepCheck_sound
      tr.steps tr.initial hOk.2)

/-- Verify that an untrusted agent's positive trace reaches a safe (non-threat)
state in `sys`, establishing non-vacuity of `spec`. -/
def verifyPositiveTrace {S A : Type}
    (spec : BusinessSpec S A) (sys : CheckedSystem S A)
    (tr : AttackTrace S A) : Bool :=
  verifyTrace sys tr && !spec.anyThreatActive tr.finalState

/-- Verify that an untrusted agent's adversarial attack trace reaches a threat
state in `sys`, refuting safety of `sys` against `spec`. -/
def verifyAttackTrace {S A : Type}
    (spec : BusinessSpec S A) (sys : CheckedSystem S A)
    (tr : AttackTrace S A) : Bool :=
  verifyTrace sys tr && spec.anyThreatActive tr.finalState

/-- **Non-Vacuity Witness Soundness**: any untrusted trace accepted by
`verifyPositiveTrace` constructs a kernel proof that `spec` admits at least one
reachable non-threat state in `sys`. -/
theorem verifyPositiveTrace_witnesses_nonVacuity {S A : Type}
    (spec : BusinessSpec S A) (sys : CheckedSystem S A)
    (tr : AttackTrace S A)
    (hOk : verifyPositiveTrace spec sys tr = true) :
    ∃ s, Reachable sys.isInit sys.stepRel s ∧ spec.anyThreatActive s = false := by
  unfold verifyPositiveTrace at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
  exact ⟨tr.finalState, verifyTrace_reachable sys tr hOk.1, hOk.2⟩

/-- **Untrusted Agent Refutation Soundness**: regardless of how an agent
synthesized `tr` (LLM search, Quint ITF replay, fuzzing, or backward BFS), if
`verifyAttackTrace` accepts `tr`, safety of `sys` is provably FALSE inside the
Lean 4 kernel. -/
theorem verifyAttackTrace_disproves_safety {S A : Type}
    (spec : BusinessSpec S A) (sys : CheckedSystem S A)
    (tr : AttackTrace S A)
    (hOk : verifyAttackTrace spec sys tr = true) :
    ¬ (∀ s, Reachable sys.isInit sys.stepRel s → spec.anyThreatActive s = false) := by
  unfold verifyAttackTrace at hOk
  simp only [Bool.and_eq_true] at hOk
  intro hSafe
  have hFalse := hSafe tr.finalState (verifyTrace_reachable sys tr hOk.1)
  rw [hFalse] at hOk
  cases hOk.2

/-! ## 2. Anti-Translator Specification Discrimination -/

/-- Candidate discrimination pair proposed by an untrusted agent: one positive
trace on the intended safe system and one adversarial trace on a fault mutant. -/
structure DiscriminationWitness (S A : Type) where
  positiveTrace : AttackTrace S A
  attackTrace : AttackTrace S A
  deriving DecidableEq, Repr

/-- Decidable kernel gate checking whether `spec` genuinely discriminates
`mutantSys` from `safeSys` using `w`. -/
def verifyDiscrimination {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys mutantSys : CheckedSystem S A)
    (w : DiscriminationWitness S A) : Bool :=
  verifyPositiveTrace spec safeSys w.positiveTrace &&
    verifyAttackTrace spec mutantSys w.attackTrace

/-- **Specification Discrimination Soundness**: passing `verifyDiscrimination`
proves BOTH non-vacuity on `safeSys` AND safety refutation on `mutantSys`. -/
theorem verifyDiscrimination_separates_systems {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys mutantSys : CheckedSystem S A)
    (w : DiscriminationWitness S A)
    (hOk : verifyDiscrimination spec safeSys mutantSys w = true) :
    (∃ s, Reachable safeSys.isInit safeSys.stepRel s ∧ spec.anyThreatActive s = false) ∧
    ¬ (∀ s, Reachable mutantSys.isInit mutantSys.stepRel s → spec.anyThreatActive s = false) := by
  unfold verifyDiscrimination at hOk
  simp only [Bool.and_eq_true] at hOk
  exact ⟨verifyPositiveTrace_witnesses_nonVacuity spec safeSys w.positiveTrace hOk.1,
    verifyAttackTrace_disproves_safety spec mutantSys w.attackTrace hOk.2⟩

/-- **Semantic Separation Corollary**: whenever `safeSys` genuinely satisfies
`spec`, a passing `DiscriminationWitness` proves `mutantSys` reaches a state
that is strictly UNREACHABLE in `safeSys`. -/
theorem verifyDiscrimination_proves_semantic_gap {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys mutantSys : CheckedSystem S A)
    (w : DiscriminationWitness S A)
    (hOk : verifyDiscrimination spec safeSys mutantSys w = true)
    (hSafe : ∀ s, Reachable safeSys.isInit safeSys.stepRel s → spec.anyThreatActive s = false) :
    ∃ s, Reachable mutantSys.isInit mutantSys.stepRel s ∧
      ¬ Reachable safeSys.isInit safeSys.stepRel s := by
  unfold verifyDiscrimination verifyAttackTrace at hOk
  simp only [Bool.and_eq_true] at hOk
  refine ⟨w.attackTrace.finalState, verifyTrace_reachable mutantSys w.attackTrace hOk.2.1, ?_⟩
  intro hReachSafe
  have hFalse := hSafe w.attackTrace.finalState hReachSafe
  rw [hFalse] at hOk
  cases hOk.2.2

/-- **Anti-Translator Impossibility Theorem**: if a mechanical 1-to-1
translator tests a specification against an unmutated copy of a safe system
(so every reachable state of `mutantSys` already satisfies `anyThreatActive = false`),
then NO `DiscriminationWitness` can ever pass `verifyDiscrimination`. -/
theorem mechanical_translator_cannot_discriminate {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (hSafe : ∀ s, Reachable safeSys.isInit safeSys.stepRel s → spec.anyThreatActive s = false)
    (w : DiscriminationWitness S A) :
    verifyDiscrimination spec safeSys safeSys w = false := by
  cases hRes : verifyDiscrimination spec safeSys safeSys w with
  | false => rfl
  | true =>
      have ⟨_, hNotSafe⟩ := verifyDiscrimination_separates_systems spec safeSys safeSys w hRes
      exact False.elim (hNotSafe hSafe)

/-! ## 3. Verifier-Guided Adversarial Synthesis Loop (CEGIS Protocol) -/

/-- One untrusted proposal emitted by an agent during a synthesis round:
a candidate positive witness trace plus named attack traces keyed by mutant name. -/
structure SynthesisProposal (S A : Type) where
  positiveTrace : AttackTrace S A
  mutantAttacks : List (String × AttackTrace S A)

/-- Structured machine-readable feedback emitted by the kernel verifier when a
synthesis round fails, guiding the agent's next refinement attempt. -/
structure SynthesisFeedback where
  round : Nat
  positiveValid : Bool
  survivingMutants : List String
  note : String
  deriving DecidableEq, Repr

instance : Lean.ToJson SynthesisFeedback where
  toJson fb :=
    Json.mkObj
      [ ("round", Lean.toJson fb.round),
        ("positiveValid", .bool fb.positiveValid),
        ("survivingMutants", .arr (fb.survivingMutants.map Json.str).toArray),
        ("note", .str fb.note) ]

/-- Kernel-certified synthesis output proving non-vacuity and complete
refutation across every mutant in the suite. -/
structure SynthesisCertificate (S A : Type) where
  roundsUsed : Nat
  positiveTrace : AttackTrace S A
  verifiedAttacks : List (String × AttackTrace S A)

/-- Outcome of executing the bounded verifier-guided synthesis loop. -/
inductive SynthesisOutcome (S A : Type) where
  | certified (cert : SynthesisCertificate S A)
  | exhausted (history : List SynthesisFeedback)

/-- Look up the agent's candidate attack trace for `mutant.name` and check it
constructively against `spec` and `mutant`. -/
def checkMutantAttack {S A : Type}
    (spec : BusinessSpec S A)
    (mutant : CheckedSystem S A)
    (attacks : List (String × AttackTrace S A)) : Bool :=
  match attacks.find? fun kv => kv.1 == mutant.name with
  | some (_, tr) => verifyAttackTrace spec mutant tr
  | none => false

theorem checkMutantAttack_disproves_safety {S A : Type}
    (spec : BusinessSpec S A)
    (mutant : CheckedSystem S A)
    (attacks : List (String × AttackTrace S A))
    (hOk : checkMutantAttack spec mutant attacks = true) :
    ¬ (∀ s, Reachable mutant.isInit mutant.stepRel s → spec.anyThreatActive s = false) := by
  unfold checkMutantAttack at hOk
  cases hFind : attacks.find? (fun kv => kv.1 == mutant.name) with
  | none => rw [hFind] at hOk; cases hOk
  | some pair =>
      rw [hFind] at hOk
      exact verifyAttackTrace_disproves_safety spec mutant pair.2 hOk

/-- Check a single synthesis round; returns either a kernel-checked certificate
or structured rejection feedback for the agent. -/
def checkSynthesisProposal {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (mutants : List (CheckedSystem S A))
    (round : Nat)
    (prop : SynthesisProposal S A) :
    Except SynthesisFeedback (SynthesisCertificate S A) :=
  let posOk := verifyPositiveTrace spec safeSys prop.positiveTrace
  let survivors := mutants.filter fun m => !checkMutantAttack spec m prop.mutantAttacks
  if posOk && !mutants.isEmpty && survivors.isEmpty then
    .ok
      { roundsUsed := round + 1
        positiveTrace := prop.positiveTrace
        verifiedAttacks := prop.mutantAttacks }
  else
    let note :=
      if !posOk then
        "positive witness failed reachability or triggered a threat (vacuity risk)"
      else if mutants.isEmpty then
        "mutant suite is empty (cannot certify anti-translator discrimination)"
      else
        s!"{survivors.length} mutant(s) survived adversarial refutation"
    .error
      { round := round
        positiveValid := posOk
        survivingMutants := survivors.map CheckedSystem.name
        note := note }

private def runSynthesisLoopAux {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (mutants : List (CheckedSystem S A))
    (propose : SynthesisFeedback → SynthesisProposal S A) :
    Nat → Nat → SynthesisFeedback → List SynthesisFeedback → SynthesisOutcome S A
  | 0, _, _, history => .exhausted history
  | fuel + 1, round, lastFb, history =>
      let prop := propose lastFb
      match checkSynthesisProposal spec safeSys mutants round prop with
      | .ok cert => .certified cert
      | .error fb => runSynthesisLoopAux spec safeSys mutants propose fuel (round + 1) fb (history ++ [fb])

/-- Bounded verifier-guided adversarial synthesis loop (CEGIS).
Calls an arbitrary, completely untrusted agent function `propose` for up to
`maxRounds` rounds, feeding structured JSON-serializable `SynthesisFeedback`
after each rejected round and failing closed with `.exhausted` if fuel runs out. -/
def runSynthesisLoop {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (mutants : List (CheckedSystem S A))
    (propose : SynthesisFeedback → SynthesisProposal S A)
    (maxRounds : Nat) : SynthesisOutcome S A :=
  let initFb : SynthesisFeedback :=
    { round := 0
      positiveValid := false
      survivingMutants := mutants.map CheckedSystem.name
      note := "initial adversarial synthesis prompt" }
  runSynthesisLoopAux spec safeSys mutants propose maxRounds 0 initFb []

private theorem checkSynthesisProposal_sound {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (mutants : List (CheckedSystem S A))
    (round : Nat)
    (prop : SynthesisProposal S A)
    (cert : SynthesisCertificate S A)
    (hOk : checkSynthesisProposal spec safeSys mutants round prop = .ok cert) :
    mutants ≠ [] ∧
    (∃ s, Reachable safeSys.isInit safeSys.stepRel s ∧ spec.anyThreatActive s = false) ∧
    (∀ m ∈ mutants, ¬ (∀ s, Reachable m.isInit m.stepRel s → spec.anyThreatActive s = false)) := by
  unfold checkSynthesisProposal at hOk
  dsimp only at hOk
  split at hOk
  · rename_i hCond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    rcases hCond with ⟨⟨hPos, hNonEmpty⟩, hSurvEmpty⟩
    refine ⟨?_, verifyPositiveTrace_witnesses_nonVacuity spec safeSys prop.positiveTrace hPos, ?_⟩
    · intro hNil
      simp [hNil] at hNonEmpty
    · intro m hMem
      have hKill : checkMutantAttack spec m prop.mutantAttacks = true := by
        cases hC : checkMutantAttack spec m prop.mutantAttacks with
        | true => rfl
        | false =>
            have hIn : m ∈ mutants.filter (fun x => !checkMutantAttack spec x prop.mutantAttacks) :=
              List.mem_filter.mpr ⟨hMem, by simp [hC]⟩
            cases hF : mutants.filter (fun x => !checkMutantAttack spec x prop.mutantAttacks) with
            | nil => rw [hF] at hIn; cases hIn
            | cons _ _ => rw [hF] at hSurvEmpty; cases hSurvEmpty
      exact checkMutantAttack_disproves_safety spec m prop.mutantAttacks hKill
  · cases hOk

private theorem runSynthesisLoopAux_sound {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (mutants : List (CheckedSystem S A))
    (propose : SynthesisFeedback → SynthesisProposal S A) :
    ∀ (fuel round : Nat) (lastFb : SynthesisFeedback) (history : List SynthesisFeedback)
      (cert : SynthesisCertificate S A),
      runSynthesisLoopAux spec safeSys mutants propose fuel round lastFb history = .certified cert →
      mutants ≠ [] ∧
      (∃ s, Reachable safeSys.isInit safeSys.stepRel s ∧ spec.anyThreatActive s = false) ∧
      (∀ m ∈ mutants, ¬ (∀ s, Reachable m.isInit m.stepRel s → spec.anyThreatActive s = false))
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, round, lastFb, history, cert, h => by
      unfold runSynthesisLoopAux at h
      dsimp only at h
      cases hChk : checkSynthesisProposal spec safeSys mutants round (propose lastFb) with
      | ok c =>
          rw [hChk] at h
          injection h with hEq
          subst hEq
          exact checkSynthesisProposal_sound spec safeSys mutants round (propose lastFb) c hChk
      | error fb =>
          rw [hChk] at h
          exact runSynthesisLoopAux_sound spec safeSys mutants propose fuel (round + 1) fb
            (history ++ [fb]) cert h

/-- **Unforgeable Agent Adversarial Synthesis Theorem**: for ANY arbitrary
(even adversarial or hallucinating) agent function `propose`, if
`runSynthesisLoop` returns `.certified cert`, then:
1. The mutant suite is non-empty,
2. `spec` is provably non-vacuous on `safeSys`, and
3. Every mutant `m ∈ mutants` has its safety provably DISPROVED inside the
   Lean 4 kernel. -/
theorem runSynthesisLoop_sound {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (mutants : List (CheckedSystem S A))
    (propose : SynthesisFeedback → SynthesisProposal S A)
    (maxRounds : Nat)
    (cert : SynthesisCertificate S A)
    (hCert : runSynthesisLoop spec safeSys mutants propose maxRounds = .certified cert) :
    mutants ≠ [] ∧
    (∃ s, Reachable safeSys.isInit safeSys.stepRel s ∧ spec.anyThreatActive s = false) ∧
    (∀ m ∈ mutants, ¬ (∀ s, Reachable m.isInit m.stepRel s → spec.anyThreatActive s = false)) :=
  runSynthesisLoopAux_sound spec safeSys mutants propose maxRounds 0 _ [] cert hCert

private theorem runSynthesisLoopAux_rounds_bounded {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (mutants : List (CheckedSystem S A))
    (propose : SynthesisFeedback → SynthesisProposal S A) :
    ∀ (fuel round : Nat) (lastFb : SynthesisFeedback) (history : List SynthesisFeedback)
      (cert : SynthesisCertificate S A),
      runSynthesisLoopAux spec safeSys mutants propose fuel round lastFb history = .certified cert →
      cert.roundsUsed ≤ round + fuel
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, round, lastFb, history, cert, h => by
      unfold runSynthesisLoopAux at h
      dsimp only at h
      cases hChk : checkSynthesisProposal spec safeSys mutants round (propose lastFb) with
      | ok c =>
          rw [hChk] at h
          injection h with hEq
          subst hEq
          unfold checkSynthesisProposal at hChk
          dsimp only at hChk
          split at hChk
          · injection hChk with hCertEq
            subst hCertEq
            dsimp only
            omega
          · cases hChk
      | error fb =>
          rw [hChk] at h
          have ih := runSynthesisLoopAux_rounds_bounded spec safeSys mutants propose
            fuel (round + 1) fb (history ++ [fb]) cert h
          omega

/-- **Bounded Round Convergence**: any certified synthesis finishes within at
most `maxRounds` rounds. -/
theorem runSynthesisLoop_rounds_bounded {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (mutants : List (CheckedSystem S A))
    (propose : SynthesisFeedback → SynthesisProposal S A)
    (maxRounds : Nat)
    (cert : SynthesisCertificate S A)
    (hCert : runSynthesisLoop spec safeSys mutants propose maxRounds = .certified cert) :
    cert.roundsUsed ≤ maxRounds := by
  have h := runSynthesisLoopAux_rounds_bounded spec safeSys mutants propose maxRounds 0 _ [] cert hCert
  omega

/-! ## 4. Bridge Into Top-Level `LeanPoo.Challenge.Target` -/

/-- Project a kernel-checked positive trace into a `(label, Bool)` entry for
`Target.positiveWitnesses` backed directly by `verifyPositiveTrace`. -/
def positiveWitnessOfTrace {S A : Type}
    (label : String)
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (tr : AttackTrace S A) : String × Bool :=
  (label, verifyPositiveTrace spec safeSys tr)

/-- **Kernel-Backed Positive Witness Soundness**: if `positiveWitnessOfTrace`
yields `true`, then `spec` is provably non-vacuous on `safeSys` inside the
Lean 4 kernel. -/
theorem positiveWitnessOfTrace_true_witnesses_nonVacuity {S A : Type}
    (label : String) (spec : BusinessSpec S A) (safeSys : CheckedSystem S A)
    (tr : AttackTrace S A)
    (hOk : (positiveWitnessOfTrace label spec safeSys tr).2 = true) :
    ∃ s, Reachable safeSys.isInit safeSys.stepRel s ∧ spec.anyThreatActive s = false :=
  verifyPositiveTrace_witnesses_nonVacuity spec safeSys tr hOk

/-- Project a kernel-checked `SynthesisCertificate`'s positive witness into a
`Target.positiveWitnesses` entry. -/
def SynthesisCertificate.toPositiveWitness {S A : Type}
    (label : String)
    (spec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (cert : SynthesisCertificate S A) : String × Bool :=
  positiveWitnessOfTrace label spec safeSys cert.positiveTrace

/-- Project a kernel-checked `SynthesisCertificate` into `MutantProbe` entries
for consumption by `LeanPoo.Challenge.defaultPipeline` / `fullAuditPipeline`. -/
def SynthesisCertificate.toMutantProbes {S A : Type}
    (spec : BusinessSpec S A)
    (mutants : List (CheckedSystem S A))
    (cert : SynthesisCertificate S A) : List MutantProbe :=
  mutants.map fun m =>
    { name := m.name
      mandatory := true
      killed := checkMutantAttack spec m cert.verifiedAttacks
      detail := s!"kernel-certified in {cert.roundsUsed} synthesis round(s)" }

/-! ## 5. Kernel-Certified Concrete Reproducer Payloads (`leanpoo.reproducer.v1`) -/

/-- Canonical machine-actionable concrete reproducer payload emitted from any
kernel-certified `AttackTrace`. Downstream Rust/C/Scheme/TypeScript harnesses
replay `initial` + `steps` directly as executable regression tests. -/
def _root_.LeanPoo.Verification.AttackTrace.toReproducerJson {S A : Type}
    (encodeState : S → Json)
    (encodeAction : A → Json)
    (tr : AttackTrace S A) : Json :=
  Json.mkObj
    [ ("schema", .str "leanpoo.reproducer.v1"),
      ("initial", encodeState tr.initial),
      ("stepCount", Lean.toJson tr.steps.length),
      ("steps", .arr (tr.steps.map fun p =>
        Json.mkObj
          [ ("action", encodeAction p.1),
            ("nextState", encodeState p.2) ]).toArray),
      ("finalState", encodeState tr.finalState) ]

/-- Export a full kernel-certified `SynthesisCertificate` (positive witness
plus every killed mutant's concrete replay trace) as a structured JSON
reproducer bundle (`leanpoo.reproducer-bundle.v1`). -/
def SynthesisCertificate.toReproducerBundleJson {S A : Type}
    (encodeState : S → Json)
    (encodeAction : A → Json)
    (cert : SynthesisCertificate S A) : Json :=
  Json.mkObj
    [ ("schema", .str "leanpoo.reproducer-bundle.v1"),
      ("roundsUsed", Lean.toJson cert.roundsUsed),
      ("positiveReproducer", cert.positiveTrace.toReproducerJson encodeState encodeAction),
      ("mutantReproducers", .arr (cert.verifiedAttacks.map fun kv =>
        Json.mkObj
          [ ("mutant", .str kv.1),
            ("reproducer", kv.2.toReproducerJson encodeState encodeAction) ]).toArray) ]

end LeanPoo.Challenge
