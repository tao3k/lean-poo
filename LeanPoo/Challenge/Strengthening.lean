/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Counterexample-Guided Monotonic Specification Strengthening
  (`LeanPoo.Challenge.Strengthening`).

  Addresses specification under-constraint (not code patching): when a semantic
  fault mutant survives because the current `BusinessSpec` omitted a threat
  predicate, an untrusted agent proposes a new `ThreatGoal` paired with a
  concrete attack trace exposing the surviving mutant.

  The Lean 4 kernel enforces three guarantees (`0 sorryAx`, `0 native_decide`):
  1. **Zero-Regression Monotonicity (`applyThreat_preserves_attack`,
     `applyThreat_preserves_mutant_kill`)**: appending a `ThreatGoal` via
     `$appendOnly` `withThreat` never un-kills any previously refuted mutant.
  2. **Non-Vacuous Strict Progress (`verify_strict_progress`)**: rejects vacuous
     over-broad predicates (e.g. `isAttack := fun _ => true`) by requiring the
     positive witness on `safeSys` to remain valid, proves the survivor is now
     refuted, and exhibits a reachable state where the old spec was blind and
     the strengthened spec detects the attack.
  3. **Unforgeable Bounded Strengthening Loop (`runLoop_sound`)**: for any
     arbitrary untrusted agent oracle, returning `.strengthened cert` proves
     monotonic preservation, non-vacuity, and complete mutant refutation inside
     the Lean 4 kernel.
-/

import LeanPoo.Challenge.Oracle
import LeanPoo.Business.Combinators

namespace LeanPoo.Challenge.Strengthening

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Challenge

/-! ## 1. Monotonic Threat Strengthening -/

/-- Strengthen a `BusinessSpec` monotonically by appending a new `ThreatGoal`
via the `$appendOnly` POO mixin `withThreat`. -/
def applyThreat {S A : Type}
    (spec : BusinessSpec S A) (t : ThreatGoal S) : BusinessSpec S A :=
  applyBusinessMixin (withThreat t) spec

theorem applyThreat_anyThreatActive {S A : Type}
    (spec : BusinessSpec S A) (t : ThreatGoal S) (s : S) :
    (applyThreat spec t).anyThreatActive s =
      (t.isAttack s || spec.anyThreatActive s) := rfl

/-- **Monotonicity of Single-Trace Refutation**: appending any `ThreatGoal`
never un-kills a previously verified attack trace. -/
theorem applyThreat_preserves_attack {S A : Type}
    (spec : BusinessSpec S A) (t : ThreatGoal S)
    (mutant : CheckedSystem S A) (tr : AttackTrace S A)
    (hOk : verifyAttackTrace spec mutant tr = true) :
    verifyAttackTrace (applyThreat spec t) mutant tr = true := by
  unfold verifyAttackTrace at *
  simp only [Bool.and_eq_true, applyThreat_anyThreatActive] at *
  exact ⟨hOk.1, by simp [hOk.2]⟩

/-- **Monotonicity of Mutant-Suite Coverage**: appending `t` preserves every
previously killed mutant under `checkMutantAttack`. -/
theorem applyThreat_preserves_mutant_kill {S A : Type}
    (spec : BusinessSpec S A) (t : ThreatGoal S)
    (mutant : CheckedSystem S A) (attacks : List (String × AttackTrace S A))
    (hOk : checkMutantAttack spec mutant attacks = true) :
    checkMutantAttack (applyThreat spec t) mutant attacks = true := by
  unfold checkMutantAttack at *
  cases hFind : attacks.find? (fun kv => kv.1 == mutant.name) with
  | none => simp [hFind] at hOk
  | some pair =>
      simp only [hFind] at hOk ⊢
      exact applyThreat_preserves_attack spec t mutant pair.2 hOk

/-! ## 2. Kernel Gate for Strict, Non-Vacuous Strengthening -/

/-- Untrusted agent proposal to strengthen an under-constrained specification
against a surviving semantic mutant. -/
structure Proposal (S A : Type) where
  newThreat : ThreatGoal S
  killingTrace : AttackTrace S A

/-- Decidable kernel gate checking whether `prop` strictly strengthens `spec`
against `survivor` without collapsing `spec` into vacuity on `safeSys`:
1. `verifyPositiveTrace spec' safeSys posTrace = true` (non-vacuity preserved),
2. `verifyAttackTrace spec' survivor prop.killingTrace = true` (survivor killed),
3. `!spec.anyThreatActive prop.killingTrace.finalState = true` (strict progress). -/
def verify {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys survivor : CheckedSystem S A)
    (posTrace : AttackTrace S A)
    (prop : Proposal S A) : Bool :=
  let spec' := applyThreat spec prop.newThreat
  verifyPositiveTrace spec' safeSys posTrace &&
    verifyAttackTrace spec' survivor prop.killingTrace &&
    !spec.anyThreatActive prop.killingTrace.finalState

/-- **Strict-Progress Strengthening Theorem**: any proposal accepted by `verify`
constructively establishes all four obligations inside the Lean 4 kernel:
1. Monotonic preservation of every previously verified attack trace,
2. Non-vacuity of `spec' := applyThreat spec prop.newThreat` on `safeSys`,
3. Safety disproof of `survivor` under `spec'`, and
4. An explicit reachable state of `survivor` where `spec` was blind (`false`)
   and `spec'` detects the attack (`true`). -/
theorem verify_strict_progress {S A : Type}
    (spec : BusinessSpec S A)
    (safeSys survivor : CheckedSystem S A)
    (posTrace : AttackTrace S A)
    (prop : Proposal S A)
    (hOk : verify spec safeSys survivor posTrace prop = true) :
    let spec' := applyThreat spec prop.newThreat
    (∀ m tr, verifyAttackTrace spec m tr = true → verifyAttackTrace spec' m tr = true) ∧
    (∃ s, Reachable safeSys.isInit safeSys.stepRel s ∧ spec'.anyThreatActive s = false) ∧
    ¬ (∀ s, Reachable survivor.isInit survivor.stepRel s → spec'.anyThreatActive s = false) ∧
    (∃ s, Reachable survivor.isInit survivor.stepRel s ∧
      spec.anyThreatActive s = false ∧ spec'.anyThreatActive s = true) := by
  unfold verify at hOk
  dsimp only at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
  rcases hOk with ⟨⟨hPos, hAtk⟩, hOldFalse⟩
  have hAtk' := hAtk
  unfold verifyAttackTrace at hAtk'
  simp only [Bool.and_eq_true] at hAtk'
  refine ⟨fun m tr h => applyThreat_preserves_attack spec prop.newThreat m tr h,
    verifyPositiveTrace_witnesses_nonVacuity _ safeSys posTrace hPos,
    verifyAttackTrace_disproves_safety _ survivor prop.killingTrace hAtk,
    ⟨prop.killingTrace.finalState, verifyTrace_reachable survivor prop.killingTrace hAtk'.1,
      hOldFalse, hAtk'.2⟩⟩

/-! ## 3. Bounded Counterexample-Guided Strengthening Loop -/

/-- Structured JSON feedback delivered to an untrusted agent identifying the
surviving mutants and rejection diagnostics for the current strengthening round. -/
structure Feedback where
  round : Nat
  targetMutant : String
  survivingMutants : List String
  note : String
  deriving DecidableEq, Repr

instance : Lean.ToJson Feedback where
  toJson fb :=
    Json.mkObj
      [ ("round", Lean.toJson fb.round),
        ("targetMutant", .str fb.targetMutant),
        ("survivingMutants", .arr (fb.survivingMutants.map Json.str).toArray),
        ("note", .str fb.note) ]

/-- Kernel-certified result of monotonically strengthening an under-constrained
specification until every mutant in the suite is refuted without vacuity. -/
structure Certificate (S A : Type) where
  roundsUsed : Nat
  finalSpec : BusinessSpec S A
  addedThreats : List (ThreatGoal S)
  verifiedAttacks : List (String × AttackTrace S A)

/-- Outcome of executing the bounded counterexample-guided strengthening loop. -/
inductive Outcome (S A : Type) where
  | strengthened (cert : Certificate S A)
  | exhausted (history : List Feedback)

/-- Structurally recursive driver for `runLoop` (matching `fuel` at the top level
so Lean 4 compiles it via `Nat.rec` rather than opaque `WellFounded.fix`,
allowing concrete strengthening traces to reduce directly in the kernel). -/
def runLoopAux {S A : Type}
    (safeSys : CheckedSystem S A)
    (posTrace : AttackTrace S A)
    (mutants : List (CheckedSystem S A))
    (propose : Feedback → Proposal S A) :
    Nat → Nat → BusinessSpec S A → List (ThreatGoal S) →
    List (String × AttackTrace S A) → List Feedback → Outcome S A
  | 0, round, curSpec, added, curAttacks, history =>
      if mutants.isEmpty then
        let fb : Feedback :=
          { round := round
            targetMutant := ""
            survivingMutants := []
            note := "mutant suite is empty" }
        .exhausted (history ++ [fb])
      else if !verifyPositiveTrace curSpec safeSys posTrace then
        let fb : Feedback :=
          { round := round
            targetMutant := ""
            survivingMutants := mutants.map CheckedSystem.name
            note := "positive witness invalid for current spec (vacuity risk)" }
        .exhausted (history ++ [fb])
      else
        let survivors := mutants.filter fun m => !checkMutantAttack curSpec m curAttacks
        match survivors with
        | [] =>
            .strengthened
              { roundsUsed := round
                finalSpec := curSpec
                addedThreats := added
                verifiedAttacks := curAttacks }
        | target :: _ =>
            let fb : Feedback :=
              { round := round
                targetMutant := target.name
                survivingMutants := survivors.map CheckedSystem.name
                note := "strengthening budget exhausted with surviving mutants" }
            .exhausted (history ++ [fb])
  | fuel' + 1, round, curSpec, added, curAttacks, history =>
      if mutants.isEmpty then
        let fb : Feedback :=
          { round := round
            targetMutant := ""
            survivingMutants := []
            note := "mutant suite is empty" }
        .exhausted (history ++ [fb])
      else if !verifyPositiveTrace curSpec safeSys posTrace then
        let fb : Feedback :=
          { round := round
            targetMutant := ""
            survivingMutants := mutants.map CheckedSystem.name
            note := "positive witness invalid for current spec (vacuity risk)" }
        .exhausted (history ++ [fb])
      else
        let survivors := mutants.filter fun m => !checkMutantAttack curSpec m curAttacks
        match survivors with
        | [] =>
            .strengthened
              { roundsUsed := round
                finalSpec := curSpec
                addedThreats := added
                verifiedAttacks := curAttacks }
        | target :: _ =>
            let fb : Feedback :=
              { round := round
                targetMutant := target.name
                survivingMutants := survivors.map CheckedSystem.name
                note := s!"propose threat + killing trace for surviving mutant '{target.name}'" }
            let prop := propose fb
            if verify curSpec safeSys target posTrace prop then
              let nextSpec := applyThreat curSpec prop.newThreat
              let nextAttacks := (target.name, prop.killingTrace) :: curAttacks
              runLoopAux safeSys posTrace mutants propose fuel' (round + 1)
                nextSpec (added ++ [prop.newThreat]) nextAttacks history
            else
              let rejFb : Feedback :=
                { round := round
                  targetMutant := target.name
                  survivingMutants := survivors.map CheckedSystem.name
                  note := s!"strengthening proposal rejected for mutant '{target.name}'" }
              runLoopAux safeSys posTrace mutants propose fuel' (round + 1)
                curSpec added curAttacks (history ++ [rejFb])

/-- Execute a bounded counterexample-guided specification-strengthening loop
against an arbitrary untrusted agent `propose`. -/
def runLoop {S A : Type}
    (baseSpec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (posTrace : AttackTrace S A)
    (mutants : List (CheckedSystem S A))
    (initialAttacks : List (String × AttackTrace S A))
    (propose : Feedback → Proposal S A)
    (maxRounds : Nat) : Outcome S A :=
  runLoopAux safeSys posTrace mutants propose maxRounds 0 baseSpec [] initialAttacks []

private theorem runLoopAux_strengthened_leaf {S A : Type}
    (baseSpec curSpec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (posTrace : AttackTrace S A)
    (mutants : List (CheckedSystem S A))
    (curAttacks : List (String × AttackTrace S A))
    (hNotEmpty : ¬ mutants.isEmpty = true)
    (hPos : verifyPositiveTrace curSpec safeSys posTrace = true)
    (hSurv : mutants.filter (fun m => !checkMutantAttack curSpec m curAttacks) = [])
    (hMono : ∀ s, baseSpec.anyThreatActive s = true → curSpec.anyThreatActive s = true) :
    mutants ≠ [] ∧
    (∀ m tr, verifyAttackTrace baseSpec m tr = true → verifyAttackTrace curSpec m tr = true) ∧
    (∃ s, Reachable safeSys.isInit safeSys.stepRel s ∧ curSpec.anyThreatActive s = false) ∧
    (∀ m ∈ mutants, ¬ (∀ s, Reachable m.isInit m.stepRel s → curSpec.anyThreatActive s = false)) := by
  refine ⟨?_, ?_, verifyPositiveTrace_witnesses_nonVacuity curSpec safeSys posTrace hPos, ?_⟩
  · intro hNil
    simp [hNil] at hNotEmpty
  · intro m tr hAtk
    unfold verifyAttackTrace at *
    simp only [Bool.and_eq_true] at *
    exact ⟨hAtk.1, hMono tr.finalState hAtk.2⟩
  · intro m hMem
    have hKill : checkMutantAttack curSpec m curAttacks = true := by
      cases hC : checkMutantAttack curSpec m curAttacks with
      | true => rfl
      | false =>
          have hIn : m ∈ mutants.filter (fun x => !checkMutantAttack curSpec x curAttacks) :=
            List.mem_filter.mpr ⟨hMem, by simp [hC]⟩
          rw [hSurv] at hIn
          cases hIn
    exact checkMutantAttack_disproves_safety curSpec m curAttacks hKill

private theorem runLoopAux_sound {S A : Type}
    (baseSpec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (posTrace : AttackTrace S A)
    (mutants : List (CheckedSystem S A))
    (propose : Feedback → Proposal S A) :
    ∀ (fuel round : Nat) (curSpec : BusinessSpec S A)
      (added : List (ThreatGoal S))
      (curAttacks : List (String × AttackTrace S A))
      (history : List Feedback)
      (cert : Certificate S A),
      (∀ s, baseSpec.anyThreatActive s = true → curSpec.anyThreatActive s = true) →
      runLoopAux safeSys posTrace mutants propose fuel round curSpec added curAttacks history = .strengthened cert →
      mutants ≠ [] ∧
      (∀ m tr, verifyAttackTrace baseSpec m tr = true → verifyAttackTrace cert.finalSpec m tr = true) ∧
      (∃ s, Reachable safeSys.isInit safeSys.stepRel s ∧ cert.finalSpec.anyThreatActive s = false) ∧
      (∀ m ∈ mutants, ¬ (∀ s, Reachable m.isInit m.stepRel s → cert.finalSpec.anyThreatActive s = false))
  | 0, round, curSpec, added, curAttacks, history, cert, hMono, hRes => by
      unfold runLoopAux at hRes
      split at hRes
      · cases hRes
      · rename_i hNotEmpty
        split at hRes
        · cases hRes
        · rename_i hPosNotFalse
          have hPos : verifyPositiveTrace curSpec safeSys posTrace = true := by
            cases hP : verifyPositiveTrace curSpec safeSys posTrace with
            | true => rfl
            | false => simp [hP] at hPosNotFalse
          dsimp only at hRes
          cases hSurv : mutants.filter (fun m => !checkMutantAttack curSpec m curAttacks) with
          | nil =>
              rw [hSurv] at hRes
              injection hRes with hEq
              subst hEq
              exact runLoopAux_strengthened_leaf baseSpec curSpec safeSys posTrace mutants
                curAttacks hNotEmpty hPos hSurv hMono
          | cons target rest =>
              rw [hSurv] at hRes
              cases hRes
  | fuel' + 1, round, curSpec, added, curAttacks, history, cert, hMono, hRes => by
      unfold runLoopAux at hRes
      split at hRes
      · cases hRes
      · rename_i hNotEmpty
        split at hRes
        · cases hRes
        · rename_i hPosNotFalse
          have hPos : verifyPositiveTrace curSpec safeSys posTrace = true := by
            cases hP : verifyPositiveTrace curSpec safeSys posTrace with
            | true => rfl
            | false => simp [hP] at hPosNotFalse
          dsimp only at hRes
          cases hSurv : mutants.filter (fun m => !checkMutantAttack curSpec m curAttacks) with
          | nil =>
              rw [hSurv] at hRes
              injection hRes with hEq
              subst hEq
              exact runLoopAux_strengthened_leaf baseSpec curSpec safeSys posTrace mutants
                curAttacks hNotEmpty hPos hSurv hMono
          | cons target rest =>
              rw [hSurv] at hRes
              dsimp only at hRes
              split at hRes
              · apply runLoopAux_sound baseSpec safeSys posTrace mutants propose
                  fuel' (round + 1) _ _ _ _ cert _ hRes
                intro s hBase
                rw [applyThreat_anyThreatActive, hMono s hBase]
                simp
              · exact runLoopAux_sound baseSpec safeSys posTrace mutants propose
                  fuel' (round + 1) curSpec added curAttacks _ cert hMono hRes

/-- **Unforgeable Specification-Strengthening Theorem**: for ANY arbitrary
untrusted agent `propose`, whenever `runLoop` returns `.strengthened cert`:
1. The mutant suite is non-empty,
2. Every attack trace valid under `baseSpec` remains valid under `cert.finalSpec`
   (monotonic zero-regression preservation),
3. `cert.finalSpec` is provably non-vacuous on `safeSys`, and
4. Every mutant `m ∈ mutants` has its safety provably DISPROVED under
   `cert.finalSpec` inside the Lean 4 kernel. -/
theorem runLoop_sound {S A : Type}
    (baseSpec : BusinessSpec S A)
    (safeSys : CheckedSystem S A)
    (posTrace : AttackTrace S A)
    (mutants : List (CheckedSystem S A))
    (initialAttacks : List (String × AttackTrace S A))
    (propose : Feedback → Proposal S A)
    (maxRounds : Nat)
    (cert : Certificate S A)
    (hStr : runLoop baseSpec safeSys posTrace mutants initialAttacks propose maxRounds = .strengthened cert) :
    mutants ≠ [] ∧
    (∀ m tr, verifyAttackTrace baseSpec m tr = true → verifyAttackTrace cert.finalSpec m tr = true) ∧
    (∃ s, Reachable safeSys.isInit safeSys.stepRel s ∧ cert.finalSpec.anyThreatActive s = false) ∧
    (∀ m ∈ mutants, ¬ (∀ s, Reachable m.isInit m.stepRel s → cert.finalSpec.anyThreatActive s = false)) :=
  runLoopAux_sound baseSpec safeSys posTrace mutants propose
    maxRounds 0 baseSpec [] initialAttacks [] cert (fun _ h => h) hStr

/-! ## 4. AI-Amplified Business-Logic Design-Challenge Probes & Frontier Escalation -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Outcome of executing one business-logic design-challenge probe against a
candidate system or specification:
- `refuted`: caught a concrete business-logic flaw (split bypass, order
  arbitrage, replay double-credit, etc.) with a kernel-verified witness and
  structured AI remediation hint;
- `livenessBroken`: caught an over-constrained ("fake-safe") design where a
  mandatory legitimate business workflow became unreachable;
- `survived`: current bounded/finite challenge did not refute the design; emits
  structured `nextFrontier` obligations pushing the AI agent to escalate depth,
  boundaries, or multi-step compositions rather than stopping prematurely. -/
inductive DesignChallengeOutcome where
  | refuted (loopholeClass : String) (witness : Json) (aiHint : String)
  | livenessBroken (goalName : String) (reason : String) (aiHint : String)
  | survived (checkedCases : Nat) (nextFrontier : List String)

/-- Domain-agnostic, composable business-logic design-challenge probe evaluated
at the pipeline's late-bound `Budget`. -/
structure DesignChallengeProbe where
  name : String
  loopholeClass : String
  run : Budget → DesignChallengeOutcome

/-- Construct a kernel-backed split-order / structuring bypass challenge probe
powered directly by `Oracle.searchSplitBypass`. -/
def DesignChallengeProbe.ofSplitBypass {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String)
    (law : SplitBypassLaw S A)
    (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidateSplits : List (A × List A))
    (encodeWitness : Oracle.SplitBypassWitness S A → Json) : DesignChallengeProbe :=
  { name := label
    loopholeClass := "split-order-bypass"
    run := fun b =>
      match Oracle.searchSplitBypass law sysName isInit stepFn seedTraces candidateSplits with
      | some w =>
          .refuted "split-order-bypass"
            (Json.mkObj
              [ ("law", .str law.name),
                ("severity", .str law.severity),
                ("splitLength", Lean.toJson w.splitSteps.length),
                ("witness", encodeWitness w) ])
            s!"Design flaw refuted: '{law.name}' bypassed by splitting into {w.splitSteps.length} admitted step(s); enforce aggregate/cumulative window guard instead of per-step check."
      | none =>
          .survived (seedTraces.length * candidateSplits.length)
            [ s!"escalate:{label}:probe-3-way-splits-near-threshold",
              s!"escalate:{label}:increase-seed-depth-to-{b.maxDepth + 2}" ] }

/-- Construct a kernel-backed 2-sequence order-dependence / replay arbitrage
challenge probe powered directly by `Oracle.searchSequenceArbitrage`. -/
def DesignChallengeProbe.ofSequenceArbitrage {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String)
    (law : SequenceArbitrageLaw S A)
    (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidatePairs : List (List A × List A))
    (encodeWitness : Oracle.SequenceArbitrageWitness S A → Json) : DesignChallengeProbe :=
  { name := label
    loopholeClass := law.kind
    run := fun b =>
      match Oracle.searchSequenceArbitrage law sysName isInit stepFn seedTraces candidatePairs with
      | some w =>
          .refuted law.kind
            (Json.mkObj
              [ ("law", .str law.name),
                ("kind", .str law.kind),
                ("severity", .str law.severity),
                ("branchALength", Lean.toJson w.branchA.length),
                ("branchBLength", Lean.toJson w.branchB.length),
                ("witness", encodeWitness w) ])
            s!"Design flaw refuted: '{law.name}' ({law.kind}) diverged between branchA ({w.branchA.length} step(s)) and branchB ({w.branchB.length} step(s)); add idempotency/order-serialization guard."
      | none =>
          .survived (seedTraces.length * candidatePairs.length)
            [ s!"escalate:{label}:probe-interleaved-3-step-sequences",
              s!"escalate:{label}:increase-seed-depth-to-{b.maxDepth + 2}" ] }

/-- Construct a kernel-backed mandatory business-workflow liveness probe powered
directly by `Oracle.searchWorkflowWitness`. Fails closed if the required
business workflow cannot reach its goal cleanly within `b.maxDepth`, catching
AI over-constraining ("safe only because real business flows are broken"). -/
def DesignChallengeProbe.ofWorkflowLiveness {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String)
    (spec : BusinessSpec S A)
    (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (initStates : List S)
    (goal : WorkflowGoal S) : DesignChallengeProbe :=
  { name := label
    loopholeClass := "workflow-liveness"
    run := fun b =>
      match Oracle.searchWorkflowWitness spec sysName isInit stepFn initStates goal b.maxDepth with
      | some tr =>
          .survived (tr.length + 1)
            [ s!"workflow-verified:{goal.name}:depth-{tr.length}:challenge-adversarial-interleavings" ]
      | none =>
          .livenessBroken goal.name
            s!"mandatory workflow '{goal.name}' unreachable without threats within depth {b.maxDepth}"
            s!"Possible over-constraining: relax guard or verify preconditions for '{goal.name}' ({goal.description}), or increase maxDepth above {b.maxDepth}." }

/-- **Kernel Soundness (Split-Bypass Probe)**: whenever
`DesignChallengeProbe.ofSplitBypass` reports `.refuted`, the underlying
`SplitBypassLaw` is constructively disproved inside the Lean 4 kernel. -/
theorem DesignChallengeProbe.ofSplitBypass_refuted_disproves {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String) (law : SplitBypassLaw S A) (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A)) (candidateSplits : List (A × List A))
    (encodeWitness : Oracle.SplitBypassWitness S A → Json) (b : Budget)
    (cls : String) (wit : Json) (hint : String)
    (hRef : (DesignChallengeProbe.ofSplitBypass label law sysName isInit stepFn
      seedTraces candidateSplits encodeWitness).run b = .refuted cls wit hint) :
    ∃ w : Oracle.SplitBypassWitness S A,
      Oracle.verifySplitBypass law (CheckedSystem.ofForwardStep sysName isInit stepFn)
        (Oracle.forwardActionBlocked stepFn) w = true := by
  unfold DesignChallengeProbe.ofSplitBypass at hRef
  dsimp only at hRef
  cases hSearch : Oracle.searchSplitBypass law sysName isInit stepFn seedTraces candidateSplits with
  | none => rw [hSearch] at hRef; cases hRef
  | some w =>
      exact ⟨w, Oracle.searchSplitBypass_sound law sysName isInit stepFn seedTraces candidateSplits w hSearch⟩

/-- **Kernel Soundness (Sequence-Arbitrage Probe)**: whenever
`DesignChallengeProbe.ofSequenceArbitrage` reports `.refuted`, the underlying
`SequenceArbitrageLaw` is constructively disproved inside the Lean 4 kernel. -/
theorem DesignChallengeProbe.ofSequenceArbitrage_refuted_disproves {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String) (law : SequenceArbitrageLaw S A) (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A)) (candidatePairs : List (List A × List A))
    (encodeWitness : Oracle.SequenceArbitrageWitness S A → Json) (b : Budget)
    (cls : String) (wit : Json) (hint : String)
    (hRef : (DesignChallengeProbe.ofSequenceArbitrage label law sysName isInit stepFn
      seedTraces candidatePairs encodeWitness).run b = .refuted cls wit hint) :
    ∃ w : Oracle.SequenceArbitrageWitness S A,
      Oracle.verifySequenceArbitrage law (CheckedSystem.ofForwardStep sysName isInit stepFn) w = true := by
  unfold DesignChallengeProbe.ofSequenceArbitrage at hRef
  dsimp only at hRef
  cases hSearch : Oracle.searchSequenceArbitrage law sysName isInit stepFn seedTraces candidatePairs with
  | none => rw [hSearch] at hRef; cases hRef
  | some w =>
      exact ⟨w, Oracle.searchSequenceArbitrage_sound law sysName isInit stepFn seedTraces candidatePairs w hSearch⟩

/-- **Kernel Soundness (Workflow-Liveness Probe)**: whenever
`DesignChallengeProbe.ofWorkflowLiveness` reports `.survived`, the mandatory
`WorkflowGoal` is constructively proved reachable without threats inside the
Lean 4 kernel. -/
theorem DesignChallengeProbe.ofWorkflowLiveness_survived_certifies {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String) (spec : BusinessSpec S A) (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (initStates : List S) (goal : WorkflowGoal S) (b : Budget)
    (casesChecked : Nat) (frontier : List String)
    (hOk : (DesignChallengeProbe.ofWorkflowLiveness label spec sysName isInit stepFn
      initStates goal).run b = .survived casesChecked frontier) :
    ∃ s, Reachable isInit (fun s a s' => (a, s') ∈ stepFn s) s ∧
      spec.anyThreatActive s = false ∧ goal.isReached s = true := by
  unfold DesignChallengeProbe.ofWorkflowLiveness at hOk
  dsimp only at hOk
  cases hSearch : Oracle.searchWorkflowWitness spec sysName isInit stepFn initStates goal b.maxDepth with
  | none => rw [hSearch] at hOk; cases hOk
  | some tr =>
      exact Oracle.verifyWorkflowWitness_certifies_reachability spec
        (CheckedSystem.ofForwardStep sysName isInit stepFn) goal tr
        (Oracle.searchWorkflowWitness_sound spec sysName isInit stepFn initStates goal b.maxDepth tr hSearch)

/-- Construct a kernel-backed rounding / fee-dust arbitrage probe powered by
`Oracle.searchRoundingArbitrage` (zero SMT in the proof TCB). -/
def DesignChallengeProbe.ofRoundingArbitrage {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String)
    (law : RoundingArbitrageLaw S A)
    (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidates : List (A × List A))
    (encodeWitness : Oracle.RoundingArbitrageWitness S A → Json) : DesignChallengeProbe :=
  { name := label
    loopholeClass := "rounding-dust-arbitrage"
    run := fun b =>
      match Oracle.searchRoundingArbitrage law sysName isInit stepFn seedTraces candidates with
      | some w =>
          .refuted "rounding-dust-arbitrage"
            (Json.mkObj
              [ ("law", .str law.name),
                ("severity", .str law.severity),
                ("atomicMetric", Lean.toJson (law.valueMetric w.atomicNext)),
                ("splitMetric", Lean.toJson (law.valueMetric w.splitFinalState)),
                ("witness", encodeWitness w) ])
            s!"Design flaw refuted: '{law.name}' exploited via integer truncation/rounding ({law.valueMetric w.atomicNext} vs {law.valueMetric w.splitFinalState}); switch to conservative ceiling/floor rounding or explicit remainder-bucket conservation."
      | none =>
          .survived (seedTraces.length * candidates.length)
            [ s!"escalate:{label}:probe-prime-and-coprime-micro-splits",
              s!"escalate:{label}:increase-seed-depth-to-{b.maxDepth + 2}" ] }

/-- Construct a kernel-backed reentrant-callback / cross-workflow interaction
probe powered by `Oracle.searchReentrancyBypass`. -/
def DesignChallengeProbe.ofReentrancyBypass {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String)
    (law : ReentrancyInteractionLaw S A)
    (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A))
    (candidateSeqs : List (List A))
    (encodeWitness : Oracle.ReentrancyWitness S A → Json) : DesignChallengeProbe :=
  { name := label
    loopholeClass := "reentrancy-callback-bypass"
    run := fun b =>
      match Oracle.searchReentrancyBypass law sysName isInit stepFn seedTraces candidateSeqs with
      | some w =>
          .refuted "reentrancy-callback-bypass"
            (Json.mkObj
              [ ("law", .str law.name),
                ("severity", .str law.severity),
                ("interleavedLength", Lean.toJson w.interleavedSteps.length),
                ("witness", encodeWitness w) ])
            s!"Design flaw refuted: '{law.name}' broken by reentrant callback sequence ({w.interleavedSteps.length} step(s)); enforce checks-effects-interactions state commit or reentrancy mutex before external dispatch."
      | none =>
          .survived (seedTraces.length * candidateSeqs.length)
            [ s!"escalate:{label}:probe-nested-callback-depth-{b.maxDepth + 2}",
              s!"escalate:{label}:cross-workflow-interleaving-via-quint-tlc" ] }

/-- Zero-trust bridge lifting external Quint (`sim`, `tlc`, `apalache`) ITF
counterexample traces directly into `DesignChallengeProbe`, replaying every step
against `spec` and `sys` inside Lean's kernel via `Oracle.verifyItf`. -/
def DesignChallengeProbe.ofItfRefutation {S A : Type}
    (label : String)
    (spec : BusinessSpec S A)
    (sys : CheckedSystem S A)
    (decodeState : LeanPoo.Quint.Itf.ItfState → Option S)
    (decodeAction : Option String → Option A)
    (candidateTraces : List LeanPoo.Quint.Itf.ItfTrace) : DesignChallengeProbe :=
  { name := label
    loopholeClass := "external-itf-refutation"
    run := fun b =>
      match candidateTraces.find? fun itf => Oracle.verifyItf spec sys decodeState decodeAction itf with
      | some itf =>
          .refuted "external-itf-refutation"
            (Json.mkObj
              [ ("spec", .str spec.name),
                ("system", .str sys.name),
                ("itfStates", Lean.toJson itf.states.length) ])
            s!"External Quint/TLC ITF trace ({itf.states.length} states) kernel-verified as concrete safety refutation against '{spec.name}'."
      | none =>
          .survived candidateTraces.length
            [ s!"escalate:{label}:run-quint-tlc-depth-{b.maxDepth + 4}-and-replay-itf" ] }

/-- **Kernel Soundness (Rounding-Arbitrage Probe)**: `.refuted` constructively
proves a kernel-verified `RoundingArbitrageWitness`. -/
theorem DesignChallengeProbe.ofRoundingArbitrage_refuted_disproves {S A : Type}
    [DecidableEq S] [DecidableEq A]
    (label : String) (law : RoundingArbitrageLaw S A) (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A)) (candidates : List (A × List A))
    (encodeWitness : Oracle.RoundingArbitrageWitness S A → Json) (b : Budget)
    (cls : String) (wit : Json) (hint : String)
    (hRef : (DesignChallengeProbe.ofRoundingArbitrage label law sysName isInit stepFn
      seedTraces candidates encodeWitness).run b = .refuted cls wit hint) :
    ∃ w : Oracle.RoundingArbitrageWitness S A,
      Oracle.verifyRoundingArbitrage law (CheckedSystem.ofForwardStep sysName isInit stepFn) w = true := by
  unfold DesignChallengeProbe.ofRoundingArbitrage at hRef; dsimp only at hRef
  cases hSearch : Oracle.searchRoundingArbitrage law sysName isInit stepFn seedTraces candidates with
  | none => rw [hSearch] at hRef; cases hRef
  | some w => exact ⟨w, Oracle.searchRoundingArbitrage_sound law sysName isInit stepFn seedTraces candidates w hSearch⟩

/-- **Kernel Soundness (Reentrancy-Bypass Probe)**: `.refuted` constructively
proves a kernel-verified `ReentrancyWitness`. -/
theorem DesignChallengeProbe.ofReentrancyBypass_refuted_disproves {S A : Type}
    [DecidableEq S] [DecidableEq A]
    (label : String) (law : ReentrancyInteractionLaw S A) (sysName : String)
    (isInit : S → Bool) (stepFn : S → List (A × S))
    (seedTraces : List (AttackTrace S A)) (candidateSeqs : List (List A))
    (encodeWitness : Oracle.ReentrancyWitness S A → Json) (b : Budget)
    (cls : String) (wit : Json) (hint : String)
    (hRef : (DesignChallengeProbe.ofReentrancyBypass label law sysName isInit stepFn
      seedTraces candidateSeqs encodeWitness).run b = .refuted cls wit hint) :
    ∃ w : Oracle.ReentrancyWitness S A,
      Oracle.verifyReentrancyBypass law (CheckedSystem.ofForwardStep sysName isInit stepFn) w = true := by
  unfold DesignChallengeProbe.ofReentrancyBypass at hRef; dsimp only at hRef
  cases hSearch : Oracle.searchReentrancyBypass law sysName isInit stepFn seedTraces candidateSeqs with
  | none => rw [hSearch] at hRef; cases hRef
  | some w => exact ⟨w, Oracle.searchReentrancyBypass_sound law sysName isInit stepFn seedTraces candidateSeqs w hSearch⟩

/-- **Kernel Soundness (Zero-Trust External ITF Probe)**: `.refuted`
constructively disproves safety of `sys` against `spec` inside Lean's kernel
with zero trust in the external model checker. -/
theorem DesignChallengeProbe.ofItfRefutation_refuted_disproves {S A : Type}
    (label : String) (spec : BusinessSpec S A) (sys : CheckedSystem S A)
    (decodeState : LeanPoo.Quint.Itf.ItfState → Option S)
    (decodeAction : Option String → Option A)
    (candidateTraces : List LeanPoo.Quint.Itf.ItfTrace) (b : Budget)
    (cls : String) (wit : Json) (hint : String)
    (hRef : (DesignChallengeProbe.ofItfRefutation label spec sys decodeState decodeAction
      candidateTraces).run b = .refuted cls wit hint) :
    ¬ (∀ s, Reachable sys.isInit sys.stepRel s → spec.anyThreatActive s = false) := by
  unfold DesignChallengeProbe.ofItfRefutation at hRef; dsimp only at hRef
  cases hFind : candidateTraces.find? (fun itf => Oracle.verifyItf spec sys decodeState decodeAction itf) with
  | none => rw [hFind] at hRef; cases hRef
  | some itf =>
      exact Oracle.verifyItf_disproves_safety spec sys decodeState decodeAction itf
        (List.find?_some hFind)

/-- Evaluate a list of `DesignChallengeProbe`s against `b`, failing closed on
empty probe lists, concrete business-logic design refutations, and broken
mandatory workflow liveness, while emitting structured AI escalation frontier
obligations when current probes survive. -/
def evalDesignChallengeProbes (targetName : String) (b : Budget)
    (probes : List DesignChallengeProbe) : Verdict :=
  if probes.isEmpty then
    .vacuous s!"target '{targetName}' declares zero business-logic design-challenge probes"
  else
    let rec go : List DesignChallengeProbe → Nat → List String → Verdict
      | [], totalCases, frontier =>
          .passed (Json.mkObj
            [ ("probesChecked", Lean.toJson probes.length),
              ("totalCasesChecked", Lean.toJson totalCases),
              ("recommendedNextDepth", Lean.toJson (b.maxDepth + 2)),
              ("aiEscalationFrontier", .arr (frontier.map Json.str).toArray) ])
      | p :: rest, totalCases, frontier =>
          match p.run b with
          | .refuted cls wit hint =>
              .refuted p.name (Json.mkObj
                [ ("loopholeClass", .str cls),
                  ("witness", wit),
                  ("aiRemediationHint", .str hint) ])
          | .livenessBroken goalName reason hint =>
              .rejected "workflow-liveness-broken"
                s!"design probe '{p.name}': {reason}"
                (Json.mkObj
                  [ ("probe", .str p.name),
                    ("goalName", .str goalName),
                    ("reason", .str reason),
                    ("aiRemediationHint", .str hint) ])
          | .survived n nextF =>
              go rest (totalCases + n) (frontier ++ nextF)
    go probes 0 []

theorem evalDesignChallengeProbes_rejects_empty (targetName : String) (b : Budget) :
    (evalDesignChallengeProbes targetName b []).isPassed = false := rfl

theorem evalDesignChallengeProbes_catches_refuted
    (targetName : String) (b : Budget)
    (p : DesignChallengeProbe) (rest : List DesignChallengeProbe)
    (cls : String) (wit : Json) (hint : String)
    (hHit : p.run b = .refuted cls wit hint) :
    (evalDesignChallengeProbes targetName b (p :: rest)).isPassed = false := by
  unfold evalDesignChallengeProbes
  simp [evalDesignChallengeProbes.go, hHit, Verdict.isPassed]

theorem evalDesignChallengeProbes_catches_broken_liveness
    (targetName : String) (b : Budget)
    (p : DesignChallengeProbe) (rest : List DesignChallengeProbe)
    (goalName reason hint : String)
    (hHit : p.run b = .livenessBroken goalName reason hint) :
    (evalDesignChallengeProbes targetName b (p :: rest)).isPassed = false := by
  unfold evalDesignChallengeProbes
  simp [evalDesignChallengeProbes.go, hHit, Verdict.isPassed]

end LeanPoo.Challenge.Strengthening
