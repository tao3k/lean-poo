/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Refutation, Proof-Self-Challenge & Anti-Translator Prototypes
  (`LeanPoo.Challenge.Refutation`).

  Provides a domain-agnostic, extensible `Target` bundle and reusable semantic
  challenge prototypes composable into any `LeanPoo.Challenge.Pipeline`:
  - `nonVacuity` (`sealed`): challenges the proof/spec itself, rejecting
    vacuously true specifications with `.vacuous`.
  - `backwardRefute` (`sealed`): wraps `LeanPoo.Business.refuteBusinessThreats`
    and `LeanPoo.Verification.backwardSearch` to synthesize shortest concrete
    counterexample traces from threat targets back to init.
  - `mutation` (`sealed`): defeats mechanical 1-to-1 translation by requiring
    semantic mutants to be killed (`Verdict.translatorTrap`).
  - `relational`: challenges 2-trace economic & algebraic hyperproperties
    (`leanpoo.counterexample.v1`).
  - `differential`: challenges candidate implementations against independent
    reference or metamorphic oracles.
  - `addStage`: open constructor allowing agents and domains to compose
    arbitrary custom challenge prototypes without library changes.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Challenge.Contract
import LeanPoo.Business.Projection
import LeanPoo.Verification.RefinementPremisesModel

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint

/-! ## 1. Unified Open Challenge Target -/

/-- One semantic mutant challenging whether a specification/oracle actually
catches injected design flaws (anti-translator verification). -/
structure MutantProbe where
  name : String
  mandatory : Bool := true
  killed : Bool
  detail : String := ""
  deriving DecidableEq, Repr

/-- Lift a `FaultCaseVerdict` from `ConformanceModel` into a `MutantProbe`. -/
def MutantProbe.ofFaultVerdict (v : FaultCaseVerdict) (mandatory : Bool := true) :
    MutantProbe :=
  { name := v.caseName
    mandatory := mandatory
    killed := v.killed }

/-- Budget-parameterized backward-search refutation probe.
Returns `some counterexampleJson` when a threat state is reachable from init. -/
structure BackwardProbe where
  name : String
  search : Nat → Nat → Option Json

/-- Lift any `BusinessSpec` + `BackwardSystem` into a `BackwardProbe` backed
directly by `LeanPoo.Business.refuteBusinessThreats`. -/
def BackwardProbe.ofBusinessSpec {S A : Type} [DecidableEq S]
    (label : String)
    (spec : BusinessSpec S A)
    (sys : BackwardSystem S A)
    (states : List S)
    (encodeTrace : AttackTrace S A → Json) : BackwardProbe :=
  { name := label
    search := fun maxDepth maxExpanded =>
      match refuteBusinessThreats spec sys states maxDepth maxExpanded with
      | .refuted tr => some (encodeTrace tr)
      | _ => none }

/-- One host-code callsite-guard check binding formal preconditions to concrete
host source text (e.g. Scheme, C, Rust). -/
structure HostGuardProbe where
  label : String
  spec : CallsiteGuardSpec
  sourceText : String
  filePath : String := "<host>"
  deriving DecidableEq, Repr

/-- Domain-agnostic, open target bundle challenged by a `Pipeline`.
Callers may also attach arbitrary domain-specific data in `metadata` or custom
probes in `extraProbes` for bespoke prototype stages. -/
structure Target where
  name : String
  positiveWitnesses : List (String × Bool) := []
  backwardProbes : List BackwardProbe := []
  mutants : List MutantProbe := []
  relationalProbes : List (String × Option CounterexampleWitness) := []
  differentialProbes : List (String × Option Json) := []
  quintSpec? : Option QntSpec := none
  contractNodes : List ContractNodeSpec := []
  hostGuards : List HostGuardProbe := []
  metadata : Json := Json.mkObj []

/-! ## 2. Refutation & Self-Challenge Evaluators -/

/-- `non-vacuity` evaluator: demands at least one passing positive witness so
specs that hold only by rejecting all behavior fail closed. -/
def evalNonVacuity (_b : Budget) (target : Target) : Verdict :=
  let passing := target.positiveWitnesses.filter fun kv => kv.2
  if passing.isEmpty then
    .vacuous s!"target '{target.name}' has zero passing positive witnesses (vacuous specification)"
  else
    .passed (Json.mkObj
      [ ("witnessCount", Lean.toJson target.positiveWitnesses.length),
        ("passingWitnesses", .arr (passing.map fun kv => Json.str kv.1).toArray) ])

/-- `backward-refute` evaluator: executes every backward-search probe at the
late-bound `budget`, refuting on the first reachable attack. -/
def evalBackwardRefute (b : Budget) (target : Target) : Verdict :=
  let rec go : List BackwardProbe → Verdict
    | [] =>
        .passed (Json.mkObj
          [ ("probesChecked", Lean.toJson target.backwardProbes.length),
            ("maxDepth", Lean.toJson b.maxDepth),
            ("maxExpanded", Lean.toJson b.maxExpanded) ])
    | p :: rest =>
        match p.search b.maxDepth b.maxExpanded with
        | some cex => .refuted p.name cex
        | none => go rest
  go target.backwardProbes

/-- `mutation-challenge` evaluator: defeats mechanical 1-to-1 translation by
demanding a non-empty mutant suite, at least one kill, and 100% kill rate on
all `mandatory` semantic mutants. -/
def evalMutationChallenge (_b : Budget) (target : Target) : Verdict :=
  if target.mutants.isEmpty then
    .translatorTrap
      s!"target '{target.name}' declares zero semantic mutants (cannot verify anti-translator bug-finding power)"
      []
  else
    let killed := target.mutants.filter fun m => m.killed
    let survivingMandatory := target.mutants.filter fun m => m.mandatory && !m.killed
    if killed.isEmpty then
      .translatorTrap
        s!"target '{target.name}' killed 0/{target.mutants.length} mutants (mechanical translator trap)"
        (target.mutants.map MutantProbe.name)
    else if !survivingMandatory.isEmpty then
      .translatorTrap
        s!"target '{target.name}' failed to kill {survivingMandatory.length} mandatory mutant(s)"
        (survivingMandatory.map MutantProbe.name)
    else
      .passed (Json.mkObj
        [ ("totalMutants", Lean.toJson target.mutants.length),
          ("killedMutants", Lean.toJson killed.length) ])

/-- `relational-refute` evaluator: checks 2-trace economic and algebraic
hyperproperty probes (`leanpoo.counterexample.v1`). -/
def evalRelationalRefute (_b : Budget) (target : Target) : Verdict :=
  let rec go : List (String × Option CounterexampleWitness) → Verdict
    | [] =>
        .passed (Json.mkObj
          [ ("relationalProbesChecked", Lean.toJson target.relationalProbes.length) ])
    | (label, some w) :: _ =>
        .refuted label w.toJson
    | (_, none) :: rest =>
        go rest
  go target.relationalProbes

/-- `differential-probe` evaluator: checks reference-vs-candidate differential
or metamorphic divergences. -/
def evalDifferentialProbe (_b : Budget) (target : Target) : Verdict :=
  let rec go : List (String × Option Json) → Verdict
    | [] =>
        .passed (Json.mkObj
          [ ("differentialProbesChecked", Lean.toJson target.differentialProbes.length) ])
    | (label, some cex) :: _ =>
        .refuted label cex
    | (_, none) :: rest =>
        go rest
  go target.differentialProbes

/-! ## 3. Named Refutation Stages & Open Composable POO Prototypes -/

def nonVacuityStage : Stage Target :=
  { name := "non-vacuity", category := "proof-self-challenge", sealed := true, run := evalNonVacuity }

def backwardRefuteStage : Stage Target :=
  { name := "backward-refute", category := "design-refutation", sealed := true, run := evalBackwardRefute }

def mutationChallengeStage : Stage Target :=
  { name := "mutation-challenge", category := "anti-translator", sealed := true, run := evalMutationChallenge }

def relationalRefuteStage : Stage Target :=
  { name := "relational-refute", category := "hyperproperty-refutation", sealed := false, run := evalRelationalRefute }

def differentialProbeStage : Stage Target :=
  { name := "differential-probe", category := "differential-oracle", sealed := false, run := evalDifferentialProbe }

/-- Open prototype mixin inserting any `Stage Target` via `upsertStage`. -/
def addStage {Target : Type} (st : Stage Target) : Mixin Target :=
  fun _ inherited => { inherited with stages := upsertStage inherited.stages st }

/-- Non-vacuity proof-self-challenge prototype (`sealed`). -/
def nonVacuity : Mixin Target := addStage nonVacuityStage

/-- Backward goal-directed refutation prototype (`sealed`). -/
def backwardRefute : Mixin Target := addStage backwardRefuteStage

/-- Anti-translator semantic mutant-killing prototype (`sealed`). -/
def mutation : Mixin Target := addStage mutationChallengeStage

/-- 2-trace relational & economic hyperproperty refutation prototype. -/
def relational : Mixin Target := addStage relationalRefuteStage

/-- Differential / metamorphic divergence challenge prototype. -/
def differential : Mixin Target := addStage differentialProbeStage

/-! ## 4. Kernel-Proved Refutation & Anti-Translator Theorems -/

theorem nonVacuityStage_rejects_empty_witnesses
    (b : Budget) (target : Target)
    (hEmpty : target.positiveWitnesses = []) :
    (nonVacuityStage.run b target).isPassed = false := by
  simp [nonVacuityStage, evalNonVacuity, hEmpty, Verdict.isPassed]

theorem nonVacuityStage_rejects_all_false_witnesses
    (b : Budget) (target : Target)
    (hNone : target.positiveWitnesses.filter (fun kv => kv.2) = []) :
    (nonVacuityStage.run b target).isPassed = false := by
  simp [nonVacuityStage, evalNonVacuity, hNone, Verdict.isPassed]

theorem mutationStage_rejects_empty_mutants
    (b : Budget) (target : Target)
    (hEmpty : target.mutants = []) :
    (mutationChallengeStage.run b target).isPassed = false := by
  simp [mutationChallengeStage, evalMutationChallenge, hEmpty, Verdict.isPassed]

theorem mutationStage_rejects_zero_kills
    (b : Budget) (target : Target)
    (hZero : target.mutants.filter (fun m => m.killed) = []) :
    (mutationChallengeStage.run b target).isPassed = false := by
  unfold mutationChallengeStage evalMutationChallenge
  dsimp only
  cases hEmp : target.mutants.isEmpty with
  | true => rfl
  | false => simp [hZero, Verdict.isPassed]

theorem mutationStage_rejects_surviving_mandatory
    (b : Budget) (target : Target)
    (m : MutantProbe) (hMem : m ∈ target.mutants)
    (hMand : m.mandatory = true) (hSurv : m.killed = false) :
    (mutationChallengeStage.run b target).isPassed = false := by
  have hNonEmpty : target.mutants.isEmpty = false := by
    cases hL : target.mutants with
    | nil => rw [hL] at hMem; cases hMem
    | cons _ _ => rfl
  have hSurvMem : m ∈ target.mutants.filter (fun x => x.mandatory && !x.killed) := by
    rw [List.mem_filter]
    exact ⟨hMem, by simp [hMand, hSurv]⟩
  have hSurvNonEmpty : (target.mutants.filter (fun x => x.mandatory && !x.killed)).isEmpty = false := by
    cases hF : target.mutants.filter (fun x => x.mandatory && !x.killed) with
    | nil => rw [hF] at hSurvMem; cases hSurvMem
    | cons _ _ => rfl
  unfold mutationChallengeStage evalMutationChallenge
  dsimp only
  rw [hNonEmpty]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases (target.mutants.filter fun m => m.killed).isEmpty with
  | true => rfl
  | false =>
      rw [hSurvNonEmpty]
      rfl

theorem backwardStage_rejects_first_counterexample
    (b : Budget) (target : Target)
    (p : BackwardProbe) (rest : List BackwardProbe) (cex : Json)
    (hProbes : target.backwardProbes = p :: rest)
    (hHit : p.search b.maxDepth b.maxExpanded = some cex) :
    backwardRefuteStage.run b target = .refuted p.name cex := by
  unfold backwardRefuteStage evalBackwardRefute
  dsimp only
  rw [hProbes]
  simp [evalBackwardRefute.go, hHit]

theorem relationalStage_rejects_first_counterexample
    (b : Budget) (target : Target)
    (label : String) (w : CounterexampleWitness)
    (rest : List (String × Option CounterexampleWitness))
    (hProbes : target.relationalProbes = (label, some w) :: rest) :
    relationalRefuteStage.run b target = .refuted label w.toJson := by
  unfold relationalRefuteStage evalRelationalRefute
  dsimp only
  rw [hProbes]
  rfl

end LeanPoo.Challenge
