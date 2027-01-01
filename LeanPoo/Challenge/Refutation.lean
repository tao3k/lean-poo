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
import LeanPoo.Challenge.SurfaceModel
import LeanPoo.Business.Projection
import LeanPoo.Verification.RefinementPremisesModel
import LeanPoo.Quint.Bridge
import LeanPoo.Quint.Orchestrator

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint
open LeanPoo.Quint.Bridge
open LeanPoo.Quint.Orchestrator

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

/-- Kernel-backed `MutantProbe` constructor powered directly by
`LeanPoo.Business.refuteBusinessThreats`: `killed := true` holds ONLY when
backward search actually synthesizes a valid counterexample trace refuting the
mutant's safety. -/
def MutantProbe.ofBackwardSpec {S A : Type} [DecidableEq S]
    (name : String)
    (spec : BusinessSpec S A)
    (mutantSys : BackwardSystem S A)
    (states : List S)
    (maxDepth maxExpanded : Nat)
    (mandatory : Bool := true) : MutantProbe :=
  match refuteBusinessThreats spec mutantSys states maxDepth maxExpanded with
  | .refuted tr =>
      { name := name
        mandatory := mandatory
        killed := true
        detail := s!"refuted via backward search ({tr.length} step(s))" }
  | .exhausted expanded =>
      { name := name
        mandatory := mandatory
        killed := false
        detail := s!"survived backward search ({expanded} state(s) expanded)" }
  | .budgetExceeded expanded =>
      { name := name
        mandatory := mandatory
        killed := false
        detail := s!"backward search budget exceeded ({expanded} state(s) expanded)" }

/-- Kernel-backed `MutantProbe` constructor powered directly by
`LeanPoo.Business.refuteEconomicLaw`: `killed := true` holds ONLY when an
explicit counterexample witness refutes the law. -/
def MutantProbe.ofEconomicLaw {α : Type}
    (name : String)
    (law : EconomicLaw α)
    (mandatory : Bool := true) : MutantProbe :=
  match refuteEconomicLaw law with
  | some _ =>
      { name := name
        mandatory := mandatory
        killed := true
        detail := s!"refuted economic law '{law.name}'" }
  | none =>
      { name := name
        mandatory := mandatory
        killed := false
        detail := s!"economic law '{law.name}' held on all candidate witnesses" }

/-- Typed 4-way outcome of a backward-search refutation probe, preserving the
distinction between clean exhaustion, concrete refutation, budget exhaustion,
and vacuous (empty) threat targets so none of the failure modes can silently
masquerade as `.passed`. -/
inductive BackwardProbeOutcome where
  | exhausted (expanded : Nat)
  | refuted (counterexample : Json)
  | budgetExceeded (expanded : Nat)
  | vacuousThreat (reason : String)

/-- Budget-parameterized backward-search refutation probe. -/
structure BackwardProbe where
  name : String
  search : Nat → Nat → BackwardProbeOutcome

/-- Lift any `BusinessSpec` + `BackwardSystem` into a `BackwardProbe` backed
directly by `LeanPoo.Business.refuteBusinessThreats`. Fails closed if the
threat target set `states.filter spec.anyThreatActive` is empty (vacuous threat)
or if the search hits `budgetExceeded`. -/
def BackwardProbe.ofBusinessSpec {S A : Type} [DecidableEq S]
    (label : String)
    (spec : BusinessSpec S A)
    (sys : BackwardSystem S A)
    (states : List S)
    (encodeTrace : AttackTrace S A → Json) : BackwardProbe :=
  { name := label
    search := fun maxDepth maxExpanded =>
      if (states.filter spec.anyThreatActive).isEmpty then
        .vacuousThreat s!"probe '{label}' has zero threat states in finite state space"
      else
        match refuteBusinessThreats spec sys states maxDepth maxExpanded with
        | .refuted tr => .refuted (encodeTrace tr)
        | .exhausted n => .exhausted n
        | .budgetExceeded n => .budgetExceeded n }

/-- Lift a lightweight `Option Json` refutation oracle into a `BackwardProbe`. -/
def BackwardProbe.ofOptionSearch
    (label : String)
    (oracle : Nat → Nat → Option Json) : BackwardProbe :=
  { name := label
    search := fun maxDepth maxExpanded =>
      match oracle maxDepth maxExpanded with
      | some cex => .refuted cex
      | none => .exhausted 0 }

/-- Pure execution receipt bridging live Zero-CLI Rust FFI (`BridgeAuditReport`)
or multi-backend orchestration (`OrchestrationReport`) runs into
`LeanPoo.Challenge.evalQuintEscalation` without pulling IO into the pure kernel. -/
structure QuintExecutionReceipt where
  moduleName : String
  backend : String
  samplesExecuted : Nat
  stepsPerSample : Nat := 0
  status : String
  findingCount : Nat := 0
  mutantsTotal : Nat := 0
  mutantsKilled : Nat := 0
  deriving DecidableEq, Repr

instance : Lean.ToJson QuintExecutionReceipt where
  toJson r :=
    Json.mkObj
      [ ("moduleName", .str r.moduleName),
        ("backend", .str r.backend),
        ("samplesExecuted", Lean.toJson r.samplesExecuted),
        ("stepsPerSample", Lean.toJson r.stepsPerSample),
        ("status", .str r.status),
        ("findingCount", Lean.toJson r.findingCount),
        ("mutantsTotal", Lean.toJson r.mutantsTotal),
        ("mutantsKilled", Lean.toJson r.mutantsKilled) ]

/-- Construct a `QuintExecutionReceipt` directly from a live Zero-CLI
`BridgeAuditReport`. -/
def QuintExecutionReceipt.ofBridgeAudit
    (rep : BridgeAuditReport)
    (backend : String := "zero-cli-rust")
    (stepsPerSample : Nat := 0)
    (mutantsTotal : Nat := 0)
    (mutantsKilled : Nat := 0) : QuintExecutionReceipt :=
  { moduleName := rep.moduleName
    backend := backend
    samplesExecuted := rep.samples
    stepsPerSample := stepsPerSample
    status := rep.simStatus
    findingCount := rep.findings.length
    mutantsTotal := mutantsTotal
    mutantsKilled := mutantsKilled }

/-- Construct a `QuintExecutionReceipt` directly from a multi-backend
`OrchestrationReport`. -/
def QuintExecutionReceipt.ofOrchestration
    (rep : OrchestrationReport)
    (mutantsTotal : Nat := 0)
    (mutantsKilled : Nat := 0) : QuintExecutionReceipt :=
  let totalSamples := rep.outcomes.foldl (fun acc o => acc + o.samples) 0
  let maxSteps := rep.plan.stages.foldl (fun acc st => max acc st.maxSteps) 0
  let backendSummary :=
    String.intercalate "+" (rep.outcomes.map fun o => o.backend.asString)
  { moduleName := rep.moduleName
    backend := if backendSummary.isEmpty then "orchestrator" else backendSummary
    samplesExecuted := totalSamples
    stepsPerSample := maxSteps
    status := rep.finalStatus
    findingCount := rep.findings.length
    mutantsTotal := mutantsTotal
    mutantsKilled := mutantsKilled }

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
  quintReceipt? : Option QuintExecutionReceipt := none
  contractNodes : List ContractNodeSpec := []
  hostGuards : List HostGuardProbe := []
  surfaceProbes : List SurfaceCoverageProbe := []
  crossTableProbes : List CrossTableProbe := []
  matrixProbes : List MatrixParityProbe := []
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

/-- `backward-refute` evaluator: demands at least one probe and executes every
backward-search probe at the late-bound `budget`, failing closed on empty probe
lists, concrete attacks, vacuous threat predicates, and budget exhaustion. -/
def evalBackwardRefute (b : Budget) (target : Target) : Verdict :=
  if target.backwardProbes.isEmpty then
    .vacuous s!"target '{target.name}' declares zero backward-refute probes"
  else
    let rec go : List BackwardProbe → Nat → Verdict
      | [], totalExpanded =>
          .passed (Json.mkObj
            [ ("probesChecked", Lean.toJson target.backwardProbes.length),
              ("totalExpanded", Lean.toJson totalExpanded),
              ("maxDepth", Lean.toJson b.maxDepth),
              ("maxExpanded", Lean.toJson b.maxExpanded) ])
      | p :: rest, totalExpanded =>
          match p.search b.maxDepth b.maxExpanded with
          | .refuted cex => .refuted p.name cex
          | .vacuousThreat reason => .vacuous s!"backward probe '{p.name}': {reason}"
          | .budgetExceeded expanded =>
              .rejected "budget-exceeded"
                s!"backward probe '{p.name}' exceeded budget ({expanded} expanded; maxDepth={b.maxDepth}, maxExpanded={b.maxExpanded})"
                (Json.mkObj
                  [ ("probe", .str p.name),
                    ("expanded", Lean.toJson expanded),
                    ("maxDepth", Lean.toJson b.maxDepth),
                    ("maxExpanded", Lean.toJson b.maxExpanded) ])
          | .exhausted expanded => go rest (totalExpanded + expanded)
    go target.backwardProbes 0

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

/-- `relational-refute` evaluator: demands at least one 2-trace probe and
checks economic / algebraic hyperproperties (`leanpoo.counterexample.v1`). -/
def evalRelationalRefute (_b : Budget) (target : Target) : Verdict :=
  if target.relationalProbes.isEmpty then
    .vacuous s!"target '{target.name}' declares zero relational-refute probes"
  else
    let rec go : List (String × Option CounterexampleWitness) → Verdict
      | [] =>
          .passed (Json.mkObj
            [ ("relationalProbesChecked", Lean.toJson target.relationalProbes.length) ])
      | (label, some w) :: _ =>
          .refuted label w.toJson
      | (_, none) :: rest =>
          go rest
    go target.relationalProbes

/-- `differential-probe` evaluator: demands at least one differential probe and
checks reference-vs-candidate or metamorphic divergences. -/
def evalDifferentialProbe (_b : Budget) (target : Target) : Verdict :=
  if target.differentialProbes.isEmpty then
    .vacuous s!"target '{target.name}' declares zero differential probes"
  else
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

/-- **Kernel-Backed Mutant Kill Soundness (Backward Search)**: if
`MutantProbe.ofBackwardSpec` reports `killed = true`, then safety of
`mutantSys` against `spec` is provably FALSE inside the Lean 4 kernel. -/
theorem MutantProbe.ofBackwardSpec_killed_disproves_safety {S A : Type} [DecidableEq S]
    (name : String) (spec : BusinessSpec S A) (mutantSys : BackwardSystem S A)
    (states : List S) (maxDepth maxExpanded : Nat) (mandatory : Bool)
    (hKilled : (MutantProbe.ofBackwardSpec name spec mutantSys states maxDepth maxExpanded mandatory).killed = true) :
    ¬ (∀ s, Reachable mutantSys.isInit mutantSys.stepRel s → spec.anyThreatActive s = false) := by
  unfold MutantProbe.ofBackwardSpec at hKilled
  cases hRes : refuteBusinessThreats spec mutantSys states maxDepth maxExpanded with
  | exhausted _ => rw [hRes] at hKilled; cases hKilled
  | budgetExceeded _ => rw [hRes] at hKilled; cases hKilled
  | refuted tr =>
      exact refuteBusinessThreats_disproves_safety spec mutantSys states maxDepth maxExpanded tr hRes

/-- **Kernel-Backed Mutant Kill Soundness (Economic Law)**: if
`MutantProbe.ofEconomicLaw` reports `killed = true`, then `law.holds` is
provably NOT universally true inside the Lean 4 kernel. -/
theorem MutantProbe.ofEconomicLaw_killed_disproves_law {α : Type}
    (name : String) (law : EconomicLaw α) (mandatory : Bool)
    (hKilled : (MutantProbe.ofEconomicLaw name law mandatory).killed = true) :
    ¬ (∀ x, law.holds x = true) := by
  unfold MutantProbe.ofEconomicLaw at hKilled
  cases hRes : refuteEconomicLaw law with
  | none => rw [hRes] at hKilled; cases hKilled
  | some w => exact refuteEconomicLaw_disproves law w hRes

theorem backwardStage_rejects_empty_probes
    (b : Budget) (target : Target)
    (hEmpty : target.backwardProbes = []) :
    (backwardRefuteStage.run b target).isPassed = false := by
  simp [backwardRefuteStage, evalBackwardRefute, hEmpty, Verdict.isPassed]

theorem backwardStage_rejects_first_counterexample
    (b : Budget) (target : Target)
    (p : BackwardProbe) (rest : List BackwardProbe) (cex : Json)
    (hProbes : target.backwardProbes = p :: rest)
    (hHit : p.search b.maxDepth b.maxExpanded = .refuted cex) :
    backwardRefuteStage.run b target = .refuted p.name cex := by
  unfold backwardRefuteStage evalBackwardRefute
  dsimp only
  rw [hProbes]
  simp [evalBackwardRefute.go, hHit]

theorem backwardStage_rejects_budget_exceeded
    (b : Budget) (target : Target)
    (p : BackwardProbe) (rest : List BackwardProbe) (expanded : Nat)
    (hProbes : target.backwardProbes = p :: rest)
    (hHit : p.search b.maxDepth b.maxExpanded = .budgetExceeded expanded) :
    (backwardRefuteStage.run b target).isPassed = false := by
  unfold backwardRefuteStage evalBackwardRefute
  dsimp only
  rw [hProbes]
  simp [evalBackwardRefute.go, hHit, Verdict.isPassed]

theorem backwardStage_rejects_vacuous_threat
    (b : Budget) (target : Target)
    (p : BackwardProbe) (rest : List BackwardProbe) (reason : String)
    (hProbes : target.backwardProbes = p :: rest)
    (hHit : p.search b.maxDepth b.maxExpanded = .vacuousThreat reason) :
    (backwardRefuteStage.run b target).isPassed = false := by
  unfold backwardRefuteStage evalBackwardRefute
  dsimp only
  rw [hProbes]
  simp [evalBackwardRefute.go, hHit, Verdict.isPassed]

theorem relationalStage_rejects_empty_probes
    (b : Budget) (target : Target)
    (hEmpty : target.relationalProbes = []) :
    (relationalRefuteStage.run b target).isPassed = false := by
  simp [relationalRefuteStage, evalRelationalRefute, hEmpty, Verdict.isPassed]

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

theorem differentialStage_rejects_empty_probes
    (b : Budget) (target : Target)
    (hEmpty : target.differentialProbes = []) :
    (differentialProbeStage.run b target).isPassed = false := by
  simp [differentialProbeStage, evalDifferentialProbe, hEmpty, Verdict.isPassed]

end LeanPoo.Challenge
