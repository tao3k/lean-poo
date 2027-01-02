/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verification & Metatheory Audit Suite for `LeanPoo.Challenge`
  (`Tests/ChallengePipeline.lean`).

  Exercises:
  1. Vacuous-spec rejection (`defaultPipeline_rejects_vacuous_spec`).
  2. Mechanical 1-to-1 translator-trap detection (`defaultPipeline_rejects_translator_trap`
     & `mutationStage_rejects_surviving_mandatory`).
  3. Concrete backward-search attack synthesis wired via `BackwardProbe.ofBusinessSpec`.
  4. Unclosed Assume-Guarantee frontier & missing host guard detection via
     `fullAuditPipeline`.
  5. Open prototype extensibility: agent-defined custom challenge prototype
     registered dynamically in `PrototypeRegistry` and invoked via `Lean.Data.Json`
     (`"prototypes": [...]` + free-form `"params"`), with monotonic `$sealed`
     preservation even under adversarial child prototype stripping.
  6. C4-guarded `Lean.Data.Json` non-bypassability (`applyJsonConfig`).
  7. Full `#print axioms` audit (`0 sorryAx`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Audit
import LeanPoo.Challenge.JsonSchedule

namespace Tests.ChallengePipeline

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Business
open LeanPoo.Proof
open LeanPoo.Verification
open LeanPoo.Quint

/-! ## 1. Generic State Machine Fixture for Backward Refutation -/

private structure ToyState where
  armed : Bool
  locked : Bool
  releasedWhileLocked : Bool
  deriving DecidableEq, Repr

private inductive ToyAction where
  | arm
  | lock
  | buggyRelease
  | safeRelease
  deriving DecidableEq, Repr

private def allToyStates : List ToyState :=
  [false, true].flatMap fun a =>
    [false, true].flatMap fun l =>
      [false, true].map fun r => ⟨a, l, r⟩

private def allToyActions : List ToyAction :=
  [.arm, .lock, .buggyRelease, .safeRelease]

private def buggyStep (s : ToyState) (a : ToyAction) : Option ToyState :=
  match a with
  | .arm => some { s with armed := true }
  | .lock => some { s with locked := true }
  | .buggyRelease =>
      if s.armed then some { s with releasedWhileLocked := s.releasedWhileLocked || s.locked } else none
  | .safeRelease =>
      if s.armed && !s.locked then some s else none

private def buggyNext (s : ToyState) : List (ToyAction × ToyState) :=
  allToyActions.filterMap fun a => (buggyStep s a).map (a, ·)

private def buggySys : BackwardSystem ToyState ToyAction where
  isInit s := !s.armed && !s.locked && !s.releasedWhileLocked
  stepRel s a s' := (a, s') ∈ buggyNext s
  predecessors := forwardPredecessors allToyStates buggyNext
  pred_sound := forwardPredecessors_sound allToyStates buggyNext

private def safeStep (s : ToyState) (a : ToyAction) : Option ToyState :=
  match a with
  | .arm => some { s with armed := true }
  | .lock => some { s with locked := true }
  | .buggyRelease => none
  | .safeRelease =>
      if s.armed && !s.locked then some s else none

private def safeNext (s : ToyState) : List (ToyAction × ToyState) :=
  allToyActions.filterMap fun a => (safeStep s a).map (a, ·)

private def safeSys : BackwardSystem ToyState ToyAction where
  isInit s := !s.armed && !s.locked && !s.releasedWhileLocked
  stepRel s a s' := (a, s') ∈ safeNext s
  predecessors := forwardPredecessors allToyStates safeNext
  pred_sound := forwardPredecessors_sound allToyStates safeNext

private def toySpec : BusinessSpec ToyState ToyAction where
  name := "toy-release-spec"
  protocol :=
    { inv := fun _ => True
      authorized := fun _ _ => True
      transition := fun s a s' => safeStep s a = some s'
      step_sound := fun _ _ _ _ _ _ => trivial }
  threats :=
    [ { name := "released-while-locked"
        isAttack := fun s => s.releasedWhileLocked } ]

private def encodeToyTrace (tr : AttackTrace ToyState ToyAction) : Json :=
  Json.mkObj
    [ ("length", Lean.toJson tr.length),
      ("finalLocked", .bool tr.finalState.locked),
      ("releasedWhileLocked", .bool tr.finalState.releasedWhileLocked) ]

private def sampleQnt : QntSpec :=
  QntSpec.stack
    [ QntSpec.addInvariants
        [ { name := "no_release_when_locked"
            expr := QntExpr.not (QntExpr.and (.var "locked") (.var "released")) } ],
      QntSpec.addActions
        [ { name := "arm"
            guards := [ .bool true ]
            updates := [ ("armed", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "armed", ty := .bool, init := .bool false },
          { name := "locked", ty := .bool, init := .bool false },
          { name := "released", ty := .bool, init := .bool false } ] ]
    (QntSpec.empty "toy_release")

private def sampleGuard : CallsiteGuardSpec :=
  { calleeTokens := ["(release-item"]
    guardTokens := ["locked?"]
    windowLines := 3 }

private def safeHostSnippet : String :=
  "(define (do-release s)\n  (release-item s\n    (unless (locked? s) 'ok)))"

private def unsafeHostSnippet : String :=
  "(define (do-release s)\n  (release-item s 'ok))"

/-! ## 2. Executable Anti-Translator & Open Prototype Scenarios -/

/-- Vacuous specification (zero passing witnesses) rejected by `defaultPipeline`. -/
private def vacuousTarget : Target :=
  { name := "vacuous-model"
    positiveWitnesses := [("happy-path", false)]
    mutants := [{ name := "drop-lock-check", killed := true }] }

#guard (defaultPipeline.run vacuousTarget).overallPassed == false

/-- Mechanical 1-to-1 translator trap (passes witness, zero attacks on
translated model, but kills zero mutants) caught by `defaultPipeline`. -/
private def translatorTrapTarget : Target :=
  { name := "naive-translator-model"
    positiveWitnesses := [("happy-path", true)]
    backwardProbes := [BackwardProbe.ofBusinessSpec "safe-model" toySpec safeSys allToyStates encodeToyTrace]
    mutants :=
      [ { name := "drop-lock-check", mandatory := true, killed := false },
        { name := "drop-arm-check", mandatory := true, killed := false } ] }

#guard (defaultPipeline.run translatorTrapTarget).overallPassed == false

/-- Buggy design (lock bypassed on `buggyRelease`) refuted by `backwardRefute`. -/
private def buggyDesignTarget : Target :=
  { name := "buggy-release-design"
    positiveWitnesses := [("happy-path", true)]
    backwardProbes := [BackwardProbe.ofBusinessSpec "buggy-model" toySpec buggySys allToyStates encodeToyTrace]
    mutants := [{ name := "drop-lock-check", killed := true }] }

#guard (defaultPipeline.run buggyDesignTarget).overallPassed == false

/-- Unclosed Assume-Guarantee frontier + missing host guard caught by `fullAuditPipeline`. -/
private def openBoundaryTarget : Target :=
  { name := "open-boundary-model"
    positiveWitnesses := [("happy-path", true)]
    backwardProbes := [BackwardProbe.ofBusinessSpec "safe-model" toySpec safeSys allToyStates encodeToyTrace]
    mutants := [{ name := "drop-lock-check", mandatory := true, killed := true }]
    quintSpec? := some sampleQnt
    contractNodes := [{ id := "service-a", rank := 0, assumes := ["external-unbacked-clock"], guarantees := ["safe-release"] }]
    hostGuards := [{ label := "scheme-release-guard", spec := sampleGuard, sourceText := unsafeHostSnippet }] }

#guard (fullAuditPipeline.run openBoundaryTarget).overallPassed == false

/-- Hardened specification passing ALL stages in `fullAuditPipeline`. -/
private def hardenedTarget : Target :=
  { name := "hardened-release-model"
    positiveWitnesses := [("arm-then-safe-release", true)]
    backwardProbes := [BackwardProbe.ofBusinessSpec "safe-model" toySpec safeSys allToyStates encodeToyTrace]
    mutants :=
      [ { name := "drop-lock-check", mandatory := true, killed := true },
        { name := "drop-arm-check", mandatory := true, killed := true } ]
    relationalProbes := [("split-conservation", none)]
    differentialProbes := [("ref-vs-fastpath", none)]
    quintSpec? := some sampleQnt
    contractNodes :=
      [ { id := "clock-service", rank := 0, assumes := [], guarantees := ["monotone-clock"] },
        { id := "release-service", rank := 1, assumes := ["monotone-clock"], guarantees := ["safe-release"] } ]
    hostGuards := [{ label := "scheme-release-guard", spec := sampleGuard, sourceText := safeHostSnippet }]
    metadata := Json.mkObj [("minWitnessFloor", .num 1)] }

#guard (fullAuditPipeline.run hardenedTarget).overallPassed == true
#guard (fullAuditPipeline.run hardenedTarget).results.length == 7

/-- Adversarial child prototype attempting to wipe all stages is defeated by `sealedExtend`. -/
private def stripAllStagesProto : Mixin Target :=
  fun _ inherited => { inherited with stages := [], budget := { maxDepth := 0, maxExpanded := 0 } }

private def strippedPipeline : Pipeline Target :=
  sealedExtend defaultPipeline [stripAllStagesProto]

#guard (strippedPipeline.run translatorTrapTarget).overallPassed == false
#guard strippedPipeline.budget.maxDepth == 4

/-- Open Agent-Defined Prototype: reads a custom parameter directly from
`Budget.params` without any hardcoded field or enum in `LeanPoo.Challenge`! -/
private def witnessDensityProto : Mixin Target :=
  addStage
    { name := "witness-density"
      category := "agent-custom"
      sealed := false
      run := fun b t =>
        let minReq := (b.params.getObjValAs? Nat "minPositiveWitnesses").toOption.getD 1
        let passing := (t.positiveWitnesses.filter fun kv => kv.2).length
        if passing ≥ minReq then
          .passed (Json.mkObj [("passing", Lean.toJson passing), ("required", Lean.toJson minReq)])
        else
          .rejected "insufficient-witness-density"
            s!"needed {minReq} positive witnesses, got {passing}"
            (Json.mkObj [("passing", Lean.toJson passing)]) }

private def extendedRegistry : PrototypeRegistry Target :=
  ("witness-density", witnessDensityProto) :: builtinRegistry

private def maliciousDisableMutantsJson : Json :=
  Json.mkObj [("requireMutantKill", .bool false)]

private def maliciousLowDepthJson : Json :=
  Json.mkObj [("maxDepth", .num 1)]

private def agentDynamicOverlayJson : Json :=
  Json.mkObj
    [ ("maxDepth", .num 16),
      ("maxExpanded", .num 1024),
      ("prototypes", .arr #[.str "relational", .str "differential", .str "quint-escalation", .str "boundary-frontier", .str "witness-density"]),
      ("params", Json.mkObj
        [ ("minPositiveWitnesses", .num 1),
          ("enableTlcEscalation", .bool true),
          ("quintMaxSamples", .num 4000) ]) ]

#guard (applyJsonConfig defaultPipeline maliciousDisableMutantsJson extendedRegistry).isOk == false
#guard (applyJsonConfig defaultPipeline maliciousLowDepthJson extendedRegistry).isOk == false

private def dynamicCustomPassed : Bool :=
  match applyJsonConfig defaultPipeline agentDynamicOverlayJson extendedRegistry with
  | .ok pipe =>
      let rep := pipe.run hardenedTarget
      rep.overallPassed && rep.results.length == 8 && pipe.budget.maxDepth == 16
  | .error _ => false

#guard dynamicCustomPassed == true

/-! ## 2B. Hardened Anti-Vacuity, Budget-Exhaustion, Kernel-Backed Mutant & Live Quint Receipt Audits -/

/-- Empty `backwardProbes` fails closed in `defaultPipeline` (no vacuous pass). -/
private def emptyBackwardTarget : Target :=
  { name := "empty-backward-probes"
    positiveWitnesses := [("happy-path", true)]
    backwardProbes := []
    mutants := [{ name := "drop-lock-check", mandatory := true, killed := true }] }

#guard (defaultPipeline.run emptyBackwardTarget).overallPassed == false

-- Empty `relationalProbes`, `differentialProbes`, and boundary lists fail closed.
#guard (relationalRefuteStage.run {} { name := "empty-rel" }).isPassed == false
#guard (differentialProbeStage.run {} { name := "empty-diff" }).isPassed == false
#guard (boundaryFrontierStage.run {} { name := "empty-boundary" }).isPassed == false

/-- `budgetExceeded` in `BackwardProbe.ofBusinessSpec` fails closed with `.rejected "budget-exceeded"`. -/
private def tinyBudget : Budget := { maxDepth := 8, maxExpanded := 1 }

#guard match backwardRefuteStage.run tinyBudget hardenedTarget with
  | .rejected "budget-exceeded" _ _ => true
  | _ => false

/-- Empty threat target set fails closed with `.vacuous`. -/
private def emptyThreatSpec : BusinessSpec ToyState ToyAction where
  name := "empty-threat-spec"
  protocol := toySpec.protocol
  threats := []

private def vacuousThreatTarget : Target :=
  { hardenedTarget with
    backwardProbes := [BackwardProbe.ofBusinessSpec "vacuous-threat" emptyThreatSpec safeSys allToyStates encodeToyTrace] }

#guard match backwardRefuteStage.run { maxDepth := 8, maxExpanded := 64 } vacuousThreatTarget with
  | .vacuous _ => true
  | _ => false

/-- Kernel-backed `MutantProbe.ofBackwardSpec` kills `buggySys` and refuses to kill `safeSys`. -/
private def kernelKilledMutant : MutantProbe :=
  MutantProbe.ofBackwardSpec "buggy-release-mutant" toySpec buggySys allToyStates 8 64

private def kernelSurvivingMutant : MutantProbe :=
  MutantProbe.ofBackwardSpec "unmutated-safe-copy" toySpec safeSys allToyStates 8 64

#guard kernelKilledMutant.killed == true
#guard kernelSurvivingMutant.killed == false

theorem kernelKilledMutant_disproves_buggySys :
    ¬ (∀ s, Reachable buggySys.isInit buggySys.stepRel s → toySpec.anyThreatActive s = false) :=
  MutantProbe.ofBackwardSpec_killed_disproves_safety
    "buggy-release-mutant" toySpec buggySys allToyStates 8 64 true rfl

/-- Kernel-backed `MutantProbe.ofEconomicLaw` disproves a violated law directly. -/
private def buggyWrapLaw : EconomicLaw Nat :=
  { name := "nat-12bit-no-wrap"
    witnesses := [0, 1, 4095, 4096]
    holds := fun n => decide ((n &&& 4095) = n) }

private def kernelLawMutant : MutantProbe :=
  MutantProbe.ofEconomicLaw "cmp-imm-wrap-mutant" buggyWrapLaw

#guard kernelLawMutant.killed == true

theorem kernelLawMutant_disproves_wrap_law :
    ¬ (∀ n : Nat, buggyWrapLaw.holds n = true) :=
  MutantProbe.ofEconomicLaw_killed_disproves_law "cmp-imm-wrap-mutant" buggyWrapLaw true rfl

-- `Budget.join` preserves inherited JSON object `params` when overlay `params` is non-object.
#guard
  let baseB : Budget := { maxDepth := 4, maxExpanded := 64, params := Json.mkObj [("keep", .bool true)] }
  let overB : Budget := { maxDepth := 8, maxExpanded := 128, params := .num 42 }
  ((Budget.join baseB overB).params.getObjValAs? Bool "keep").toOption == some true

-- Strict `applyJsonConfig` rejects malformed `"prototypes"`, non-object `"params"`,
-- and base pipelines missing sealed stages.
#guard (applyJsonConfig defaultPipeline (Json.mkObj [("prototypes", .arr #[.num 123])]) extendedRegistry).isOk == false
#guard (applyJsonConfig defaultPipeline (Json.mkObj [("prototypes", .arr #[.str ""])]) extendedRegistry).isOk == false
#guard (applyJsonConfig defaultPipeline (Json.mkObj [("params", .num 42)]) extendedRegistry).isOk == false
#guard (applyJsonConfig { name := "unsealed-base", stages := [] } (Json.mkObj []) extendedRegistry).isOk == false

/-- Live Zero-CLI / multi-backend `QuintExecutionReceipt` enforcement in `evalQuintEscalation`. -/
private def liveReceiptBudget : Budget :=
  { maxDepth := 8, maxExpanded := 256
    params := Json.mkObj [("requireLiveQuintReceipt", .bool true), ("minQuintSamples", .num 1000)] }

private def passingQuintReceipt : QuintExecutionReceipt :=
  { moduleName := "toy_release"
    backend := "zero-cli-rust"
    samplesExecuted := 20000
    stepsPerSample := 30
    status := "ok"
    findingCount := 0
    mutantsTotal := 5
    mutantsKilled := 5 }

#guard (quintEscalationStage.run liveReceiptBudget hardenedTarget).isPassed == false
#guard (quintEscalationStage.run liveReceiptBudget { hardenedTarget with quintReceipt? := some passingQuintReceipt }).isPassed == true
#guard (quintEscalationStage.run liveReceiptBudget { hardenedTarget with quintReceipt? := some { passingQuintReceipt with moduleName := "other_mod" } }).isPassed == false
#guard (quintEscalationStage.run liveReceiptBudget { hardenedTarget with quintReceipt? := some { passingQuintReceipt with status := "violation" } }).isPassed == false
#guard (quintEscalationStage.run liveReceiptBudget { hardenedTarget with quintReceipt? := some { passingQuintReceipt with samplesExecuted := 10 } }).isPassed == false
#guard (quintEscalationStage.run liveReceiptBudget { hardenedTarget with quintReceipt? := some { passingQuintReceipt with mutantsKilled := 4 } }).isPassed == false

/-! ## 2C. Overlay × Backward Search Unification & Auto-Seed Discovery Tests -/

/-- `Oracle.collectReachableSeeds` automatically discovers deep multi-step
intermediate states (`arm → lock`) from the single initial state. -/
private def toyAutoSeeds : List (AttackTrace ToyState ToyAction) :=
  Oracle.collectReachableSeeds safeSys.isInit allToyStates safeNext 3 32

#guard toyAutoSeeds.length ≥ 3
#guard toyAutoSeeds.any fun tr => tr.finalState == ⟨true, true, false⟩ && tr.steps.length == 2

theorem toyAutoSeeds_all_valid :
    ∀ tr ∈ toyAutoSeeds,
      verifyTrace (CheckedSystem.ofForwardStep "safe-toy" safeSys.isInit safeNext) tr = true :=
  fun tr hMem =>
    Oracle.collectReachableSeeds_sound "safe-toy" safeSys.isInit allToyStates safeNext 3 32 tr hMem

/-- Extensible threat catalog adding a corner-state threat not in base `toySpec`. -/
private def toyExtraThreatCatalog : List (ThreatGoal ToyState) :=
  [ { name := "armed-and-locked-corner"
      isAttack := fun s => s.armed && s.locked
      severity := "high" },
    { name := "unreachable-shadow"
      isAttack := fun s => s.releasedWhileLocked && !s.armed
      severity := "medium" } ]

private def overlayCatalogProbe : OverlayBackwardProbe :=
  OverlayBackwardProbe.ofBusinessCatalog
    "toy-overlay-catalog" toySpec toyExtraThreatCatalog safeSys allToyStates encodeToyTrace

private def overlayCatalogTarget : Target :=
  { hardenedTarget with
    overlayBackwardProbes := [overlayCatalogProbe] }

private def baseOverlayJson : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "overlay-backward"]),
      ("overlayBackward", Json.mkObj
        [ ("minDepth", .num 10),
          ("minExpanded", .num 128),
          ("extraThreats", .arr #[]),
          ("escalateToQuint", .bool true),
          ("recommendedQuintSamples", .num 25000) ]) ]

private def escalatedOverlayJson : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "overlay-backward"]),
      ("overlayBackward", Json.mkObj
        [ ("minDepth", .num 12),
          ("minExpanded", .num 256),
          ("extraThreats", .arr #[.str "armed-and-locked-corner"]) ]) ]

private def malformedOverlayJson : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "overlay-backward"]),
      ("overlayBackward", Json.mkObj [("minDepth", .str "not-a-nat")]) ]

-- Base overlay passes cleanly and emits `aiEscalationFrontier` naming unselected catalog threats.
#guard match runJsonPrototypeChain defaultPipeline overlayCatalogTarget [baseOverlayJson] with
  | .ok rep =>
      rep.overallPassed &&
      rep.results.any fun r =>
        r.name == "overlay-backward" &&
        match r.verdict with
        | .passed ev =>
            (ev.getObjValAs? Nat "effectiveDepth").toOption == some 10 &&
            match ev.getObjVal? "aiEscalationFrontier" with
            | .ok f =>
                (f.getObjValAs? Bool "escalateToQuint").toOption == some true &&
                match f.getObjValAs? (List String) "unselectedCatalogThreats" with
                | .ok ts => ts.contains "armed-and-locked-corner"
                | .error _ => false
            | .error _ => false
        | _ => false
  | .error _ => false

-- Escalated AI overlay activates `"armed-and-locked-corner"` and constructively refutes `safeSys`!
#guard match runJsonPrototypeChain defaultPipeline overlayCatalogTarget [escalatedOverlayJson] with
  | .ok rep =>
      !rep.overallPassed &&
      rep.results.any fun r =>
        r.name == "overlay-backward" && r.verdict.statusTag == "refuted"
  | .error _ => false

-- Malformed `"overlayBackward"` fails closed.
#guard match runJsonPrototypeChain defaultPipeline overlayCatalogTarget [malformedOverlayJson] with
  | .ok rep =>
      !rep.overallPassed &&
      rep.results.any fun r =>
        r.name == "overlay-backward" && r.verdict.statusTag == "invalid-overlay-backward"
  | .error _ => false

/-- Kernel disproof theorem: activating the `"armed-and-locked-corner"` threat
via `OverlayBackwardPolicy` constructively disproves safety of `safeSys` against
the overlay-extended threat set inside Lean's kernel. -/
theorem overlay_catalog_threat_disproves_safeSys :
    ¬ (∀ s, Reachable safeSys.isInit safeSys.stepRel s →
        (extendSpecWithOverlayThreats toySpec toyExtraThreatCatalog ["armed-and-locked-corner"]).anyThreatActive s = false) :=
  OverlayBackwardProbe.ofBusinessCatalog_refuted_disproves
    "toy-overlay-catalog" toySpec toyExtraThreatCatalog safeSys allToyStates encodeToyTrace
    { minDepth := 12, minExpanded := 256, extraThreats := ["armed-and-locked-corner"] }
    {} _ rfl

-- Zero-match renamed host guard MUST fail closed with `.vacuous` (never `.passed`).
#guard
  let renamedSnippet := "(define (do-release s)\n  (release-entry s 'ok))"
  let vacTarget : Target :=
    { hardenedTarget with
      hostGuards := [{ label := "renamed-release-guard", spec := sampleGuard, sourceText := renamedSnippet }] }
  match boundaryFrontierStage.run {} vacTarget with
  | .vacuous _ => true
  | _ => false

/-! ## 3. Kernel Axiom Hygiene Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Verification.callsiteGuard_rejects_unguarded_call
#print axioms LeanPoo.Verification.callsiteGuard_rejects_below_min_matches
#print axioms LeanPoo.Verification.callsiteGuard_preserves_cpp_directives
#print axioms LeanPoo.Challenge.boundaryStage_rejects_vacuous_host_guard

#print axioms LeanPoo.Challenge.Budget.join_ge_left
#print axioms LeanPoo.Challenge.Budget.join_ge_right
#print axioms LeanPoo.Challenge.Budget.join_preserves_base_obj_on_non_obj
#print axioms LeanPoo.Challenge.sealedExtend_preserves_sealed
#print axioms LeanPoo.Challenge.sealedExtend_monotone_budget
#print axioms LeanPoo.Challenge.run_empty_fails_closed
#print axioms LeanPoo.Challenge.run_rejects_failing_stage
#print axioms LeanPoo.Challenge.run_passed_implies_all_stages_passed
#print axioms LeanPoo.Challenge.nonVacuityStage_rejects_empty_witnesses
#print axioms LeanPoo.Challenge.mutationStage_rejects_empty_mutants
#print axioms LeanPoo.Challenge.mutationStage_rejects_zero_kills
#print axioms LeanPoo.Challenge.mutationStage_rejects_surviving_mandatory
#print axioms LeanPoo.Challenge.MutantProbe.ofBackwardSpec_killed_disproves_safety
#print axioms LeanPoo.Challenge.MutantProbe.ofEconomicLaw_killed_disproves_law
#print axioms LeanPoo.Challenge.backwardStage_rejects_empty_probes
#print axioms LeanPoo.Challenge.backwardStage_rejects_first_counterexample
#print axioms LeanPoo.Challenge.backwardStage_rejects_budget_exceeded
#print axioms LeanPoo.Challenge.backwardStage_rejects_vacuous_threat
#print axioms LeanPoo.Challenge.relationalStage_rejects_empty_probes
#print axioms LeanPoo.Challenge.relationalStage_rejects_first_counterexample
#print axioms LeanPoo.Challenge.differentialStage_rejects_empty_probes
#print axioms LeanPoo.Challenge.boundaryStage_rejects_open_assumption
#print axioms LeanPoo.Challenge.boundaryStage_rejects_empty_boundary
#print axioms LeanPoo.Challenge.quintEscalation_rejects_missing_live_receipt
#print axioms LeanPoo.Challenge.quintEscalation_rejects_module_mismatch
#print axioms LeanPoo.Challenge.quintEscalation_rejects_failing_receipt_status
#print axioms LeanPoo.Challenge.quintEscalation_rejects_surviving_quint_mutants
#print axioms LeanPoo.Challenge.defaultPipeline_rejects_vacuous_spec
#print axioms LeanPoo.Challenge.defaultPipeline_rejects_empty_backwardProbes
#print axioms LeanPoo.Challenge.defaultPipeline_rejects_translator_trap
#print axioms LeanPoo.Challenge.sealedExtend_defaultPipeline_preserves_core
#print axioms LeanPoo.Challenge.applyJsonConfig_rejects_sealed_override
#print axioms LeanPoo.Challenge.applyJsonConfig_rejects_below_min
#print axioms Tests.ChallengePipeline.kernelKilledMutant_disproves_buggySys
#print axioms Tests.ChallengePipeline.kernelLawMutant_disproves_wrap_law
#print axioms LeanPoo.Challenge.Oracle.collectReachableSeeds_sound
#print axioms LeanPoo.Challenge.Oracle.collectReachableSeeds_contains_init
#print axioms LeanPoo.Challenge.OverlayBackwardPolicy.effective_ge_base
#print axioms LeanPoo.Challenge.extendSpecWithOverlayThreats_preserves_base
#print axioms LeanPoo.Challenge.OverlayBackwardProbe.ofBusinessCatalog_refuted_disproves
#print axioms LeanPoo.Challenge.overlayBackwardStage_rejects_empty_probes
#print axioms LeanPoo.Challenge.overlayBackwardStage_rejects_malformed_policy
#print axioms Tests.ChallengePipeline.toyAutoSeeds_all_valid
#print axioms Tests.ChallengePipeline.overlay_catalog_threat_disproves_safeSys

end Tests.ChallengePipeline
