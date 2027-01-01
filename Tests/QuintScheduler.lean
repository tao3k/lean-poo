/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verification & Metatheory Audit Suite for Monad-Transformer Quint/TLC
  Process Scheduling (`Tests/QuintScheduler.lean`).

  Verifies:
  1. Stack-order semantics: `DispatchM` (`ExceptT` over `StateT`) preserves
     prior Zero-CLI `StageOutcome` telemetry when TLC throws a fatal error,
     whereas `TransactionalM` (`StateT` over `ExceptT`) rolls back state.
  2. Fail-fast counterexample short-circuiting: when Stage 1 (Zero-CLI) finds a
     `"violation"`, TLC and Apalache are skipped without being invoked.
  3. Full `#print axioms` audit (`0 sorryAx`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Quint.Scheduler

namespace Tests.QuintScheduler

open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Orchestrator
open LeanPoo.Quint.Scheduler

private def sampleLinearFeat : QntIrFeatures :=
  { moduleName := "clearing_handover"
    varCount := 4
    actionCount := 3
    invariantCount := 2
    hasNonlinearArith := false
    hasNondet := true
    hasQuantifiers := true
    hasMapOrSetVars := true
    maxActionMutations := 2 }

private def fullEscalationCfg : OrchestratorConfig :=
  { enableZeroCli := true
    preferRustFuzz := false
    enableTlcEscalation := true
    enableApalacheEscalation := true
    stopOnFirstViolation := true
    maxSamples := 500
    maxSteps := 14 }

private def samplePlan : OrchestrationPlan :=
  planOrchestration fullEscalationCfg sampleLinearFeat

#guard samplePlan.stages.map BackendStage.backend == [.zeroCliTs, .tlc, .apalache]

private def mockViolationAtZeroCli (_cfg : OrchestratorConfig) (stage : BackendStage) :
    Id (Except DispatchError StageOutcome) :=
  match stage.backend with
  | .zeroCliTs =>
      .ok { backend := .zeroCliTs, status := "violation", samples := 17, hasWitness := true }
  | other =>
      .error (.backendFatal other "must never be invoked after Zero-CLI violation")

private def mockFatalAtTlc (_cfg : OrchestratorConfig) (stage : BackendStage) :
    Id (Except DispatchError StageOutcome) :=
  match stage.backend with
  | .zeroCliTs =>
      .ok { backend := .zeroCliTs, status := "ok", samples := 500 }
  | .tlc =>
      .error (.backendFatal .tlc "TLC process timed out")
  | other =>
      .ok { backend := other, status := "ok" }

-- 1. Zero-CLI violation skips TLC and Apalache without calling mockViolationAtZeroCli on them
private def violationRun :=
  DispatchM.runWith (runStagesM (m := Id) mockViolationAtZeroCli samplePlan.stages) fullEscalationCfg

#guard match violationRun with
  | (.ok (), st) =>
      st.earlyExited &&
      st.finalStatus == "violation" &&
      st.outcomes.length == 3 &&
      st.outcomes.map StageOutcome.skipped == [false, true, true]
  | _ => false

-- 2. TLC fatal error preserves Zero-CLI telemetry under DispatchM (`ExceptT` over `StateT`)
private def fatalDispatchRun :=
  DispatchM.runWith (runStagesM (m := Id) mockFatalAtTlc samplePlan.stages) fullEscalationCfg

#guard match fatalDispatchRun with
  | (.error (.backendFatal .tlc _), st) =>
      st.outcomes.length == 1 &&
      st.outcomes.map StageOutcome.backend == [.zeroCliTs] &&
      st.finalStatus == "ok"
  | _ => false

-- 3. Same fatal error rolls back Zero-CLI telemetry under TransactionalM (`StateT` over `ExceptT`)
private def fatalTransactionalRun :=
  TransactionalM.runWith (runStagesTransactionalM (m := Id) mockFatalAtTlc samplePlan.stages) fullEscalationCfg

#guard match fatalTransactionalRun with
  | .error (.backendFatal .tlc _) => true
  | _ => false

/-! ## Kernel Axiom Hygiene Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Quint.Scheduler.runStagesM_nil_id
#print axioms LeanPoo.Quint.Scheduler.runStagesM_earlyExited_skips_all_id
#print axioms LeanPoo.Quint.Scheduler.dispatchM_preserves_log_on_fatal_error
#print axioms LeanPoo.Quint.Scheduler.transactionalM_discards_log_on_fatal_error
#print axioms LeanPoo.Quint.Scheduler.runStagesM_violation_skips_tail_id

end Tests.QuintScheduler
