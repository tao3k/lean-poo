/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Monad-Transformer Process & Multi-Backend Quint/TLC Scheduler
  (`LeanPoo.Quint.Scheduler`).

  Demonstrates LeanPoo's strict architectural separation between pure domain
  dispatch (`LeanPoo.Object.MOP`, monad-free) and genuine multi-effect process
  scheduling (`LeanPoo.Quint.Scheduler`, monad-transformer driven):

  - **`DispatchM m := ReaderT OrchestratorConfig (ExceptT DispatchError (StateT DispatchState m))`**:
    1. `ReaderT OrchestratorConfig`: immutable scheduling policy without manual
       argument threading.
    2. `ExceptT DispatchError`: structured fail-closed short-circuiting on fatal
       typecheck/module/backend failures.
    3. `StateT DispatchState` placed **below** `ExceptT`: guarantees that when a
       later stage (e.g. TLC or Apalache) throws a fatal `DispatchError`, all
       previously recorded `StageOutcome` telemetry (e.g. Zero-CLI `sim` results)
       is **preserved**, not rolled back.
  - **`TransactionalM m := ReaderT OrchestratorConfig (StateT DispatchState (ExceptT DispatchError m))`**:
    The dual transformer stack order (`StateT` above `ExceptT`), included for
    explicit kernel-proved comparison showing atomic state rollback on `throw`.
  - **Polymorphic over `[Monad m]`**:
    - At `m := Id`, Lean's kernel proves exact scheduling laws (`0 sorryAx`,
      `0 native_decide`): log preservation on fatal error, early-exit skipping of
      tail backends (TLC/Apalache) after a Zero-CLI counterexample, and nonlinear
      no-SMT dispatch discipline.
    - At `m := IO`, `runFileM` drives live Zero-CLI / TLC / Apalache processes
      with the exact same scheduler logic.
-/

import LeanPoo.Quint.Orchestrator

namespace LeanPoo.Quint.Scheduler

open Lean (Json)
open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Bridge
open LeanPoo.Quint.Orchestrator

/-! ## 1. Scheduler State, Errors & Monad Transformer Stacks -/

/-- Accumulated process-scheduling telemetry across Zero-CLI / TLC / Apalache stages. -/
structure DispatchState where
  outcomes : List StageOutcome := []
  finalStatus : String := "ok"
  earlyExited : Bool := false
  deriving Repr

/-- Structured fatal error raised inside the monadic scheduler. -/
inductive DispatchError where
  | typecheckFailed (detail : String)
  | missingModule (moduleName : String)
  | backendFatal (backend : VerificationBackend) (detail : String)
  deriving DecidableEq, Repr

instance : Lean.ToJson DispatchError where
  toJson
    | .typecheckFailed d =>
        Json.mkObj [("kind", .str "typecheck-failed"), ("detail", .str d)]
    | .missingModule m =>
        Json.mkObj [("kind", .str "missing-module"), ("module", .str m)]
    | .backendFatal b d =>
        Json.mkObj [("kind", .str "backend-fatal"), ("backend", Lean.toJson b), ("detail", .str d)]

/-- **Log-Preserving Process-Scheduling Monad Transformer Stack**:
`ReaderT OrchestratorConfig (ExceptT DispatchError (StateT DispatchState m))`.
Unwraps to `OrchestratorConfig → DispatchState → m (Except DispatchError α × DispatchState)`:
even when a stage throws a `DispatchError`, every earlier recorded `StageOutcome`
in `DispatchState` survives intact for post-mortem auditing. -/
abbrev DispatchM (m : Type → Type) :=
  ReaderT OrchestratorConfig (ExceptT DispatchError (StateT DispatchState m))

/-- Run a `DispatchM m` computation with explicit `OrchestratorConfig` and initial
`DispatchState`. -/
def DispatchM.runWith {m : Type → Type} {α : Type}
    (act : DispatchM m α) (cfg : OrchestratorConfig)
    (init : DispatchState := {}) : m (Except DispatchError α × DispatchState) :=
  ((act.run cfg).run).run init

/-- **Transactional Rollback Monad Transformer Stack (Dual Stack Order)**:
`ReaderT OrchestratorConfig (StateT DispatchState (ExceptT DispatchError m))`.
Unwraps to `OrchestratorConfig → DispatchState → m (Except DispatchError (α × DispatchState))`:
any `throw` atomically discards tentative `DispatchState` updates. -/
abbrev TransactionalM (m : Type → Type) :=
  ReaderT OrchestratorConfig (StateT DispatchState (ExceptT DispatchError m))

def TransactionalM.runWith {m : Type → Type} {α : Type}
    (act : TransactionalM m α) (cfg : OrchestratorConfig)
    (init : DispatchState := {}) : m (Except DispatchError (α × DispatchState)) :=
  ((act.run cfg).run init).run

/-! ## 2. Polymorphic Stage Executor (`[Monad m]`) -/

/-- Record a skipped stage when an earlier backend already discovered a counterexample. -/
def mkSkippedOutcome (stage : BackendStage) : StageOutcome :=
  { backend := stage.backend
    status := "skipped"
    skipped := true
    detail := "early-exit after prior counterexample witness" }

/-- Record a single `StageOutcome` into `DispatchState`, updating `finalStatus`
and `earlyExited` according to `OrchestratorConfig.stopOnFirstViolation`. -/
def recordOutcomeM {m : Type → Type} [Monad m] (outcome : StageOutcome) :
    DispatchM m Unit := do
  let cfg ← read
  modify fun st =>
    { st with
      outcomes := st.outcomes ++ [outcome]
      finalStatus := outcome.status
      earlyExited := st.earlyExited || !shouldContinueAfterStatus cfg.stopOnFirstViolation outcome.status }

/-- Execute one `BackendStage` inside `DispatchM m`.
- If `st.earlyExited = true`, records a `skipped` outcome WITHOUT invoking `exec`.
- Otherwise lifts `exec cfg stage`:
  - `.ok outcome` records `outcome` and updates `earlyExited`.
  - `.error err` throws `err` while preserving all previously recorded outcomes in `DispatchState`. -/
def runStageM {m : Type → Type} [Monad m]
    (exec : OrchestratorConfig → BackendStage → m (Except DispatchError StageOutcome))
    (stage : BackendStage) : DispatchM m Unit := do
  let st ← get
  if st.earlyExited then
    modify fun s => { s with outcomes := s.outcomes ++ [mkSkippedOutcome stage] }
  else
    let cfg ← read
    let res ← liftM (m := m) (exec cfg stage)
    match res with
    | .ok outcome => recordOutcomeM outcome
    | .error err => throw err

/-- Execute a sequence of planned `BackendStage`s inside `DispatchM m`. -/
def runStagesM {m : Type → Type} [Monad m]
    (exec : OrchestratorConfig → BackendStage → m (Except DispatchError StageOutcome)) :
    List BackendStage → DispatchM m Unit
  | [] => pure ()
  | stage :: rest => do
      runStageM exec stage
      runStagesM exec rest

/-- Dual transactional single-stage runner under `TransactionalM m` for formal
comparison of transformer stack ordering (`StateT` over `ExceptT`). -/
def runStageTransactionalM {m : Type → Type} [Monad m]
    (exec : OrchestratorConfig → BackendStage → m (Except DispatchError StageOutcome))
    (stage : BackendStage) : TransactionalM m Unit := do
  let cfg ← read
  let res ← liftM (m := m) (exec cfg stage)
  match res with
  | .ok outcome =>
      modify fun st =>
        { st with
          outcomes := st.outcomes ++ [outcome]
          finalStatus := outcome.status
          earlyExited := st.earlyExited || !shouldContinueAfterStatus cfg.stopOnFirstViolation outcome.status }
  | .error err => throw err

def runStagesTransactionalM {m : Type → Type} [Monad m]
    (exec : OrchestratorConfig → BackendStage → m (Except DispatchError StageOutcome)) :
    List BackendStage → TransactionalM m Unit
  | [] => pure ()
  | stage :: rest => do
      runStageTransactionalM exec stage
      runStagesTransactionalM exec rest

/-! ## 3. Live `IO` Orchestration Driven by `DispatchM IO` -/

/-- Execute one live Zero-CLI / TLC / Apalache stage in `IO` for `runStagesM`. -/
def execLiveStageIO (sess : QuintBridgeSession) (policy : IrAuditPolicy)
    (qntPath : System.FilePath) (src name baseDir mainName init step invariant : String)
    (rustAvailable : Bool)
    (cfg : OrchestratorConfig) (stage : BackendStage) :
    IO (Except DispatchError StageOutcome) := do
  let outcome ←
    match stage.backend with
    | .zeroCliTs | .zeroCliRust =>
        runZeroCliStage sess policy src name baseDir mainName init step invariant cfg stage rustAvailable
    | .tlc =>
        runQuintCliBackend .tlc qntPath mainName init step invariant cfg
    | .apalache =>
        if cfg.apalacheServerEndpoint.isSome || !cfg.useApalacheServerPool then
          runQuintCliBackend .apalache qntPath mainName init step invariant cfg
        else
          LeanPoo.Quint.withApalacheEndpoint {} fun ep? =>
            runQuintCliBackend .apalache qntPath mainName init step invariant
              { cfg with apalacheServerEndpoint := ep? }
  pure (.ok outcome)

/-- Full live multi-backend orchestration inside `DispatchM IO`:
reads `OrchestratorConfig` from `ReaderT`, short-circuits typecheck/module
failures via `ExceptT`, and records all stage telemetry in `StateT`. -/
def runFileM (sess : QuintBridgeSession) (policy : IrAuditPolicy)
    (qntPath : System.FilePath) (main : String)
    (init : String := "init") (step : String := "step")
    (invariant : String := "true") : DispatchM IO OrchestrationReport := do
  let cfg ← read
  let rustAvailable ← liftM (m := IO) do
    match ← sess.probeCapabilities with
    | .ok cap => pure cap.rustEvaluatorAvailable
    | .error _ => pure false
  let src ← liftM (m := IO) (IO.FS.readFile qntPath)
  let baseDir := (qntPath.parent.map System.FilePath.toString).getD "."
  let name := qntPath.fileName.getD qntPath.toString
  let tc ←
    match ← liftM (m := IO) (sess.typecheckSource src name baseDir) with
    | .ok tc => pure tc
    | .error e => throw (.typecheckFailed e)
  let modOpt :=
    if main.isEmpty then tc.doc.modules.head?
    else tc.doc.modules.find? fun m => m.name == main
  let m ←
    match modOpt with
    | some m => pure m
    | none => throw (.missingModule main)
  let feat := extractIrFeatures m
  let findings := auditIrModule policy m
  let plan := planOrchestration cfg feat
  runStagesM (execLiveStageIO sess policy qntPath src name baseDir m.name init step invariant rustAvailable)
    plan.stages
  let st ← get
  pure
    { moduleName := m.name
      invariant := invariant
      finalStatus := st.finalStatus
      features := feat
      findings := findings
      plan := plan
      outcomes := st.outcomes
      earlyExited := st.earlyExited }

/-! ## 4. Kernel-Proved Monad Transformer Scheduling Theorems (`m := Id`) -/

private theorem dispatchM_bind_id {α β : Type}
    (a : DispatchM Id α) (b : α → DispatchM Id β)
    (cfg : OrchestratorConfig) (st : DispatchState) :
    DispatchM.runWith (a >>= b) cfg st =
      match DispatchM.runWith a cfg st with
      | (.ok x, st') => DispatchM.runWith (b x) cfg st'
      | (.error err, st') => (.error err, st') := by
  unfold DispatchM.runWith
  simp only [bind, ReaderT.run, ReaderT.bind, ExceptT.run, ExceptT.bind, ExceptT.bindCont,
    ExceptT.mk, StateT.run, StateT.bind, pure]
  cases a cfg st with
  | mk r st' => cases r <;> rfl

private theorem transactionalM_bind_id {α β : Type}
    (a : TransactionalM Id α) (b : α → TransactionalM Id β)
    (cfg : OrchestratorConfig) (st : DispatchState) :
    TransactionalM.runWith (a >>= b) cfg st =
      match TransactionalM.runWith a cfg st with
      | .ok (x, st') => TransactionalM.runWith (b x) cfg st'
      | .error err => .error err := by
  unfold TransactionalM.runWith
  simp only [bind, ReaderT.run, ReaderT.bind, StateT.run, StateT.bind, ExceptT.run,
    ExceptT.bind, ExceptT.bindCont, ExceptT.mk]
  cases a cfg st with
  | error _ => rfl
  | ok p => cases p; rfl

private theorem runStageM_earlyExited_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s : BackendStage) (st : DispatchState)
    (hExit : st.earlyExited = true) :
    DispatchM.runWith (runStageM (m := Id) exec s) cfg st =
      (.ok (), { st with outcomes := st.outcomes ++ [mkSkippedOutcome s] }) := by
  cases st with
  | mk outcomes finalStatus earlyExited =>
      cases hExit
      rfl

private theorem runStagesM_cons_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s : BackendStage) (rest : List BackendStage)
    (st : DispatchState) :
    DispatchM.runWith (runStagesM (m := Id) exec (s :: rest)) cfg st =
      match DispatchM.runWith (runStageM (m := Id) exec s) cfg st with
      | (.ok (), st') => DispatchM.runWith (runStagesM (m := Id) exec rest) cfg st'
      | (.error err, st') => (.error err, st') := by
  rw [runStagesM]
  have h := dispatchM_bind_id (runStageM (m := Id) exec s)
    (fun _ => runStagesM (m := Id) exec rest) cfg st
  cases hRes : DispatchM.runWith (runStageM (m := Id) exec s) cfg st with
  | mk r st' =>
      cases r with
      | error err => rw [hRes] at h; exact h
      | ok u => cases u; rw [hRes] at h; exact h

private theorem runStageM_active_ok_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s : BackendStage) (st : DispatchState) (o : StageOutcome)
    (hNotExit : st.earlyExited = false)
    (hExec : exec cfg s = .ok o) :
    DispatchM.runWith (runStageM (m := Id) exec s) cfg st =
      (.ok (),
        { st with
          outcomes := st.outcomes ++ [o]
          finalStatus := o.status
          earlyExited := !shouldContinueAfterStatus cfg.stopOnFirstViolation o.status }) := by
  cases st with
  | mk outcomes finalStatus earlyExited =>
      cases hNotExit
      unfold DispatchM.runWith runStageM recordOutcomeM
      simp only [Bool.false_eq_true, ↓reduceIte, ReaderT.run, ReaderT.read, ReaderT.bind,
        ExceptT.run, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, ExceptT.mk,
        StateT.run, StateT.bind, StateT.get, StateT.map, StateT.pure, StateT.lift,
        bind, pure, Functor.map, get, MonadState.get, getThe,
        MonadStateOf.get, read, MonadReader.read, readThe, MonadReaderOf.read,
        liftM, MonadLiftT.monadLift, MonadLift.monadLift, modify, modifyGet,
        MonadStateOf.modifyGet]
      rw [hExec]
      rfl

private theorem runStageM_active_error_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s : BackendStage) (st : DispatchState) (err : DispatchError)
    (hNotExit : st.earlyExited = false)
    (hExec : exec cfg s = .error err) :
    DispatchM.runWith (runStageM (m := Id) exec s) cfg st = (.error err, st) := by
  cases st with
  | mk outcomes finalStatus earlyExited =>
      cases hNotExit
      unfold DispatchM.runWith runStageM
      simp only [Bool.false_eq_true, ↓reduceIte, ReaderT.run, ReaderT.read, ReaderT.bind,
        ExceptT.run, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, ExceptT.mk,
        StateT.run, StateT.bind, StateT.get, StateT.map, StateT.pure, StateT.lift,
        bind, pure, Functor.map, get, MonadState.get, getThe, MonadStateOf.get,
        read, MonadReader.read, readThe, MonadReaderOf.read, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw]
      rw [hExec]
      rfl

private theorem runStagesTransactionalM_cons_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s : BackendStage) (rest : List BackendStage)
    (st : DispatchState) :
    TransactionalM.runWith (runStagesTransactionalM (m := Id) exec (s :: rest)) cfg st =
      match TransactionalM.runWith (runStageTransactionalM (m := Id) exec s) cfg st with
      | .ok (_, st') => TransactionalM.runWith (runStagesTransactionalM (m := Id) exec rest) cfg st'
      | .error err => .error err := by
  rw [runStagesTransactionalM]
  have h := transactionalM_bind_id (runStageTransactionalM (m := Id) exec s)
    (fun _ => runStagesTransactionalM (m := Id) exec rest) cfg st
  cases hRes : TransactionalM.runWith (runStageTransactionalM (m := Id) exec s) cfg st with
  | error err =>
      rw [hRes] at h
      exact h
  | ok p =>
      cases p with
      | mk u st' =>
          rw [hRes] at h
          exact h

private theorem runStageTransactionalM_ok_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s : BackendStage) (st : DispatchState) (o : StageOutcome)
    (hExec : exec cfg s = .ok o) :
    TransactionalM.runWith (runStageTransactionalM (m := Id) exec s) cfg st =
      .ok ((),
        { st with
          outcomes := st.outcomes ++ [o]
          finalStatus := o.status
          earlyExited := st.earlyExited || !shouldContinueAfterStatus cfg.stopOnFirstViolation o.status }) := by
  unfold TransactionalM.runWith runStageTransactionalM
  simp only [ReaderT.run, ReaderT.read, ReaderT.bind, StateT.run, StateT.bind, StateT.lift,
    StateT.pure, ExceptT.run, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
    ExceptT.mk, bind, pure, Functor.map, read, MonadReader.read, readThe, MonadReaderOf.read,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, modify, modifyGet, MonadStateOf.modifyGet]
  rw [hExec]
  rfl

private theorem runStageTransactionalM_error_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s : BackendStage) (st : DispatchState) (err : DispatchError)
    (hExec : exec cfg s = .error err) :
    TransactionalM.runWith (runStageTransactionalM (m := Id) exec s) cfg st = .error err := by
  unfold TransactionalM.runWith runStageTransactionalM
  simp only [ReaderT.run, ReaderT.read, ReaderT.bind, StateT.run, StateT.bind, StateT.lift,
    StateT.pure, ExceptT.run, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
    ExceptT.mk, bind, pure, Functor.map, read, MonadReader.read, readThe, MonadReaderOf.read,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, throw, MonadExcept.throw, throwThe,
    MonadExceptOf.throw]
  rw [hExec]
  rfl

/-- Empty stage list succeeds with unchanged `DispatchState`. -/
theorem runStagesM_nil_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (st : DispatchState) :
    DispatchM.runWith (runStagesM (m := Id) exec []) cfg st = (.ok (), st) := rfl

/-- When `earlyExited = true`, `runStagesM` skips every remaining stage WITHOUT
invoking `exec`, appending `mkSkippedOutcome` for each tail stage. -/
theorem runStagesM_earlyExited_skips_all_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (stages : List BackendStage) (st : DispatchState)
    (hExit : st.earlyExited = true) :
    DispatchM.runWith (runStagesM (m := Id) exec stages) cfg st =
      (.ok (), { st with outcomes := st.outcomes ++ stages.map mkSkippedOutcome }) := by
  induction stages generalizing st with
  | nil =>
      change (Except.ok (), st) = (Except.ok (), { st with outcomes := st.outcomes ++ [] })
      simp
  | cons s rest ih =>
      rw [runStagesM_cons_id, runStageM_earlyExited_id exec cfg s st hExit]
      dsimp only
      rw [ih { st with outcomes := st.outcomes ++ [mkSkippedOutcome s] } hExit]
      simp [List.append_assoc]

/-- **Stack-Order Theorem 1 (Log Preservation Under `DispatchM`)**:
When `s₁` succeeds with `o₁` and `s₂` fails with fatal error `err`, `DispatchM Id`
returns `(.error err, finalSt)` where **`o₁` is preserved inside `finalSt.outcomes`**. -/
theorem dispatchM_preserves_log_on_fatal_error
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s₁ s₂ : BackendStage) (rest : List BackendStage)
    (o₁ : StageOutcome) (err : DispatchError)
    (h1 : exec cfg s₁ = .ok o₁)
    (hCont : shouldContinueAfterStatus cfg.stopOnFirstViolation o₁.status = true)
    (h2 : exec cfg s₂ = .error err) :
    DispatchM.runWith (runStagesM (m := Id) exec (s₁ :: s₂ :: rest)) cfg {} =
      (.error err, { outcomes := [o₁], finalStatus := o₁.status, earlyExited := false }) := by
  rw [runStagesM_cons_id, runStageM_active_ok_id exec cfg s₁ {} o₁ rfl h1]
  simp only [List.nil_append, hCont, Bool.not_true]
  rw [runStagesM_cons_id, runStageM_active_error_id exec cfg s₂ _ err rfl h2]

/-- **Stack-Order Theorem 2 (Atomic Rollback Under `TransactionalM`)**:
With `StateT` stacked ABOVE `ExceptT`, the exact same failure on `s₂` discards
`o₁` completely and returns bare `.error err`. -/
theorem transactionalM_discards_log_on_fatal_error
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s₁ s₂ : BackendStage) (rest : List BackendStage)
    (o₁ : StageOutcome) (err : DispatchError)
    (h1 : exec cfg s₁ = .ok o₁)
    (h2 : exec cfg s₂ = .error err) :
    TransactionalM.runWith (runStagesTransactionalM (m := Id) exec (s₁ :: s₂ :: rest)) cfg {} =
      .error err := by
  rw [runStagesTransactionalM_cons_id, runStageTransactionalM_ok_id exec cfg s₁ {} o₁ h1]
  dsimp only
  rw [runStagesTransactionalM_cons_id, runStageTransactionalM_error_id exec cfg s₂ _ err h2]

/-- **Fail-Fast Counterexample Short-Circuit Theorem**:
When `cfg.stopOnFirstViolation = true` and Stage 1 returns `"violation"`,
`runStagesM` marks every subsequent stage (e.g. TLC, Apalache) as `skipped := true`
WITHOUT ever invoking `exec` on them. -/
theorem runStagesM_violation_skips_tail_id
    (exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome))
    (cfg : OrchestratorConfig) (s₁ : BackendStage) (rest : List BackendStage)
    (o₁ : StageOutcome)
    (hStop : cfg.stopOnFirstViolation = true)
    (h1 : exec cfg s₁ = .ok o₁)
    (hViol : o₁.status = "violation") :
    DispatchM.runWith (runStagesM (m := Id) exec (s₁ :: rest)) cfg {} =
      (.ok (),
        { outcomes := o₁ :: rest.map mkSkippedOutcome
          finalStatus := "violation"
          earlyExited := true }) := by
  have hNoCont : shouldContinueAfterStatus cfg.stopOnFirstViolation o₁.status = false := by
    simp [shouldContinueAfterStatus, hStop, hViol]
  rw [runStagesM_cons_id, runStageM_active_ok_id exec cfg s₁ {} o₁ rfl h1]
  rw [hNoCont]
  simp only [List.nil_append, Bool.not_false, hViol]
  rw [runStagesM_earlyExited_skips_all_id exec cfg rest _ rfl]
  rfl

end LeanPoo.Quint.Scheduler
