/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Universal Unified Multi-Backend Quint Verification Orchestrator
  (`LeanPoo.Quint.Orchestrator`).

  Provides a single domain-agnostic scheduling algebra and runtime engine across:
  1. `.zeroCliTs`   — in-memory Zero-CLI Quint TypeScript evaluator (~10-90ms)
  2. `.zeroCliRust` — in-memory Zero-CLI Quint native Rust evaluator (`quint_evaluator`)
  3. `.tlc`         — explicit-state TLC model checker (preferred for nonlinear arithmetic
                      and finite state spaces where Z3 SMT struggles)
  4. `.apalache`    — symbolic Apalache SMT/BMC model checker (with optional server endpoint)

  Planning is driven purely by extracted `QntIrFeatures` + dynamic `Lean.Data.Json`
  configuration (`OrchestratorConfig`), with kernel-proved routing guarantees
  (`0 sorryAx`) and ZERO dependency on `LeanPoo.Business`.
-/

import Lean.Data.Json
import LeanPoo.Quint.Ir
import LeanPoo.Quint.Itf
import LeanPoo.Quint.Bridge
import LeanPoo.Quint.Runner

namespace LeanPoo.Quint.Orchestrator

open Lean (Json)
open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Itf
open LeanPoo.Quint.Bridge

/-! ## 1. Universal Multi-Backend Algebra (`Lean.Data.Json`) -/

/-- Supported verification backends in unified multi-backend orchestration. -/
inductive VerificationBackend where
  | zeroCliTs
  | zeroCliRust
  | tlc
  | apalache
  deriving DecidableEq, Repr, Inhabited

def VerificationBackend.asString : VerificationBackend → String
  | .zeroCliTs   => "zero-cli-ts"
  | .zeroCliRust => "zero-cli-rust"
  | .tlc         => "tlc"
  | .apalache    => "apalache"

def VerificationBackend.ofString? : String → Option VerificationBackend
  | "zero-cli-ts"   => some .zeroCliTs
  | "zero-cli-rust" => some .zeroCliRust
  | "tlc"           => some .tlc
  | "apalache"      => some .apalache
  | _               => none

def VerificationBackend.isZeroCli : VerificationBackend → Bool
  | .zeroCliTs | .zeroCliRust => true
  | .tlc | .apalache => false

instance : Lean.ToJson VerificationBackend where
  toJson b := .str b.asString

instance : Lean.FromJson VerificationBackend where
  fromJson? j := do
    let s : String ← Lean.fromJson? j
    match VerificationBackend.ofString? s with
    | some b => .ok b
    | none => .error s!"unknown VerificationBackend '{s}'"

/-- Dynamic JSON-configurable orchestration policy (zero hardcoded domain rules). -/
structure OrchestratorConfig where
  enableZeroCli : Bool := true
  preferRustFuzz : Bool := false
  enableTlcEscalation : Bool := false
  enableApalacheEscalation : Bool := false
  forceSmtOnNonlinear : Bool := false
  stopOnFirstViolation : Bool := true
  maxSamples : Nat := 300
  maxSteps : Nat := 14
  seed : Nat := 42
  tlcTimeoutSec : Nat := 60
  apalacheMaxSteps : Nat := 10
  apalacheServerEndpoint : Option String := none
  deriving DecidableEq, Repr

instance : Lean.ToJson OrchestratorConfig where
  toJson c :=
    Json.mkObj
      [ ("enableZeroCli", Lean.toJson c.enableZeroCli),
        ("preferRustFuzz", Lean.toJson c.preferRustFuzz),
        ("enableTlcEscalation", Lean.toJson c.enableTlcEscalation),
        ("enableApalacheEscalation", Lean.toJson c.enableApalacheEscalation),
        ("forceSmtOnNonlinear", Lean.toJson c.forceSmtOnNonlinear),
        ("stopOnFirstViolation", Lean.toJson c.stopOnFirstViolation),
        ("maxSamples", Lean.toJson c.maxSamples),
        ("maxSteps", Lean.toJson c.maxSteps),
        ("seed", Lean.toJson c.seed),
        ("tlcTimeoutSec", Lean.toJson c.tlcTimeoutSec),
        ("apalacheMaxSteps", Lean.toJson c.apalacheMaxSteps),
        ("apalacheServerEndpoint", match c.apalacheServerEndpoint with
          | some ep => .str ep
          | none => .null) ]

instance : Lean.FromJson OrchestratorConfig where
  fromJson? j := do
    let d : OrchestratorConfig := {}
    let ep? : Option String :=
      match j.getObjVal? "apalacheServerEndpoint" with
      | .ok (.str s) => if s.isEmpty then none else some s
      | _ => none
    pure
      { enableZeroCli := (j.getObjValAs? Bool "enableZeroCli").toOption.getD d.enableZeroCli
        preferRustFuzz := (j.getObjValAs? Bool "preferRustFuzz").toOption.getD d.preferRustFuzz
        enableTlcEscalation := (j.getObjValAs? Bool "enableTlcEscalation").toOption.getD d.enableTlcEscalation
        enableApalacheEscalation := (j.getObjValAs? Bool "enableApalacheEscalation").toOption.getD d.enableApalacheEscalation
        forceSmtOnNonlinear := (j.getObjValAs? Bool "forceSmtOnNonlinear").toOption.getD d.forceSmtOnNonlinear
        stopOnFirstViolation := (j.getObjValAs? Bool "stopOnFirstViolation").toOption.getD d.stopOnFirstViolation
        maxSamples := (j.getObjValAs? Nat "maxSamples").toOption.getD d.maxSamples
        maxSteps := (j.getObjValAs? Nat "maxSteps").toOption.getD d.maxSteps
        seed := (j.getObjValAs? Nat "seed").toOption.getD d.seed
        tlcTimeoutSec := (j.getObjValAs? Nat "tlcTimeoutSec").toOption.getD d.tlcTimeoutSec
        apalacheMaxSteps := (j.getObjValAs? Nat "apalacheMaxSteps").toOption.getD d.apalacheMaxSteps
        apalacheServerEndpoint := ep? }

/-- A single scheduled backend stage in an `OrchestrationPlan`. -/
structure BackendStage where
  backend : VerificationBackend
  rationale : String
  maxSamples : Nat := 0
  maxSteps : Nat := 0
  deriving DecidableEq, Repr

instance : Lean.ToJson BackendStage where
  toJson s :=
    Json.mkObj
      [ ("backend", Lean.toJson s.backend),
        ("rationale", .str s.rationale),
        ("maxSamples", Lean.toJson s.maxSamples),
        ("maxSteps", Lean.toJson s.maxSteps) ]

/-- Complete declarative multi-backend verification plan derived from IR features. -/
structure OrchestrationPlan where
  moduleName : String
  stages : List BackendStage
  stopOnFirstViolation : Bool
  avoidedSmtForNonlinear : Bool
  deriving DecidableEq, Repr

instance : Lean.ToJson OrchestrationPlan where
  toJson p :=
    Json.mkObj
      [ ("moduleName", .str p.moduleName),
        ("stageCount", Lean.toJson p.stages.length),
        ("stages", Lean.toJson p.stages),
        ("stopOnFirstViolation", Lean.toJson p.stopOnFirstViolation),
        ("avoidedSmtForNonlinear", Lean.toJson p.avoidedSmtForNonlinear) ]

/-! ## 2. Pure IR-Feature & JSON-POO Multi-Backend Planner -/

/-- Select the optimal Zero-CLI fast-path backend (`zero-cli-rust` when explicitly
preferred or high-sample fuzzing, otherwise `zero-cli-ts`). -/
def selectZeroCliBackend (cfg : OrchestratorConfig) (feat : QntIrFeatures) :
    VerificationBackend :=
  if cfg.preferRustFuzz || cfg.maxSamples >= 2000 || (feat.hasNondet && cfg.maxSamples >= 1000) then
    .zeroCliRust
  else
    .zeroCliTs

/-- Compute a deterministic, feature-driven multi-backend verification plan from
`QntIrFeatures` and `OrchestratorConfig`.

Key scientific routing rules:
1. If `enableZeroCli = true`, Stage 1 is ALWAYS Zero-CLI (`.zeroCliTs` or `.zeroCliRust`)
   for millisecond feedback and immediate ITF counterexample discovery.
2. When `feat.hasNonlinearArith = true` and `cfg.forceSmtOnNonlinear = false`,
   Apalache SMT is NEVER scheduled; exhaustive verification routes to `.tlc`.
3. When `feat.hasNonlinearArith = false`, `.tlc` and/or `.apalache` are scheduled
   according to `enableTlcEscalation` / `enableApalacheEscalation`. -/
def planOrchestration (cfg : OrchestratorConfig) (feat : QntIrFeatures) :
    OrchestrationPlan :=
  let stage1 : List BackendStage :=
    if cfg.enableZeroCli then
      let b := selectZeroCliBackend cfg feat
      let why := match b with
        | .zeroCliRust => "zero-cli native Rust evaluator for high-sample randomized exploration"
        | _ => "zero-cli in-memory TypeScript evaluator for low-latency IR+ITF verification"
      [{ backend := b, rationale := why, maxSamples := cfg.maxSamples, maxSteps := cfg.maxSteps }]
    else
      []
  let avoidSmt := feat.hasNonlinearArith && !cfg.forceSmtOnNonlinear
  let stageTlc : List BackendStage :=
    if cfg.enableTlcEscalation || (avoidSmt && cfg.enableApalacheEscalation) then
      let why :=
        if avoidSmt then
          "explicit-state TLC escalation (bypassing Z3/Apalache on nonlinear integer arithmetic)"
        else
          "explicit-state TLC exhaustive model checking escalation"
      [{ backend := .tlc, rationale := why, maxSamples := 0, maxSteps := cfg.maxSteps }]
    else
      []
  let stageApalache : List BackendStage :=
    if cfg.enableApalacheEscalation && !avoidSmt then
      let why :=
        if feat.hasQuantifiers || feat.hasMapOrSetVars then
          "symbolic Apalache BMC escalation for quantified/set-map state space"
        else
          "symbolic Apalache bounded model checking escalation"
      [{ backend := .apalache, rationale := why, maxSamples := 0, maxSteps := cfg.apalacheMaxSteps }]
    else
      []
  { moduleName := feat.moduleName
    stages := stage1 ++ stageTlc ++ stageApalache
    stopOnFirstViolation := cfg.stopOnFirstViolation
    avoidedSmtForNonlinear := avoidSmt }

/-- Pure early-exit decision rule used between orchestration stages. -/
def shouldContinueAfterStatus (stopOnFirstViolation : Bool) (status : String) : Bool :=
  !(stopOnFirstViolation && status == "violation")

/-! ## 3. Kernel-Proved Orchestration Soundness Theorems (`0 sorryAx`) -/

/-- `VerificationBackend` string codec roundtrips exactly for every backend. -/
theorem verificationBackend_roundtrip (b : VerificationBackend) :
    VerificationBackend.ofString? b.asString = some b := by
  cases b <;> rfl

/-- `VerificationBackend` `ToJson` / `FromJson` roundtrips exactly. -/
theorem verificationBackend_json_roundtrip (b : VerificationBackend) :
    (Lean.fromJson? (Lean.toJson b) : Except String VerificationBackend) = .ok b := by
  cases b <;> rfl

/-- Unknown backend strings fail closed. -/
theorem verificationBackend_rejects_unknown :
    VerificationBackend.ofString? "z3-raw" = none := rfl

/-- Whenever Zero-CLI is enabled, Stage 1 is guaranteed to be a Zero-CLI backend. -/
theorem plan_starts_zero_cli_when_enabled (cfg : OrchestratorConfig) (feat : QntIrFeatures)
    (hEn : cfg.enableZeroCli = true) :
    ∃ s rest, (planOrchestration cfg feat).stages = s :: rest ∧ s.backend.isZeroCli = true := by
  unfold planOrchestration
  simp only [hEn, ite_true, List.cons_append]
  refine ⟨_, _, rfl, ?_⟩
  unfold selectZeroCliBackend
  split <;> rfl

/-- Nonlinear arithmetic specs never schedule Apalache SMT unless `forceSmtOnNonlinear = true`. -/
theorem plan_respects_nonlinear_no_smt (cfg : OrchestratorConfig) (feat : QntIrFeatures)
    (hNl : feat.hasNonlinearArith = true) (hNoForce : cfg.forceSmtOnNonlinear = false) :
    ∀ s ∈ (planOrchestration cfg feat).stages, s.backend ≠ .apalache := by
  intro s hs
  cases hEn : cfg.enableZeroCli <;> cases hTlc : cfg.enableTlcEscalation <;>
    cases hApa : cfg.enableApalacheEscalation <;>
    simp [planOrchestration, hNl, hNoForce, hEn, hTlc, hApa] at hs
  all_goals try (rcases hs with rfl | rfl)
  all_goals try (subst hs)
  all_goals (dsimp; try (unfold selectZeroCliBackend; split))
  all_goals decide

/-- When `stopOnFirstViolation = true`, finding a `"violation"` halts subsequent stages. -/
theorem early_exit_stops_after_violation :
    shouldContinueAfterStatus true "violation" = false := rfl

/-! ## 4. Unified Live Multi-Backend Runtime Executor -/

/-- Outcome of a single backend stage execution. -/
structure StageOutcome where
  backend : VerificationBackend
  status : String
  skipped : Bool := false
  samples : Nat := 0
  stepDiffCount : Nat := 0
  hasWitness : Bool := false
  elapsedMs : Float := 0.0
  detail : String := ""
  deriving Repr

instance : Lean.ToJson StageOutcome where
  toJson o :=
    Json.mkObj
      [ ("backend", Lean.toJson o.backend),
        ("status", .str o.status),
        ("skipped", Lean.toJson o.skipped),
        ("samples", Lean.toJson o.samples),
        ("stepDiffCount", Lean.toJson o.stepDiffCount),
        ("hasWitness", Lean.toJson o.hasWitness),
        ("elapsedMs", Lean.toJson o.elapsedMs),
        ("detail", .str o.detail) ]

/-- Full multi-backend verification report with IR features, findings, plan, and stage outcomes. -/
structure OrchestrationReport where
  moduleName : String
  invariant : String
  finalStatus : String
  features : QntIrFeatures
  findings : List IrAuditFinding
  plan : OrchestrationPlan
  outcomes : List StageOutcome
  earlyExited : Bool
  deriving Repr

instance : Lean.ToJson OrchestrationReport where
  toJson r :=
    Json.mkObj
      [ ("schema", .str "leanpoo.quint.orchestration.v1"),
        ("moduleName", .str r.moduleName),
        ("invariant", .str r.invariant),
        ("finalStatus", .str r.finalStatus),
        ("earlyExited", Lean.toJson r.earlyExited),
        ("features", Lean.toJson r.features),
        ("findingCount", Lean.toJson r.findings.length),
        ("findings", Lean.toJson r.findings),
        ("plan", Lean.toJson r.plan),
        ("outcomes", Lean.toJson r.outcomes) ]

private def runQuintCliBackend (backend : VerificationBackend)
    (qntPath : System.FilePath) (main init step invariant : String)
    (cfg : OrchestratorConfig) : IO StageOutcome := do
  let t0 ← IO.monoMsNow
  let absQnt ← IO.FS.realPath qntPath
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let workDir := System.FilePath.mk tmpBase / s!"leanpoo-orch-{t0}"
  IO.FS.createDirAll workDir
  let baseArgs : Array String :=
    match backend with
    | .tlc =>
        #[ "verify",
           "--backend=tlc",
           s!"--main={main}",
           s!"--init={init}",
           s!"--step={step}",
           s!"--invariant={invariant}",
           absQnt.toString ]
    | .apalache =>
        let epArgs := match cfg.apalacheServerEndpoint with
          | some ep => #[s!"--server-endpoint={ep}"]
          | none => #[]
        #[ "verify",
           "--backend=apalache",
           s!"--main={main}",
           s!"--init={init}",
           s!"--step={step}",
           s!"--invariant={invariant}",
           s!"--max-steps={cfg.apalacheMaxSteps}" ] ++ epArgs ++ #[absQnt.toString]
    | _ => #[]
  try
    let out ← IO.Process.output { cmd := "quint", args := baseArgs, cwd := some workDir }
    let elapsed := Float.ofNat ((← IO.monoMsNow) - t0)
    let combined := out.stdout ++ "\n" ++ out.stderr
    let status :=
      if out.exitCode == 0 then "ok"
      else if (combined.splitOn "violated").length > 1 || (combined.splitOn "Violation").length > 1 then "violation"
      else "error"
    pure
      { backend := backend
        status := status
        skipped := false
        elapsedMs := elapsed
        detail := if out.exitCode == 0 then "verified" else out.stderr.trimAscii.toString }
  catch err =>
    let elapsed := Float.ofNat ((← IO.monoMsNow) - t0)
    pure
      { backend := backend
        status := "error"
        skipped := false
        elapsedMs := elapsed
        detail := s!"failed to invoke quint CLI: {err}" }
  finally
    try IO.FS.removeDirAll workDir catch _ => pure ()

/-- Execute the full unified multi-backend orchestration pipeline on an
authoritative `.qnt` file:
1. Typecheck & extract `QntIrFeatures` + `auditIrModule` in-memory via `sess`.
2. Derive deterministic `OrchestrationPlan` via `planOrchestration`.
3. Execute stages in order (Zero-CLI TS/Rust via `sess`, TLC / Apalache escalation
   when configured), short-circuiting immediately when `stopOnFirstViolation = true`
   and a verified counterexample is found. -/
def runFile (sess : QuintBridgeSession)
    (cfg : OrchestratorConfig) (policy : IrAuditPolicy)
    (qntPath : System.FilePath) (main : String)
    (init : String := "init") (step : String := "step")
    (invariant : String := "true") : IO (Except String OrchestrationReport) := do
  let src ← IO.FS.readFile qntPath
  let baseDir := (qntPath.parent.map System.FilePath.toString).getD "."
  let name := qntPath.fileName.getD qntPath.toString
  match ← sess.typecheckSource src name baseDir with
  | .error e => return .error e
  | .ok tc =>
      let modOpt :=
        if main.isEmpty then tc.doc.modules.head?
        else tc.doc.modules.find? fun m => m.name == main
      match modOpt with
      | none => return .error s!"Orchestrator: module '{main}' not found in IR"
      | some m =>
          let feat := extractIrFeatures m
          let findings := auditIrModule policy m
          let plan := planOrchestration cfg feat
          let mut outcomes : List StageOutcome := []
          let mut finalStatus := "ok"
          let mut earlyExited := false
          for stage in plan.stages do
            if earlyExited then
              outcomes := outcomes ++
                [{ backend := stage.backend
                   status := "skipped"
                   skipped := true
                   detail := "early-exit after prior counterexample witness" }]
            else
              let outcome ←
                match stage.backend with
                | .zeroCliTs | .zeroCliRust =>
                    let b : BridgeSimBackend :=
                      if stage.backend == .zeroCliRust then .rust else .ts
                    let req : BridgeSimRequest :=
                      { source := src
                        sourceName := name
                        baseDir := baseDir
                        main := m.name
                        init := init
                        step := step
                        invariant := invariant
                        maxSamples := stage.maxSamples
                        maxSteps := stage.maxSteps
                        seed := cfg.seed
                        backend := b }
                    match ← sess.auditAndSimulate policy req with
                    | .error err =>
                        pure { backend := stage.backend, status := "error", detail := err }
                    | .ok rep =>
                        pure
                          { backend := stage.backend
                            status := rep.simStatus
                            samples := rep.samples
                            stepDiffCount := rep.stepDiffs.length
                            hasWitness := rep.witness?.isSome
                            elapsedMs := rep.elapsedMs
                            detail := stage.rationale }
                | .tlc | .apalache =>
                    runQuintCliBackend stage.backend qntPath m.name init step invariant cfg
              outcomes := outcomes ++ [outcome]
              finalStatus := outcome.status
              if !shouldContinueAfterStatus cfg.stopOnFirstViolation outcome.status then
                earlyExited := true
          pure (.ok
            { moduleName := m.name
              invariant := invariant
              finalStatus := finalStatus
              features := feat
              findings := findings
              plan := plan
              outcomes := outcomes
              earlyExited := earlyExited })

end LeanPoo.Quint.Orchestrator
