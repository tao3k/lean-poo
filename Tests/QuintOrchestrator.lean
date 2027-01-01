/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Hermetic `Lean.Data.Json` tests for `LeanPoo.Quint.Orchestrator` and
  `leanpoo_ffi_quint_plan_orchestration_json`.
-/

import Lean.Data.Json
import LeanPoo.Quint.Orchestrator
import LeanPoo.FFI.QuintExports

open Lean (Json)
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Orchestrator
open LeanPoo.FFI

namespace Tests.QuintOrchestrator

#guard VerificationBackend.ofString? VerificationBackend.zeroCliTs.asString == some .zeroCliTs
#guard VerificationBackend.ofString? VerificationBackend.zeroCliRust.asString == some .zeroCliRust
#guard VerificationBackend.ofString? VerificationBackend.tlc.asString == some .tlc
#guard VerificationBackend.ofString? VerificationBackend.apalache.asString == some .apalache
#guard VerificationBackend.ofString? "unknown" == none

-- 1. Linear spec with escalation -> Zero-CLI TS + TLC + Apalache
private def linearFeat : QntIrFeatures :=
  { moduleName := "KernelCap"
    varCount := 7
    actionCount := 10
    invariantCount := 3
    hasNondet := true
    hasNonlinearArith := false
    hasQuantifiers := false
    hasMapOrSetVars := true
    maxActionMutations := 7 }

private def fullEscalationCfg : OrchestratorConfig :=
  { enableZeroCli := true
    preferRustFuzz := false
    enableTlcEscalation := true
    enableApalacheEscalation := true
    maxSamples := 300 }

#guard (planOrchestration fullEscalationCfg linearFeat).stages.map (·.backend) ==
  [.zeroCliTs, .tlc, .apalache]
#guard (planOrchestration fullEscalationCfg linearFeat).avoidedSmtForNonlinear == false

-- 2. Nonlinear arithmetic spec with Apalache requested -> automatically reroutes to TLC (0 SMT)
private def nonlinearFeat : QntIrFeatures :=
  { linearFeat with moduleName := "NonlinearClearing", hasNonlinearArith := true }

private def apalacheOnlyCfg : OrchestratorConfig :=
  { enableZeroCli := true
    enableTlcEscalation := false
    enableApalacheEscalation := true
    forceSmtOnNonlinear := false
    maxSamples := 2000 }

#guard (planOrchestration apalacheOnlyCfg nonlinearFeat).stages.map (·.backend) ==
  [.zeroCliRust, .tlc]
#guard (planOrchestration apalacheOnlyCfg nonlinearFeat).avoidedSmtForNonlinear == true

-- 3. Dynamic `Lean.Data.Json` OrchestratorConfig decode & FFI planner
private def sampleIr : Json := json% {
  stage: "typechecking",
  modules: [{
    id: 1,
    name: "FeeSplit",
    declarations: [
      { kind: "var", id: 2, name: "x", typeAnnotation: { id: 3, kind: "int" } },
      { kind: "var", id: 4, name: "y", typeAnnotation: { id: 5, kind: "int" } },
      {
        kind: "def", id: 6, name: "step", qualifier: "action",
        expr: {
          id: 7, kind: "app", opcode: "assign",
          args: [
            { id: 8, kind: "name", name: "x" },
            { id: 9, kind: "app", opcode: "imul", args: [{ id: 10, kind: "name", name: "x" }, { id: 11, kind: "name", name: "y" }] }
          ]
        }
      }
    ]
  }],
  types: {},
  effects: {}
}

private def sampleCfgJson : Json := json% {
  enableZeroCli: true,
  preferRustFuzz: true,
  enableTlcEscalation: false,
  enableApalacheEscalation: true,
  forceSmtOnNonlinear: false,
  maxSamples: 500
}

private def ffiPlanResp : Json := quintPlanOrchestrationJson sampleIr sampleCfgJson "FeeSplit"

#guard (ffiPlanResp.getObjValAs? Bool "ok").toOption == some true
#guard ((ffiPlanResp.getObjVal? "plan").toOption.bind fun p =>
  (p.getObjValAs? Bool "avoidedSmtForNonlinear").toOption) == some true
#guard ((ffiPlanResp.getObjVal? "plan").toOption.bind fun p =>
  (p.getObjValAs? Nat "stageCount").toOption) == some 2

-- 4. Rust evaluator capability probe fallback & Apalache server pool JSON roundtrip
#guard resolveZeroCliRuntimeBackend .zeroCliRust false == .zeroCliTs
#guard resolveZeroCliRuntimeBackend .zeroCliRust true == .zeroCliRust
#guard resolveZeroCliRuntimeBackend .zeroCliTs false == .zeroCliTs
#guard resolveZeroCliRuntimeBackend .tlc false == .tlc

private def cfgRoundtrip : Except String OrchestratorConfig :=
  Lean.fromJson? (Lean.toJson { fullEscalationCfg with useApalacheServerPool := false })

#guard match cfgRoundtrip with
  | .ok c => c.useApalacheServerPool == false && c.enableApalacheEscalation == true
  | .error _ => false

end Tests.QuintOrchestrator
