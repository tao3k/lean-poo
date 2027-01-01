/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Universal Zero-CLI In-Process Quint C11 FFI Bridge
  (`LeanPoo.FFI.QuintExports`).

  Domain-agnostic C11 `LEAN_EXPORT` bridge benefiting ALL `LeanPoo` verification
  domains (protocols, C3/C4 caches, lock-order/concurrency models, Linux kernel
  state machines, financial/business specs, and external TS/Node/Bun/Rust/Gerbil
  hosts) with ZERO dependency on `LeanPoo.Business`.

  Core operations are pure `Lean.Data.Json` (`Lean.Json` + `FromJson` / `ToJson`)
  functions with direct `Lean.Json` exports (`*_json`) plus thin UTF-8 boundary
  adapters for C11 string-ABI callers (`ffi/leanpoo_cabi.c`).
-/

import Lean.Data.Json
import LeanPoo.Quint.Emit
import LeanPoo.Quint.Ir
import LeanPoo.Quint.Itf
import LeanPoo.Quint.Policy
import LeanPoo.Quint.Orchestrator

namespace LeanPoo.FFI

open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Itf
open LeanPoo.Quint.Orchestrator
open LeanPoo.Verification

private def quintFfiOkJson (fields : List (String × Lean.Json)) : Lean.Json :=
  Lean.Json.mkObj (("ok", .bool true) :: fields)

private def quintFfiErrJson (msg : String) : Lean.Json :=
  Lean.Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def selectIrModule (doc : QntIrDocument) (moduleName : String) :
    Option QntIrModule :=
  if moduleName.trimAscii.toString.isEmpty then doc.modules.head?
  else doc.modules.find? fun m => m.name == moduleName

/-! ## 1. Pure `Lean.Data.Json` Core Entrypoints (Zero Double-Serialization) -/

/-- Extract structural complexity features (`QntIrFeatures`) directly from a
decoded `Lean.Json` Quint IR tree. -/
@[export leanpoo_ffi_quint_extract_features_json]
def quintExtractFeaturesJson (ir : Lean.Json) (moduleName : String) : Lean.Json :=
  match (Lean.fromJson? ir : Except String QntIrDocument) with
  | .error e => quintFfiErrJson e
  | .ok doc =>
      match selectIrModule doc moduleName with
      | none => quintFfiErrJson s!"quint-ir: module '{moduleName}' not found"
      | some m =>
          quintFfiOkJson
            [ ("module", .str m.name),
              ("features", Lean.toJson (extractIrFeatures m)) ]

/-- Frame-aware static effect audit directly over decoded `Lean.Json` IR and
policy trees. -/
@[export leanpoo_ffi_quint_audit_ir_json]
def quintAuditIrJson (ir auditPolicy : Lean.Json) (moduleName : String) : Lean.Json :=
  match (Lean.fromJson? ir : Except String QntIrDocument) with
  | .error e => quintFfiErrJson e
  | .ok doc =>
      match (Lean.fromJson? auditPolicy : Except String IrAuditPolicy) with
      | .error e => quintFfiErrJson e
      | .ok pol =>
          match selectIrModule doc moduleName with
          | none => quintFfiErrJson s!"quint-ir: module '{moduleName}' not found"
          | some m =>
              let findings := auditIrModule pol m
              quintFfiOkJson
                [ ("module", .str m.name),
                  ("features", Lean.toJson (extractIrFeatures m)),
                  ("findingCount", Lean.toJson findings.length),
                  ("findings", Lean.toJson findings) ]

/-- Materialize any `QuintSuitePolicy` JSON-POO `Lean.Json` document optionally
layered with a dynamic `Lean.Json` overlay under C3/C4 guardrails. -/
@[export leanpoo_ffi_quint_materialize_policy_json]
def quintMaterializePolicyJson (baseDoc : Lean.Json) (overlay? : Option Lean.Json) : Lean.Json :=
  let mergedE : Except String Lean.Json :=
    match overlay? with
    | none => .ok baseDoc
    | some ov => jsonCheckedMergeE baseDoc ov "quint-policy-overlay"
  match mergedE with
  | .error e => quintFfiErrJson e
  | .ok merged =>
      match parseQuintSuitePolicyJsonE merged "quint-policy" with
      | .error e => quintFfiErrJson e
      | .ok pol =>
          quintFfiOkJson
            [ ("defaultProfile", .str pol.defaultProfile),
              ("policy", pol.materializedJson) ]

/-- Parse any ITF (`--out-itf`) `Lean.Json` trace, compute per-step state diffs,
and emit a universal `leanpoo.counterexample.v1` `Lean.Json` witness envelope. -/
@[export leanpoo_ffi_quint_parse_itf_json]
def quintParseItfJson (itf : Lean.Json) (propertyName backendName : String) : Lean.Json :=
  match (Lean.fromJson? itf : Except String ItfTrace) with
  | .error e => quintFfiErrJson e
  | .ok tr =>
      let witness := tr.toCounterexampleWitness propertyName backendName
      quintFfiOkJson
        [ ("status", .str tr.status),
          ("isViolation", .bool tr.isViolation),
          ("stateCount", Lean.toJson tr.states.length),
          ("stepDiffs", Lean.toJson tr.stateDiffs),
          ("counterexample", witness.toJson) ]

/-- Compute a deterministic multi-backend verification plan (`OrchestrationPlan`)
directly from decoded Quint IR and `OrchestratorConfig` `Lean.Json` objects. -/
@[export leanpoo_ffi_quint_plan_orchestration_json]
def quintPlanOrchestrationJson (ir config : Lean.Json) (moduleName : String) : Lean.Json :=
  match (Lean.fromJson? ir : Except String QntIrDocument) with
  | .error e => quintFfiErrJson e
  | .ok doc =>
      let cfgE : Except String OrchestratorConfig :=
        match config with
        | .null => .ok {}
        | _ => Lean.fromJson? config
      match cfgE with
      | .error e => quintFfiErrJson e
      | .ok cfg =>
          match selectIrModule doc moduleName with
          | none => quintFfiErrJson s!"quint-ir: module '{moduleName}' not found"
          | some m =>
              let feat := extractIrFeatures m
              let plan := planOrchestration cfg feat
              quintFfiOkJson
                [ ("module", .str m.name),
                  ("features", Lean.toJson feat),
                  ("plan", Lean.toJson plan) ]

/-! ## 2. Thin UTF-8 Boundary Adapters for C11 String-ABI Callers -/

/-- Emit any auto-framed `QntSpec` prototype handle as a standalone `.qnt` module. -/
@[export leanpoo_ffi_quint_emit]
def exportQuintEmit (spec : QntSpec) : String :=
  spec.emitModule

@[export leanpoo_ffi_quint_extract_features]
def exportQuintExtractFeatures (irJson moduleName : String) : String :=
  match Lean.Json.parse irJson with
  | .error e => (quintFfiErrJson e).compress
  | .ok ir => (quintExtractFeaturesJson ir moduleName).compress

@[export leanpoo_ffi_quint_audit_ir]
def exportQuintAuditIr (irJson auditPolicyJson moduleName : String) : String :=
  let parsed : Except String (Lean.Json × Lean.Json) := do
    let ir ← Lean.Json.parse irJson
    let pol ←
      if auditPolicyJson.trimAscii.toString.isEmpty then .ok .null
      else Lean.Json.parse auditPolicyJson
    pure (ir, pol)
  match parsed with
  | .error e => (quintFfiErrJson e).compress
  | .ok (ir, pol) => (quintAuditIrJson ir pol moduleName).compress

@[export leanpoo_ffi_quint_materialize_policy]
def exportQuintMaterializePolicy (basePolicyJson overlayJson : String) : String :=
  let parsed : Except String (Lean.Json × Option Lean.Json) := do
    let baseDoc ← Lean.Json.parse basePolicyJson
    let ov? ←
      if overlayJson.trimAscii.toString.isEmpty then .ok none
      else some <$> Lean.Json.parse overlayJson
    pure (baseDoc, ov?)
  match parsed with
  | .error e => (quintFfiErrJson e).compress
  | .ok (baseDoc, ov?) => (quintMaterializePolicyJson baseDoc ov?).compress

@[export leanpoo_ffi_quint_parse_itf]
def exportQuintParseItf (itfJson propertyName backendName : String) : String :=
  match Lean.Json.parse itfJson with
  | .error e => (quintFfiErrJson e).compress
  | .ok itf => (quintParseItfJson itf propertyName backendName).compress

@[export leanpoo_ffi_quint_plan_orchestration]
def exportQuintPlanOrchestration (irJson configJson moduleName : String) : String :=
  let parsed : Except String (Lean.Json × Lean.Json) := do
    let ir ← Lean.Json.parse irJson
    let cfg ←
      if configJson.trimAscii.toString.isEmpty then .ok .null
      else Lean.Json.parse configJson
    pure (ir, cfg)
  match parsed with
  | .error e => (quintFfiErrJson e).compress
  | .ok (ir, cfg) => (quintPlanOrchestrationJson ir cfg moduleName).compress

end LeanPoo.FFI
