/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Universal Zero-CLI In-Process Quint C11 FFI Bridge
  (`LeanPoo.FFI.QuintExports`).

  Domain-agnostic C11 `LEAN_EXPORT` bridge benefiting ALL `LeanPoo` verification
  domains (protocols, C3/C4 caches, lock-order/concurrency models, Linux kernel
  state machines, financial/business specs, and external TS/Node/Bun/Rust/Gerbil
  hosts) with ZERO dependency on `LeanPoo.Business`:
  - `leanpoo_ffi_quint_emit`: auto-framed `.qnt` emission from `QntSpec`.
  - `leanpoo_ffi_quint_extract_features`: pure IR structural feature extraction
    from official `quint typecheck --out` / in-memory `@informalsystems/quint` IR.
  - `leanpoo_ffi_quint_audit_ir`: frame-aware static read/write effect auditing
    (unchecked sensitive writes, cross-boundary mutations, uncovered writes).
  - `leanpoo_ffi_quint_materialize_policy`: general C3/C4 JSON-POO
    `QuintSuitePolicy` materialization with optional Agent JSON overlays.
  - `leanpoo_ffi_quint_parse_itf`: universal ITF (`--out-itf`) counterexample
    parser, per-step state diffs, and `leanpoo.counterexample.v1` export.
-/

import LeanPoo.Quint.Emit
import LeanPoo.Quint.Ir
import LeanPoo.Quint.Itf
import LeanPoo.Quint.Policy

namespace LeanPoo.FFI

open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Itf
open LeanPoo.Verification

private def quintFfiOk (fields : List (String × Lean.Json)) : String :=
  (Lean.Json.mkObj (("ok", .bool true) :: fields)).compress

private def quintFfiErr (msg : String) : String :=
  (Lean.Json.mkObj [("ok", .bool false), ("error", .str msg)]).compress

private def parseStrListMapE (j : Lean.Json) (field : String) :
    Except String (List (String × List String)) := do
  match j.getObjVal? field with
  | .error _ => pure []
  | .ok (.obj m) =>
      m.toList.mapM fun (k, v) =>
        match v with
        | .arr xs => do
            let strs ← xs.toList.mapM fun x =>
              match x with
              | .str s => .ok s
              | _ => .error s!"audit-policy.{field}.{k}: expected array of strings"
            pure (k, strs)
        | _ => .error s!"audit-policy.{field}.{k}: expected array of strings"
  | .ok _ => .error s!"audit-policy.{field}: expected JSON object mapping name -> string[]"

private def parseIrAuditPolicyJsonE (raw : String) : Except String IrAuditPolicy := do
  if raw.trimAscii.toString.isEmpty then
    return {}
  let j ← Lean.Json.parse raw
  let sens ← parseStrListMapE j "sensitiveGuards"
  let bnd ← parseStrListMapE j "boundaryRules"
  let reqCov :=
    match j.getObjVal? "requireInvariantCoverage" with
    | .ok (.bool b) => b
    | _ => true
  pure { sensitiveGuards := sens, boundaryRules := bnd, requireInvariantCoverage := reqCov }

private def encodeIrFinding (f : IrAuditFinding) : Lean.Json :=
  match f with
  | .uncheckedSensitiveMutation act target req =>
      Lean.Json.mkObj
        [ ("kind", .str "unchecked-sensitive-mutation"),
          ("action", .str act),
          ("targetVar", .str target),
          ("requiredGuards", .arr (req.map Lean.Json.str).toArray) ]
  | .crossBoundaryMutation act fv =>
      Lean.Json.mkObj
        [ ("kind", .str "cross-boundary-mutation"),
          ("action", .str act),
          ("forbiddenVar", .str fv) ]
  | .uncoveredMutation v =>
      Lean.Json.mkObj
        [ ("kind", .str "uncovered-mutation"),
          ("varName", .str v) ]

private def encodeIrFeatures (feat : QntIrFeatures) : Lean.Json :=
  Lean.Json.mkObj
    [ ("moduleName", .str feat.moduleName),
      ("varCount", Lean.Json.num feat.varCount),
      ("actionCount", Lean.Json.num feat.actionCount),
      ("invariantCount", Lean.Json.num feat.invariantCount),
      ("hasNonlinearArith", .bool feat.hasNonlinearArith),
      ("hasNondet", .bool feat.hasNondet),
      ("hasQuantifiers", .bool feat.hasQuantifiers),
      ("hasMapOrSetVars", .bool feat.hasMapOrSetVars),
      ("maxActionMutations", Lean.Json.num feat.maxActionMutations) ]

private def selectIrModule (doc : QntIrDocument) (moduleName : String) :
    Option QntIrModule :=
  if moduleName.trimAscii.toString.isEmpty then doc.modules.head?
  else doc.modules.find? fun m => m.name == moduleName

/-- Emit any auto-framed `QntSpec` prototype handle as a standalone `.qnt` module. -/
@[export leanpoo_ffi_quint_emit]
def exportQuintEmit (spec : QntSpec) : String :=
  spec.emitModule

/-- Extract structural complexity features (`QntIrFeatures`) from an official
Quint JSON IR payload for arbitrary downstream solver routing or telemetry. -/
@[export leanpoo_ffi_quint_extract_features]
def exportQuintExtractFeatures (irJson moduleName : String) : String :=
  match parseQuintIrE irJson with
  | .error e => quintFfiErr e
  | .ok doc =>
      match selectIrModule doc moduleName with
      | none => quintFfiErr s!"quint-ir: module '{moduleName}' not found"
      | some m =>
          let feat := extractIrFeatures m
          quintFfiOk [("module", .str m.name), ("features", encodeIrFeatures feat)]

/-- Frame-aware static effect audit over an official Quint JSON IR payload
(`quint typecheck --out` or in-memory `@informalsystems/quint` output) with
zero CLI spawning. -/
@[export leanpoo_ffi_quint_audit_ir]
def exportQuintAuditIr (irJson auditPolicyJson moduleName : String) : String :=
  match parseQuintIrE irJson with
  | .error e => quintFfiErr e
  | .ok doc =>
      match parseIrAuditPolicyJsonE auditPolicyJson with
      | .error e => quintFfiErr e
      | .ok pol =>
          match selectIrModule doc moduleName with
          | none => quintFfiErr s!"quint-ir: module '{moduleName}' not found"
          | some m =>
              let findings := auditIrModule pol m
              let feat := extractIrFeatures m
              quintFfiOk
                [ ("module", .str m.name),
                  ("features", encodeIrFeatures feat),
                  ("findingCount", Lean.Json.num findings.length),
                  ("findings", .arr (findings.map encodeIrFinding).toArray) ]

/-- Materialize any general `QuintSuitePolicy` JSON-POO document optionally
layered with a dynamic JSON overlay under C3 inheritance and fail-closed C4
`$sealed` / `$min` / `$max` / `$appendOnly` / `$required` contracts. -/
@[export leanpoo_ffi_quint_materialize_policy]
def exportQuintMaterializePolicy (basePolicyJson overlayJson : String) : String :=
  match Lean.Json.parse basePolicyJson with
  | .error e => quintFfiErr s!"quint-policy base parse error: {e}"
  | .ok baseDoc =>
      let mergedE : Except String Lean.Json :=
        if overlayJson.trimAscii.toString.isEmpty then .ok baseDoc
        else do
          let ov ← Lean.Json.parse overlayJson
          jsonCheckedMergeE baseDoc ov "quint-policy-overlay"
      match mergedE with
      | .error e => quintFfiErr e
      | .ok merged =>
          match parseQuintSuitePolicyJsonE merged "quint-policy" with
          | .error e => quintFfiErr e
          | .ok pol =>
              quintFfiOk
                [ ("defaultProfile", .str pol.defaultProfile),
                  ("policy", pol.materializedJson) ]

/-- Parse any ITF (`--out-itf`) counterexample trace JSON emitted by `sim`,
`tlc`, or `apalache`, compute per-step state diffs, and emit a universal
`leanpoo.counterexample.v1` JSON witness envelope. -/
@[export leanpoo_ffi_quint_parse_itf]
def exportQuintParseItf (itfJson propertyName backendName : String) : String :=
  match parseItfTraceE itfJson with
  | .error e => quintFfiErr e
  | .ok tr =>
      let diffsJson := tr.stateDiffs.map fun d =>
        Lean.Json.mkObj
          [ ("stepIndex", Lean.Json.num d.stepIndex),
            ("changedVars", .arr (d.changedVars.map fun (v, before, after) =>
              Lean.Json.mkObj
                [ ("var", .str v),
                  ("before", before.toJson),
                  ("after", after.toJson) ]).toArray) ]
      let witness := tr.toCounterexampleWitness propertyName backendName
      quintFfiOk
        [ ("status", .str tr.status),
          ("isViolation", .bool tr.isViolation),
          ("stateCount", Lean.Json.num tr.states.length),
          ("stepDiffs", .arr diffsJson.toArray),
          ("counterexample", witness.toJson) ]

end LeanPoo.FFI
