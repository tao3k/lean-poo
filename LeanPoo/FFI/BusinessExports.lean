/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Direct C11 Business-Verification ABI (`LeanPoo.FFI.BusinessExports`).

  Focused strictly on business-layer contract closure, call-site guard scanning,
  counterexample schema admission, and business strategy presets.
  Universal Quint IR/ITF/Policy/Emission C11 FFI exports live independently in
  `LeanPoo.FFI.QuintExports` so every `LeanPoo` verification domain benefits.
-/

import LeanPoo.Business.Projection
import LeanPoo.Business.Strategy
import LeanPoo.Challenge.JsonSchedule
import LeanPoo.FFI.QuintExports

namespace LeanPoo.FFI

open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint

/-! ## 1. Direct C11 Constructors for Cross-Service Assume-Guarantee DAGs -/

/-- Empty `List ContractNodeSpec` handle (zero serialization). -/
@[export leanpoo_ffi_business_nodes_nil]
def exportBusinessNodesNil : List ContractNodeSpec := []

/-- Prepend a service `ContractNodeSpec` onto a native `List ContractNodeSpec` handle. -/
@[export leanpoo_ffi_business_nodes_cons]
def exportBusinessNodesCons
    (id : String) (rank : UInt32)
    (assumes guarantees : List String)
    (nodes : List ContractNodeSpec) : List ContractNodeSpec :=
  { id := id, rank := rank.toNat, assumes := assumes, guarantees := guarantees } :: nodes

/-- In-process Assume-Guarantee DAG closure check returning the violation count
(`0` = closed and acyclic, `> 0` = dangling, self-discharged, or rank-inverted). -/
@[export leanpoo_ffi_business_closure_violations]
def exportBusinessClosureViolations
    (nodes : List ContractNodeSpec) (dischargedPremises : List String) : UInt32 :=
  (checkBusinessClosure nodes dischargedPremises).length.toUInt32

/-- In-process Assume-Guarantee DAG closure check returning human-readable
violation diagnostics (`[]` when closed). -/
@[export leanpoo_ffi_business_closure_diagnostics]
def exportBusinessClosureDiagnostics
    (nodes : List ContractNodeSpec) (dischargedPremises : List String) : List String :=
  (checkBusinessClosure nodes dischargedPremises).map fun (nodeId, msg) =>
    s!"{nodeId}: {msg}"

/-! ## 2. Exhaustive Call-Site Guard Scanner Over Host-Language Source Text -/

/-- In-process `callsiteMustGuard` scan over arbitrary host-language source text,
returning the count of unguarded call sites (`0` = all call sites guarded). -/
@[export leanpoo_ffi_business_callsite_violations]
def exportBusinessCallsiteViolations
    (callees guards : List String) (windowLines : UInt32)
    (sourceText : String) : UInt32 :=
  let spec : CallsiteGuardSpec :=
    { calleeTokens := callees
      guardTokens := guards
      windowLines := windowLines.toNat }
  (evalCallsiteGuardOnText spec sourceText).length.toUInt32

/-! ## 3. Counterexample Admission & Business Strategy Presets -/

/-- Fail-closed validation of a `leanpoo.counterexample.v1` JSON payload
(`1` = valid schema & kind, `0` = rejected). -/
@[export leanpoo_ffi_business_validate_counterexample_json]
def exportBusinessValidateCounterexampleJson (payload : String) : UInt8 :=
  match Lean.Json.parse payload with
  | .error _ => 0
  | .ok j =>
      match CounterexampleWitness.fromJson? j with
      | some _ => 1
      | none => 0

/-- Returns `1` iff the non-SMT preset profile locks `includeApalache = false`. -/
@[export leanpoo_ffi_business_quint_non_smt_locked]
def exportBusinessQuintNonSmtLocked : UInt8 :=
  if !strictNonSmtQuintProfile.includeApalache &&
     strictNonSmtQuintProfile.includeSim &&
     strictNonSmtQuintProfile.includeTlc then 1 else 0

/-- Business-layer convenience wrapper over `LeanPoo.Business.Strategy`
materializing `baseBusinessStrategyJson` with an optional Agent JSON overlay. -/
@[export leanpoo_ffi_business_materialize_strategy]
def exportBusinessMaterializeStrategy (overlayJson : String) : String :=
  exportQuintMaterializePolicy baseBusinessStrategyJson.compress overlayJson

/-- Legacy alias forwarding to universal `leanpoo_ffi_quint_emit`. -/
@[export leanpoo_ffi_business_emit_qnt]
def exportBusinessEmitQnt (spec : QntSpec) : String :=
  exportQuintEmit spec

/-- Export dynamic `LeanPoo.Challenge` JSON-prototype capabilities
(registered prototypes, hydrator slots, sealed stages, C4 default policy)
over the C11 string ABI. -/
@[export leanpoo_ffi_challenge_capabilities]
def exportChallengeCapabilities : String :=
  (LeanPoo.Challenge.capabilitiesJson).compress

/-- Validate and resolve a JSON prototype overlay against `defaultPipeline`
over the C11 string ABI, returning compact JSON `{"ok": true, ...}` or
`{"ok": false, "error": "..."}`. -/
@[export leanpoo_ffi_challenge_schedule_json]
def exportChallengeScheduleJson (overlayJson : String) : String :=
  match Lean.Json.parse overlayJson with
  | .error err =>
      (Lean.Json.mkObj [("ok", .bool false), ("error", .str s!"invalid JSON: {err}")]).compress
  | .ok j =>
      match LeanPoo.Challenge.applyJsonPrototypeChain LeanPoo.Challenge.defaultPipeline [j] with
      | .error err =>
          (Lean.Json.mkObj [("ok", .bool false), ("error", .str err)]).compress
      | .ok (pipe, merged) =>
          (Lean.Json.mkObj
            [ ("ok", .bool true),
              ("pipeline", .str pipe.name),
              ("budget", Lean.toJson pipe.budget),
              ("stages", .arr (pipe.stages.map fun s => Lean.Json.str s.name).toArray),
              ("resolvedConfig", merged) ]).compress

end LeanPoo.FFI
