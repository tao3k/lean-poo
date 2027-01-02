-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.CapabilityGate

/-!
  # Zero-CLI C11 / JSON FFI Export for Declarative Capability Gates
    (`LeanPoo.FFI.CapabilityGateExports`)

  Exposes `leanpoo_ffi_capability_evaluate_gate` so external reasoning engines
  (e.g. KONT), CI controllers, and Bun/Rust/Python harnesses can evaluate
  Layer-2 JSON prototype extensions and per-target capability decisions directly
  against Lean's C4-sealed `baseCapabilityGatePrototype`, receiving structured
  verdicts and deterministic usage guides on any omitted, escaped, or unmet
  hard constraint.
-/

namespace LeanPoo.FFI

open Lean (Json)
open LeanPoo.Verification

private def cgErrJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def cgOkJson (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

private def cgOptJsonListE (req : Json) (k : String) : Except String (List Json) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr a) => .ok a.toList
  | .ok _ => .error s!"capability.evaluate_gate: field '{k}' must be JSON array"

private def cgOptStrListE (req : Json) (k : String) : Except String (List String) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"capability.evaluate_gate: field '{k}' must be string array: {e}"

@[export leanpoo_ffi_capability_evaluate_gate_json]
def capabilityEvaluateGateJson (req : Json) : Json :=
  let parsed : Except String GateVerdict := do
    let extensions ← cgOptJsonListE req "extensions"
    let observedTriggers ← cgOptStrListE req "observedTriggers"
    let verifiedTheorems ← cgOptStrListE req "verifiedTheorems"
    let decisions :=
      match req.getObjVal? "decisions" with
      | .ok j => j
      | .error _ => Json.mkObj []
    let ctx :=
      match req.getObjValAs? String "context" with
      | .ok s => s
      | .error _ => "capability-gate-ffi"
    evaluateCapabilityGateE extensions observedTriggers verifiedTheorems decisions ctx
  match parsed with
  | .error e => cgErrJson e
  | .ok gv =>
      cgOkJson
        [ ("admitted", .bool gv.admitted),
          ("verdict", gv.toJson) ]

@[export leanpoo_ffi_capability_evaluate_gate]
def exportCapabilityEvaluateGate (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (cgErrJson e).compress
  | .ok req => (capabilityEvaluateGateJson req).compress

end LeanPoo.FFI
