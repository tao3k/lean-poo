-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.SpecSoundness

/-!
  # Zero-CLI C11 / JSON FFI Export for Specification Soundness & Non-Vacuity
    (`LeanPoo.FFI.SpecSoundnessExports`)

  Exposes `leanpoo_ffi_spec_evaluate_soundness` so external verification
  harnesses, CI controllers, and reasoning engines can validate non-vacuity,
  mutant-discrimination, and host-parity claims directly against Lean's
  C4-sealed `baseSpecSoundnessPrototype`.
-/

namespace LeanPoo.FFI

open Lean (Json)
open LeanPoo.Verification

private def ssErrJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def ssOkJson (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

private def ssOptJsonListE (req : Json) (k : String) : Except String (List Json) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr a) => .ok a.toList
  | .ok _ => .error s!"spec.evaluate_soundness: field '{k}' must be JSON array"

@[export leanpoo_ffi_spec_evaluate_soundness_json]
def specEvaluateSoundnessJson (req : Json) : Json :=
  let parsed : Except String SpecSoundnessVerdict := do
    let extensions ← ssOptJsonListE req "extensions"
    let claim ←
      match req.getObjVal? "claim" with
      | .ok j => .ok j
      | .error _ => .error "spec.evaluate_soundness: missing required 'claim' object"
    let ctx :=
      match req.getObjValAs? String "context" with
      | .ok s => s
      | .error _ => "spec-soundness-ffi"
    evaluateSpecSoundnessE extensions claim ctx
  match parsed with
  | .error e => ssErrJson e
  | .ok v =>
      ssOkJson
        [ ("admitted", .bool v.isAdmitted),
          ("verdict", v.toJson) ]

@[export leanpoo_ffi_spec_evaluate_soundness]
def exportSpecEvaluateSoundness (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (ssErrJson e).compress
  | .ok req => (specEvaluateSoundnessJson req).compress

end LeanPoo.FFI
