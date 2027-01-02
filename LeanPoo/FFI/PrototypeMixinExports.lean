-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Verification.PrototypeMixin

/-!
  # Zero-CLI C11 / JSON FFI Export for Declarative POO Mixin Composition
    (`LeanPoo.FFI.PrototypeMixinExports`)

  Exposes `leanpoo_ffi_mixin_compose_and_evaluate` so external reasoning engines
  (e.g. KONT), CI runners, and LLM orchestrators can compose 60-70% reusable
  domain base prototypes, declaratively evaluate optional POO mixins with
  functional slot checks, merge 30-40% project specializations under C4, and
  receive deterministic `MixinReasoningGuide` feedback on any gap.
-/

namespace LeanPoo.FFI

open Lean (Json)
open LeanPoo.Verification

private def pmErrJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def pmOkJson (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

private def pmOptJsonListE (req : Json) (k : String) : Except String (List Json) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr a) => .ok a.toList
  | .ok _ => .error s!"mixin.compose: field '{k}' must be JSON array"

private def pmOptStrListE (req : Json) (k : String) : Except String (List String) :=
  match req.getObjVal? k with
  | .error _ => .ok []
  | .ok v =>
      match Lean.fromJson? (α := List String) v with
      | .ok xs => .ok xs
      | .error e => .error s!"mixin.compose: field '{k}' must be string array: {e}"

@[export leanpoo_ffi_mixin_compose_and_evaluate_json]
def mixinComposeAndEvaluateJson (req : Json) : Json :=
  let parsed : Except String MixinCompositionVerdict := do
    let projectId ←
      match req.getObjValAs? String "projectId" with
      | .ok s => .ok s
      | .error e => .error s!"mixin.compose: missing 'projectId': {e}"
    let rawBases ← pmOptJsonListE req "baseCatalog"
    let baseCatalog ← rawBases.mapM fun bj => decodeBasePrototypeSpecE bj "mixin.compose.base"
    let rawMixins ← pmOptJsonListE req "mixinCatalog"
    let mixinCatalog ← rawMixins.mapM fun mj => decodeMixinSlotSpecE mj "mixin.compose.mixin"
    let selectedBases ← pmOptStrListE req "selectedBases"
    let observedTriggers ← pmOptStrListE req "observedTriggers"
    let verifiedTheorems ← pmOptStrListE req "verifiedTheorems"
    let decisions :=
      match req.getObjVal? "mixinDecisions" with
      | .ok j => j
      | .error _ => Json.mkObj []
    let specOverlay :=
      match req.getObjVal? "specialization" with
      | .ok j => j
      | .error _ => Json.mkObj []
    let ctx :=
      match req.getObjValAs? String "context" with
      | .ok s => s
      | .error _ => "mixin-compose-ffi"
    composeAndEvaluateMixinsE projectId baseCatalog mixinCatalog selectedBases
      observedTriggers verifiedTheorems decisions specOverlay ctx
  match parsed with
  | .error e => pmErrJson e
  | .ok v =>
      pmOkJson
        [ ("admitted", .bool v.admitted),
          ("verdict", v.toJson) ]

@[export leanpoo_ffi_mixin_compose_and_evaluate]
def exportMixinComposeAndEvaluate (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (pmErrJson e).compress
  | .ok req => (mixinComposeAndEvaluateJson req).compress

end LeanPoo.FFI
