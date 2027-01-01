/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Universal Zero-CLI Quint C11 FFI Round-Trip Tests
  (`Tests/FFIQuintRoundtrip.lean`).

  Strictly independent of `LeanPoo.Business`: verifies all universal Quint
  C11 FFI entrypoints exported by `LeanPoo.FFI.QuintExports` using native
  `Lean.Data.Json` (`json%`, `getObjValAs?`) rather than hand-escaped JSON strings.
-/

import Lean.Data.Json
import LeanPoo.FFI.QuintExports

namespace LeanPoo.Tests.FFIQuintRoundtrip

open Lean (Json)
open LeanPoo.FFI
open LeanPoo.Quint

-- 1. Generic auto-framed `.qnt` module emission
private def minimalQntSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addVars [{ name := "counter", ty := .int, init := .int 0 }]
    , QntSpec.addInvariants [{ name := "non_neg", expr := QntExpr.ge (.var "counter") (.int 0) }]
    ] (QntSpec.empty "generic_protocol_spec")

#guard ((exportQuintEmit minimalQntSpec).splitOn "module generic_protocol_spec").length > 1
#guard ((exportQuintEmit minimalQntSpec).splitOn "non_neg").length > 1

-- 2. Official Quint JSON IR feature extraction & frame-aware static effect audit
private def sampleIr : Json := json% {
  stage: "typechecking",
  errors: [],
  warnings: [],
  modules: [{
    id: 1,
    name: "protocol_cache",
    declarations: [
      { id: 2, kind: "var", name: "epoch", typeAnnotation: { kind: "int" } },
      { id: 3, kind: "var", name: "lockHeld", typeAnnotation: { kind: "bool" } },
      {
        id: 10, kind: "def", name: "unsafeBump", qualifier: "action",
        expr: {
          id: 11, kind: "app", opcode: "actionAll",
          args: [
            {
              id: 12, kind: "app", opcode: "assign",
              args: [
                { id: 13, kind: "name", name: "epoch" },
                { id: 14, kind: "app", opcode: "imul", args: [{ id: 15, kind: "name", name: "epoch" }, { id: 16, kind: "int", value: 2 }] }
              ]
            },
            { id: 17, kind: "app", opcode: "assign", args: [{ id: 18, kind: "name", name: "lockHeld" }, { id: 19, kind: "name", name: "lockHeld" }] }
          ]
        }
      },
      {
        id: 20, kind: "def", name: "invEpoch", qualifier: "val",
        expr: { id: 21, kind: "app", opcode: "ige", args: [{ id: 22, kind: "name", name: "epoch" }, { id: 23, kind: "int", value: 0 }] }
      }
    ]
  }],
  effects: {}
}

private def sampleAuditPolicy : Json := json% {
  sensitiveGuards: { epoch: ["lockHeld"] },
  requireInvariantCoverage: true
}

private def featRes : Json := quintExtractFeaturesJson sampleIr "protocol_cache"
private def auditRes : Json := quintAuditIrJson sampleIr sampleAuditPolicy "protocol_cache"

#guard (featRes.getObjValAs? Bool "ok").toOption == some true
#guard ((featRes.getObjVal? "features" >>= fun f => f.getObjValAs? Bool "hasNonlinearArith")).toOption == some true
#guard (auditRes.getObjValAs? Bool "ok").toOption == some true
#guard (auditRes.getObjValAs? Nat "findingCount").toOption == some 1
#guard ((quintAuditIrJson sampleIr .null "missing_mod").getObjValAs? Bool "ok").toOption == some false

-- Thin UTF-8 boundary adapter roundtrip parity with pure `Lean.Json` core
#guard (Json.parse (exportQuintAuditIr sampleIr.compress sampleAuditPolicy.compress "protocol_cache")).toOption == some auditRes

-- 3. Universal C3/C4 JSON-POO QuintSuitePolicy materialization + fail-closed rails
private def baseGenericPolicy : Json := json% {
  defaultProfile: "base-sim",
  noisePolicy: "strict",
  scanRoots: [],
  profiles: {
    "base-sim": {
      "$sealed": ["includeSim"],
      "$min": { maxSteps: 4 },
      includeTest: true,
      includeSim: true,
      includeTlc: false,
      includeApalache: false,
      includeMutants: true,
      simSamples: 500,
      simSteps: 16,
      mutantSimSamples: 200,
      mutantSimSteps: 16,
      maxSteps: 8,
      mutantBackend: "sim"
    }
  },
  rules: []
}

private def validOverlay : Json := json% {
  defaultProfile: "custom-bmc",
  profiles: {
    "custom-bmc": {
      "extends": "base-sim",
      includeTlc: true,
      includeApalache: true,
      maxSteps: 14
    }
  }
}

private def sealedBypassOverlay : Json := json% {
  profiles: {
    "base-sim": { includeSim: false }
  }
}

private def polOkRes : Json := quintMaterializePolicyJson baseGenericPolicy (some validOverlay)
private def polBadRes : Json := quintMaterializePolicyJson baseGenericPolicy (some sealedBypassOverlay)

#guard (polOkRes.getObjValAs? Bool "ok").toOption == some true
#guard (polOkRes.getObjValAs? String "defaultProfile").toOption == some "custom-bmc"
#guard (polBadRes.getObjValAs? Bool "ok").toOption == some false
#guard (Json.parse (exportQuintMaterializePolicy baseGenericPolicy.compress validOverlay.compress)).toOption == some polOkRes

-- 4. Universal ITF counterexample parsing & state diff extraction
private def sampleItf : Json := json% {
  "#meta": { format: "ITF", status: "violation", source: "protocol_cache.qnt" },
  vars: ["epoch", "lockHeld"],
  states: [
    { "#meta": { index: 0 }, epoch: { "#bigint": "1" }, lockHeld: false },
    { "#meta": { index: 1 }, epoch: { "#bigint": "-1" }, lockHeld: false }
  ]
}

private def itfRes : Json := quintParseItfJson sampleItf "invEpoch" "tlc"

#guard (itfRes.getObjValAs? Bool "ok").toOption == some true
#guard (itfRes.getObjValAs? Bool "isViolation").toOption == some true
#guard (itfRes.getObjValAs? Nat "stateCount").toOption == some 2
#guard ((itfRes.getObjVal? "counterexample" >>= fun c => c.getObjValAs? String "schema")).toOption == some "leanpoo.counterexample.v1"
#guard ((Json.parse (exportQuintParseItf "not-json" "invEpoch" "sim") >>= fun j => j.getObjValAs? Bool "ok")).toOption == some false

end LeanPoo.Tests.FFIQuintRoundtrip
