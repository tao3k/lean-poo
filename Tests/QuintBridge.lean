/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Hermetic `Lean.Data.Json` tests for `LeanPoo.Quint.Bridge` and
  `LeanPoo.FFI.QuintExports` (`json%`, `ToJson`/`FromJson`, single-pass IR/ITF
  decoding, and single-action `step` audit fallback).
-/

import Lean.Data.Json
import LeanPoo.Quint.Bridge
import LeanPoo.FFI.QuintExports

open Lean (Json)
open LeanPoo.Quint.Bridge
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Itf
open LeanPoo.FFI

namespace Tests.QuintBridge

#guard BridgeSimBackend.ofString? BridgeSimBackend.ts.asString == some .ts
#guard BridgeSimBackend.ofString? BridgeSimBackend.rust.asString == some .rust
#guard BridgeSimBackend.ofString? "smt" == none

-- 1. Ping response decoded directly from `Lean.Json` (`json%`)
private def samplePingOk : Json := json% {
  id: 1,
  ok: true,
  op: "ping",
  runtime: "bun-1.3.11",
  quintPackageDir: "/pkg/quint"
}

private def samplePingErr : Json := json% {
  id: 1,
  ok: false,
  error: "missing quint"
}

#guard match decodePingResponseJsonE samplePingOk with
  | .ok ("bun-1.3.11", "/pkg/quint") => true
  | _ => false

#guard match decodePingResponseJsonE samplePingErr with
  | .error "missing quint" => true
  | _ => false

-- 2. Native nested `Lean.Json` IR (zero escaped JSON-in-String)
private def stepOnlyIr : Json := json% {
  stage: "typechecking",
  modules: [{
    id: 1,
    name: "Counter",
    declarations: [
      { kind: "var", id: 2, name: "x", typeAnnotation: { id: 3, kind: "int" } },
      { kind: "var", id: 4, name: "active", typeAnnotation: { id: 5, kind: "bool" } },
      {
        kind: "def", id: 6, name: "init", qualifier: "action",
        expr: {
          id: 7, kind: "app", opcode: "actionAll",
          args: [
            { id: 8, kind: "app", opcode: "assign", args: [{ id: 9, kind: "name", name: "x" }, { id: 10, kind: "int", value: 0 }] },
            { id: 11, kind: "app", opcode: "assign", args: [{ id: 12, kind: "name", name: "active" }, { id: 13, kind: "bool", value: true }] }
          ]
        }
      },
      {
        kind: "def", id: 14, name: "step", qualifier: "action",
        expr: {
          id: 15, kind: "app", opcode: "actionAll",
          args: [
            {
              id: 16, kind: "app", opcode: "assign",
              args: [
                { id: 17, kind: "name", name: "x" },
                { id: 18, kind: "app", opcode: "iadd", args: [{ id: 19, kind: "name", name: "x" }, { id: 20, kind: "int", value: 1 }] }
              ]
            },
            { id: 21, kind: "app", opcode: "assign", args: [{ id: 22, kind: "name", name: "active" }, { id: 23, kind: "name", name: "active" }] }
          ]
        }
      },
      {
        kind: "def", id: 24, name: "inv", qualifier: "val",
        expr: { id: 25, kind: "app", opcode: "ilt", args: [{ id: 26, kind: "name", name: "x" }, { id: 27, kind: "int", value: 3 }] }
      }
    ]
  }],
  types: {},
  effects: {}
}

private def sampleTypecheckResp : Json := json% {
  id: 2,
  ok: true,
  op: "typecheck",
  modules: ["Counter"],
  ir: $(stepOnlyIr),
  elapsedMs: 7
}

#guard match decodeTypecheckResponseJsonE sampleTypecheckResp with
  | .ok res =>
      match res.doc.modules.head? with
      | some m =>
          let feat := extractIrFeatures m
          let pol : IrAuditPolicy := { sensitiveGuards := [("x", ["active"])], requireInvariantCoverage := true }
          let findings := auditIrModule pol m
          res.modules == ["Counter"] &&
          feat.actionCount == 1 &&
          findings.contains (.uncheckedSensitiveMutation "step" "x" ["active"])
      | none => false
  | .error _ => false

-- 3. Native nested `Lean.Json` ITF inside simulate response (single-pass decode)
private def sampleItf : Json := json% {
  "#meta": { status: "violation" },
  vars: ["x"],
  states: [
    { "#meta": { index: 0 }, x: { "#bigint": "0" } },
    { "#meta": { index: 1 }, x: { "#bigint": "3" } }
  ]
}

private def sampleSimResp : Json := json% {
  id: 3,
  ok: true,
  op: "simulate",
  main: "Counter",
  backend: "ts",
  status: "violation",
  samples: 1,
  ir: $(stepOnlyIr),
  itf: $(sampleItf),
  elapsedMs: 9
}

#guard match decodeSimulateResponseJsonE sampleSimResp with
  | .ok sim =>
      sim.main == "Counter" &&
      sim.backend == .ts &&
      sim.status == "violation" &&
      match sim.trace? with
      | some tr => tr.isViolation && tr.stateDiffs.length == 1
      | none => false
  | .error _ => false

-- 4. Pure `Lean.Data.Json` FFI core entrypoints (`quintAuditIrJson` & `quintParseItfJson`)
private def sampleAuditPolicy : Json := json% {
  sensitiveGuards: { x: ["active"] },
  requireInvariantCoverage: true
}

#guard ((quintAuditIrJson stepOnlyIr sampleAuditPolicy "Counter").getObjValAs? Nat "findingCount").toOption == some 1
#guard ((quintParseItfJson sampleItf "inv" "quint-ts-bridge").getObjValAs? Bool "isViolation").toOption == some true

-- 5. Request encoder & `BridgeAuditReport` `ToJson` checks
#guard ((encodeSimulateRequest 7 { source := "module M {}", main := "M", backend := .rust }).getObjValAs? String "backend").toOption == some "rust"
#guard ((encodeTypecheckRequest 4 "module M {}" "M.qnt" ".").getObjValAs? String "op").toOption == some "typecheck"

private def sampleAuditReport : BridgeAuditReport :=
  { moduleName := "Counter"
    features :=
      { moduleName := "Counter", varCount := 2, actionCount := 1,
        invariantCount := 1, hasNondet := false, hasNonlinearArith := false,
        hasQuantifiers := false, hasMapOrSetVars := false,
        maxActionMutations := 2 }
    findings := [.uncheckedSensitiveMutation "step" "x" ["active"]]
    simStatus := "violation"
    samples := 1
    trace? := none
    stepDiffs := []
    witness? := none
    elapsedMs := 9.0 }

#guard ((Lean.toJson sampleAuditReport).getObjValAs? Nat "findingCount").toOption == some 1
#guard ((Lean.toJson sampleAuditReport).getObjValAs? String "simStatus").toOption == some "violation"

end Tests.QuintBridge
