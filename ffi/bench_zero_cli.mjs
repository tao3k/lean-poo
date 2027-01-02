#!/usr/bin/env bun
// SPDX-FileCopyrightText: 2026 tao3k team and Contributors
// SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
//
// Empirical Benchmark: Traditional `quint` CLI vs Universal Zero-CLI
// In-Process (`@informalsystems/quint` + `libLeanPooCAbi` via `bun:ffi`) Bridge.
//
// Exercises BOTH general protocol/systems state machines AND business/financial
// specs so we measure real wall-clock latency across all verification domains.

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { execFileSync } from "node:child_process";
import {
  openLeanPooFfi,
  analyzeAndVerifyInProcess,
  loadQuintRuntime,
} from "./quint_bridge.mjs";

const SPECS = [
  {
    name: "ProtocolLockOrder",
    domain: "protocol/concurrency",
    main: "ProtocolLockOrder",
    invariant: "invSafe",
    auditPolicy: {
      sensitiveGuards: { holderA: ["lockMask"], holderB: ["lockMask"] },
      requireInvariantCoverage: true,
    },
    source: [
      "module ProtocolLockOrder {",
      "  var lockMask: int",
      "  var holderA: int",
      "  var holderB: int",
      "  var deadlocked: bool",
      "  action init = all { lockMask' = 0, holderA' = 0, holderB' = 0, deadlocked' = false }",
      "  action acquireA = all { lockMask == 0, lockMask' = 1, holderA' = 1, holderB' = holderB, deadlocked' = deadlocked }",
      "  action acquireBWrongOrder = all { lockMask == 1, lockMask' = 3, holderA' = holderA, holderB' = 1, deadlocked' = true }",
      "  action releaseAll = all { lockMask' = 0, holderA' = 0, holderB' = 0, deadlocked' = false }",
      "  action step = any { acquireA, acquireBWrongOrder, releaseAll }",
      "  val invSafe = not(deadlocked)",
      "}",
    ].join("\n"),
  },
  {
    name: "KernelCapLifecycle",
    domain: "linux-kernel/security",
    main: "KernelCapLifecycle",
    invariant: "invNoPrivEsc",
    auditPolicy: {
      sensitiveGuards: { privEscalated: ["credUid"], refcount: ["fdAlive"] },
      boundaryRules: { drop_: ["privEscalated"] },
      requireInvariantCoverage: true,
    },
    source: [
      "module KernelCapLifecycle {",
      "  var credUid: int",
      "  var fdAlive: bool",
      "  var refcount: int",
      "  var privEscalated: bool",
      "  action init = all { credUid' = 0, fdAlive' = true, refcount' = 1, privEscalated' = false }",
      "  action drop_privs = all { credUid == 0, credUid' = 1000, fdAlive' = fdAlive, refcount' = refcount, privEscalated' = privEscalated }",
      "  action stale_fd_write = all { fdAlive, credUid' = credUid, fdAlive' = fdAlive, refcount' = refcount, privEscalated' = (credUid != 0) }",
      "  action step = any { drop_privs, stale_fd_write }",
      "  val invNoPrivEsc = not(privEscalated)",
      "}",
    ].join("\n"),
  },
  {
    name: "NonlinearFeeSplit",
    domain: "finance/clearing",
    main: "NonlinearFeeSplit",
    invariant: "invNoFeeArbitrage",
    auditPolicy: {
      sensitiveGuards: { ledgerTotal: ["feeBps"] },
      requireInvariantCoverage: true,
    },
    source: [
      "module NonlinearFeeSplit {",
      "  var feeBps: int",
      "  var ledgerTotal: int",
      "  var arbProfit: int",
      "  action init = all { feeBps' = 30, ledgerTotal' = 10000, arbProfit' = 0 }",
      "  action split_order = all {",
      "    feeBps' = feeBps,",
      "    ledgerTotal' = ledgerTotal - 1,",
      "    arbProfit' = arbProfit + ((100 * feeBps) / 10000) - 2 * ((50 * feeBps) / 10000) + 1",
      "  }",
      "  action step = split_order",
      "  val invNoFeeArbitrage = arbProfit == 0 and ledgerTotal >= 0",
      "}",
    ].join("\n"),
  },
];

function benchCli(spec, tmpDir) {
  const qntPath = path.join(tmpDir, `${spec.name}.qnt`);
  const irPath = path.join(tmpDir, `${spec.name}.ir.json`);
  const itfPath = path.join(tmpDir, `${spec.name}.itf.json`);
  fs.writeFileSync(qntPath, spec.source, "utf8");

  const t0 = performance.now();
  execFileSync("quint", ["typecheck", `--out=${irPath}`, qntPath], { stdio: "pipe" });
  const t1 = performance.now();
  let violated = false;
  try {
    execFileSync(
      "quint",
      [
        "run",
        `--main=${spec.main}`,
        `--invariant=${spec.invariant}`,
        "--max-samples=200",
        "--max-steps=10",
        "--seed=42",
        `--out-itf=${itfPath}`,
        qntPath,
      ],
      { stdio: "pipe" }
    );
  } catch (err) {
    // quint run exits non-zero on invariant violation (expected for counterexample specs).
    violated = fs.existsSync(itfPath);
    if (!violated) throw err;
  }
  const t2 = performance.now();
  const irJson = fs.readFileSync(irPath, "utf8");
  const itfJson = fs.existsSync(itfPath) ? fs.readFileSync(itfPath, "utf8") : "";
  return {
    cliTypecheckMs: +(t1 - t0).toFixed(2),
    cliRunMs: +(t2 - t1).toFixed(2),
    cliTotalMs: +(t2 - t0).toFixed(2),
    irBytes: irJson.length,
    itfBytes: itfJson.length,
    violated,
  };
}

async function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "leanpoo-quint-bench-"));
  const ffi = await openLeanPooFfi();
  try {
    // Pre-warm Quint module cache once (amortized across all specs in session).
    const tBoot0 = performance.now();
    loadQuintRuntime();
    const bootMs = +(performance.now() - tBoot0).toFixed(2);

    const rows = [];
    let cliSum = 0;
    let inprocTsSum = 0;
    let inprocRustSum = 0;

    for (const spec of SPECS) {
      const cli = benchCli(spec, tmpDir);
      // Run once warm to measure steady-state per-spec Zero-CLI cost.
      const tsRes = await analyzeAndVerifyInProcess(ffi, spec.source, {
        sourceName: `${spec.name}.qnt`,
        main: spec.main,
        invariant: spec.invariant,
        maxSamples: 200,
        maxSteps: 10,
        seed: 42,
        backend: "ts",
        auditPolicy: spec.auditPolicy,
      });
      const rustRes = await analyzeAndVerifyInProcess(ffi, spec.source, {
        sourceName: `${spec.name}.qnt`,
        main: spec.main,
        invariant: spec.invariant,
        maxSamples: 200,
        maxSteps: 10,
        seed: 42,
        backend: "rust",
        auditPolicy: spec.auditPolicy,
      });

      cliSum += cli.cliTotalMs;
      inprocTsSum += tsRes.timingsMs.total;
      inprocRustSum += rustRes.timingsMs.total;

      rows.push({
        spec: spec.name,
        domain: spec.domain,
        cliTotalMs: cli.cliTotalMs,
        zeroCliTsMs: tsRes.timingsMs.total,
        zeroCliRustMs: rustRes.timingsMs.total,
        ffiAuditMs: tsRes.timingsMs.leanFfiAuditIr,
        ffiItfMs: tsRes.timingsMs.leanFfiParseItf,
        speedupTs: `${(cli.cliTotalMs / tsRes.timingsMs.total).toFixed(1)}x`,
        speedupRust: `${(cli.cliTotalMs / rustRes.timingsMs.total).toFixed(1)}x`,
        findings: tsRes.audit.findingCount,
        simStatus: tsRes.simStatus,
        itfStates: tsRes.itf?.stateCount ?? 0,
        itfDiffs: tsRes.itf?.stepDiffs?.length ?? 0,
        cxValid: tsRes.itf ? ffi.validateCounterexample(tsRes.itf.counterexample) : false,
      });
    }

    console.log(
      JSON.stringify(
        {
          abiVersion: ffi.abiVersion(),
          quintRuntimeLoadOnceMs: bootMs,
          totals: {
            cliTotalMs: +cliSum.toFixed(2),
            zeroCliTsTotalMs: +inprocTsSum.toFixed(2),
            zeroCliRustTotalMs: +inprocRustSum.toFixed(2),
            aggregateSpeedupTs: `${(cliSum / inprocTsSum).toFixed(1)}x`,
            aggregateSpeedupRust: `${(cliSum / inprocRustSum).toFixed(1)}x`,
          },
          specs: rows,
        },
        null,
        2
      )
    );
  } finally {
    ffi.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
