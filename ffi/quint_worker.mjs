#!/usr/bin/env node
// SPDX-FileCopyrightText: 2026 tao3k team and Contributors
// SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
//
// Persistent Zero-CLI Quint Frontend & Simulator NDJSON Worker (`ffi/quint_worker.mjs`).
//
// Emits native nested JSON objects (`ir`, `itf`) serialized ONCE per frame via
// Quint's `json-bigint` + `replacer` — NEVER JSON-escaped inside strings — so
// `LeanPoo.Quint.Bridge` decodes directly into `Lean.Data.Json` / `FromJson`
// in a single pass.

import readline from "node:readline";
import {
  discoverQuintPackageDir,
  loadQuintRuntime,
  detectRustEvaluator,
  typecheckSource,
  simulateSource,
} from "./quint_bridge.mjs";

const rawStdoutWrite = process.stdout.write.bind(process.stdout);

function sendFrame(obj, rt = null) {
  const encoded = rt
    ? rt.JSONbig.stringify(obj, rt.replacer)
    : JSON.stringify(obj);
  rawStdoutWrite(`${encoded}\n`);
}

async function handleRequest(req) {
  const id = req?.id ?? 0;
  const op = req?.op ?? "";

  try {
    switch (op) {
      case "ping": {
        const pkgDir = discoverQuintPackageDir(req.quintPackageDir);
        const rt = loadQuintRuntime(pkgDir);
        const rust = detectRustEvaluator(pkgDir);
        return {
          rt,
          frame: {
            id,
            ok: true,
            op: "ping",
            runtime: typeof Bun !== "undefined" ? `bun-${Bun.version}` : `node-${process.version}`,
            quintPackageDir: pkgDir,
            rustEvaluatorAvailable: rust.available,
            rustEvaluatorVersion: rust.version,
          },
        };
      }
      case "typecheck": {
        const rt = loadQuintRuntime(req.quintPackageDir);
        const res = typecheckSource(req.source ?? "", {
          sourceName: req.sourceName ?? "mem.qnt",
          baseDir: req.baseDir ?? ".",
          quintPackageDir: req.quintPackageDir,
        });
        return {
          rt,
          frame: {
            id,
            ok: res.ok,
            op: "typecheck",
            stage: res.stage,
            modules: res.modules ?? [],
            ir: res.ir ?? null,
            errors: res.errors ?? [],
            elapsedMs: res.elapsedMs ?? 0,
          },
        };
      }
      case "simulate": {
        const rt = loadQuintRuntime(req.quintPackageDir);
        const res = await simulateSource(req.source ?? "", {
          sourceName: req.sourceName ?? "mem.qnt",
          baseDir: req.baseDir ?? ".",
          main: req.main ?? "",
          init: req.init ?? "init",
          step: req.step ?? "step",
          invariant: req.invariant ?? "true",
          maxSamples: req.maxSamples ?? 100,
          maxSteps: req.maxSteps ?? 10,
          seed: req.seed ?? 42,
          backend: req.backend ?? "ts",
          quintPackageDir: req.quintPackageDir,
        });
        return {
          rt,
          frame: {
            id,
            ok: res.ok,
            op: "simulate",
            stage: res.stage,
            main: res.main ?? "",
            backend: res.backend ?? "ts",
            status: res.status ?? "error",
            samples: res.samples ?? 0,
            ir: res.ir ?? null,
            itf: res.itf ?? null,
            errors: res.errors ?? [],
            elapsedMs: res.elapsedMs ?? 0,
          },
        };
      }
      case "shutdown": {
        return { rt: null, exit: true, frame: { id, ok: true, op: "shutdown" } };
      }
      default:
        return { rt: null, frame: { id, ok: false, op, error: `Unknown worker op: '${op}'` } };
    }
  } catch (err) {
    return {
      rt: null,
      frame: {
        id,
        ok: false,
        op,
        error: err instanceof Error ? err.message : String(err),
      },
    };
  }
}

const rl = readline.createInterface({
  input: process.stdin,
  crlfDelay: Infinity,
});

let queue = Promise.resolve();

rl.on("line", (line) => {
  const trimmed = line.trim();
  if (!trimmed) return;
  queue = queue.then(async () => {
    let req;
    try {
      req = JSON.parse(trimmed);
    } catch (err) {
      sendFrame({
        id: 0,
        ok: false,
        error: `Invalid NDJSON request: ${err instanceof Error ? err.message : String(err)}`,
      });
      return;
    }
    const { rt, exit, frame } = await handleRequest(req);
    sendFrame(frame, rt);
    if (exit) {
      rl.close();
      process.exit(0);
    }
  });
});

rl.on("close", () => {
  queue.then(() => process.exit(0));
});
