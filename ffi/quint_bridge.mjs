// SPDX-FileCopyrightText: 2026 tao3k team and Contributors
// SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
//
// Universal Zero-CLI In-Process Quint <-> libLeanPoo Bridge (`ffi/quint_bridge.mjs`).
//
// Runs `@informalsystems/quint` (parse, type/effect analysis, in-memory TS
// simulation, or direct Rust `quint_evaluator` stdin simulation) directly in
// process — eliminating ~350-500ms Node+antlr4ts CLI cold boot per invocation —
// and, when running under Bun, calls `libLeanPooCAbi` directly via `bun:ffi`
// with ZERO subprocesses and ZERO temporary files.

import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";
import { execFileSync } from "node:child_process";

const require = createRequire(import.meta.url);

let cachedQuint = null;
const TYPECHECK_CACHE_LIMIT = 64;
const typecheckCache = new Map();

/**
 * Dynamically discover the installed `@informalsystems/quint` package root.
 * Checks `QUINT_PACKAGE_DIR`, local `node_modules`, and the resolved `quint`
 * binary on `PATH` (zero hardcoded installation paths).
 */
export function discoverQuintPackageDir(explicitDir) {
  const candidates = [];
  if (explicitDir) candidates.push(explicitDir);
  if (process.env.QUINT_PACKAGE_DIR) candidates.push(process.env.QUINT_PACKAGE_DIR);

  // Prefer explicit path / env var / installed `quint` binary on PATH first.
  // Avoid bare `require.resolve("@informalsystems/quint/...")` because Bun's
  // auto-installer intercepts unresolved bare specifiers and downloads from npm.
  try {
    const quintBin = execFileSync("which", ["quint"], { encoding: "utf8" }).trim();
    if (quintBin) {
      const realBin = fs.realpathSync(quintBin);
      candidates.push(path.resolve(path.dirname(realBin), "..", ".."));
      candidates.push(path.resolve(path.dirname(realBin), ".."));
    }
  } catch {
    // `quint` not on PATH.
  }

  const localNm = path.resolve(process.cwd(), "node_modules", "@informalsystems", "quint");
  if (fs.existsSync(localNm)) {
    candidates.push(localNm);
  }

  for (const dir of candidates) {
    if (!dir) continue;
    const indexJs = path.join(dir, "dist", "src", "index.js");
    if (fs.existsSync(indexJs)) {
      return dir;
    }
  }
  throw new Error(
    "Unable to locate `@informalsystems/quint`. Set QUINT_PACKAGE_DIR or install `quint` on PATH."
  );
}

/**
 * Load and cache Quint's internal JS modules once per process.
 */
export function loadQuintRuntime(explicitDir) {
  if (cachedQuint && (!explicitDir || cachedQuint.packageDir === explicitDir)) {
    return cachedQuint;
  }
  const packageDir = discoverQuintPackageDir(explicitDir);
  const srcDir = path.join(packageDir, "dist", "src");
  const pkgRequire = createRequire(path.join(packageDir, "package.json"));

  const index = require(path.join(srcDir, "index.js"));
  const { Evaluator } = require(path.join(srcDir, "runtime", "impl", "evaluator.js"));
  const { CommandWrapper } = require(path.join(srcDir, "rust", "commandWrapper.js"));
  const { QUINT_EVALUATOR_VERSION } = require(path.join(srcDir, "rust", "binaryManager.js"));
  const { rustEvaluatorDir } = require(path.join(srcDir, "config.js"));
  const { newTraceRecorder } = require(path.join(srcDir, "runtime", "trace.js"));
  const { newRng } = require(path.join(srcDir, "rng.js"));
  const { toItf } = require(path.join(srcDir, "itf.js"));
  const { toExpr, addItfHeader } = require(path.join(srcDir, "cliHelpers.js"));
  const { replacer } = require(path.join(srcDir, "jsonHelper.js"));
  const JSONbig = pkgRequire("json-bigint");

  cachedQuint = {
    packageDir,
    index,
    Evaluator,
    CommandWrapper,
    QUINT_EVALUATOR_VERSION,
    rustEvaluatorDir,
    newTraceRecorder,
    newRng,
    toItf,
    toExpr,
    addItfHeader,
    replacer,
    JSONbig,
  };
  return cachedQuint;
}

/**
 * Pure local filesystem probe for Quint's native Rust `quint_evaluator` binary
 * (never triggers network downloads).
 */
export function detectRustEvaluator(explicitDir) {
  const rt = loadQuintRuntime(explicitDir);
  const version = rt.QUINT_EVALUATOR_VERSION ?? "unknown";
  const exeName = process.platform === "win32" ? "quint_evaluator.exe" : "quint_evaluator";
  const dir = rt.rustEvaluatorDir(version);
  const exePath = path.join(dir, exeName);
  return {
    available: fs.existsSync(exePath),
    version,
    path: exePath,
  };
}

/**
 * Silence `cli-progress` writes during in-memory TS simulation so NDJSON
 * workers and programmatic callers never receive progress-bar escape codes.
 */
function withSilencedProgress(fn) {
  const origStderrWrite = process.stderr.write.bind(process.stderr);
  const origStdoutWrite = process.stdout.write.bind(process.stdout);
  process.stderr.write = (chunk, ...rest) => {
    const text = typeof chunk === "string" ? chunk : chunk?.toString?.("utf8") ?? "";
    if (text.includes("Running... [") || text.includes("samples/s")) {
      return true;
    }
    return origStderrWrite(chunk, ...rest);
  };
  process.stdout.write = (chunk, ...rest) => {
    const text = typeof chunk === "string" ? chunk : chunk?.toString?.("utf8") ?? "";
    if (text.includes("Running... [") || text.includes("samples/s")) {
      return true;
    }
    return origStdoutWrite(chunk, ...rest);
  };
  try {
    return fn();
  } finally {
    process.stderr.write = origStderrWrite;
    process.stdout.write = origStdoutWrite;
  }
}

function formatQuintErrors(errs) {
  return (errs ?? []).map((e) => ({
    code: e?.code ?? "QNT_ERR",
    message: e?.message ?? String(e),
  }));
}

/**
 * Parse + typecheck + effect-check Quint source completely in memory (0 CLI),
 * memoized by content SHA-256 so multi-action / multi-mutant runs over the same
 * `.qnt` specification pay ANTLR4 parsing, type/effect analysis, and IR
 * serialization only once per unique source.
 */
export function typecheckSource(source, options = {}) {
  const rt = loadQuintRuntime(options.quintPackageDir);
  const sourceName = options.sourceName ?? "mem.qnt";
  const baseDir = options.baseDir ?? ".";
  const cacheKey = `${rt.packageDir}\0${baseDir}\0${sourceName}\0${crypto
    .createHash("sha256")
    .update(source)
    .digest("hex")}`;

  if (options.useCache !== false && typecheckCache.has(cacheKey)) {
    const cached = typecheckCache.get(cacheKey);
    // Refresh LRU order.
    typecheckCache.delete(cacheKey);
    typecheckCache.set(cacheKey, cached);
    return { ...cached, elapsedMs: 0, cacheHit: true };
  }

  const t0 = performance.now();

  const idGen = rt.index.newIdGenerator();
  const resolver = rt.index.fileSourceResolver();
  const mainPath = resolver.lookupPath(baseDir, sourceName);
  const parsed = rt.index.parse(idGen, sourceName, mainPath, source);

  if (parsed.errors && parsed.errors.length > 0) {
    return {
      ok: false,
      stage: "parsing",
      errors: formatQuintErrors(parsed.errors),
      elapsedMs: +(performance.now() - t0).toFixed(3),
    };
  }

  const [typeErrs, analysis] = rt.index.analyzeModules(parsed.table, parsed.modules);
  if (typeErrs && typeErrs.length > 0) {
    return {
      ok: false,
      stage: "typechecking",
      errors: formatQuintErrors(typeErrs),
      elapsedMs: +(performance.now() - t0).toFixed(3),
    };
  }

  const ir = {
    stage: "typechecking",
    modules: parsed.modules,
    types: analysis.types,
    effects: analysis.effects,
    errors: [],
  };

  const result = {
    ok: true,
    stage: "typechecking",
    modules: parsed.modules.map((m) => m.name),
    ir,
    irJson: rt.JSONbig.stringify(ir, rt.replacer),
    elapsedMs: +(performance.now() - t0).toFixed(3),
    _internal: { parsed, analysis, idGen, sourceName, source },
  };
  if (options.useCache !== false) {
    if (typecheckCache.size >= TYPECHECK_CACHE_LIMIT) {
      const oldestKey = typecheckCache.keys().next().value;
      if (oldestKey !== undefined) typecheckCache.delete(oldestKey);
    }
    typecheckCache.set(cacheKey, result);
  }
  return result;
}

/**
 * Parse, typecheck, and simulate a Quint specification in memory (TS backend)
 * or via Quint's native Rust evaluator stdin protocol (`backend: "rust"`),
 * capturing the official ITF trace JSON directly without spawning `quint` CLI.
 */
export async function simulateSource(source, options = {}) {
  const rt = loadQuintRuntime(options.quintPackageDir);
  const t0 = performance.now();

  const tc = typecheckSource(source, options);
  if (!tc.ok) {
    return tc;
  }

  const { parsed, analysis, idGen, sourceName } = tc._internal;
  const mainName =
    options.main && options.main.length > 0
      ? options.main
      : parsed.modules[parsed.modules.length - 1]?.name ?? "";
  if (!mainName) {
    return {
      ok: false,
      stage: "running",
      errors: [{ code: "QNT405", message: "No module found in Quint source" }],
      elapsedMs: +(performance.now() - t0).toFixed(3),
    };
  }

  const initName = options.init ?? "init";
  const stepName = options.step ?? "step";
  const invName = options.invariant ?? "true";
  const maxSamples = Number(options.maxSamples ?? 100);
  const maxSteps = Number(options.maxSteps ?? 10);
  const seed = options.seed !== undefined && options.seed !== null ? BigInt(options.seed) : 42n;
  const backend = options.backend ?? "ts";

  const stage = {
    ...parsed,
    ...analysis,
    idGen,
    args: { main: mainName },
    path: sourceName,
    sourceCode: new Map([[sourceName, source]]),
  };

  const initRes = rt.toExpr(stage, initName, { kind: "action", flag: "init" });
  const stepRes = rt.toExpr(stage, stepName, { kind: "action", flag: "step" });
  const invRes = rt.toExpr(stage, invName);
  for (const [label, res] of [
    ["init", initRes],
    ["step", stepRes],
    ["invariant", invRes],
  ]) {
    if (res.isLeft()) {
      return {
        ok: false,
        stage: "running",
        errors: formatQuintErrors(res.value).map((e) => ({
          ...e,
          message: `${label}: ${e.message}`,
        })),
        elapsedMs: +(performance.now() - t0).toFixed(3),
      };
    }
  }

  let capturedItf = null;
  const onTrace = (_idx, status, vars, states) => {
    const itfRes = rt.toItf(vars, states, true);
    if (itfRes.isRight()) {
      capturedItf = rt.addItfHeader(sourceName, status, itfRes.value);
    }
  };

  let outcome;
  if (backend === "rust") {
    const cw = new rt.CommandWrapper(0);
    outcome = await withSilencedProgress(() =>
      cw.simulate(
        {
          modules: [],
          table: parsed.table,
          main: mainName,
          init: initRes.value,
          step: stepRes.value,
          invariants: [invRes.value],
          witnesses: [],
        },
        sourceName,
        maxSamples,
        maxSteps,
        1,
        1,
        seed,
        true,
        onTrace
      )
    );
  } else {
    const rng = rt.newRng(seed);
    const recorder = rt.newTraceRecorder(0, rng, 1);
    const ev = new rt.Evaluator(parsed.table, recorder, rng, true);
    outcome = withSilencedProgress(() =>
      ev.simulate(
        initRes.value,
        stepRes.value,
        invRes.value,
        [],
        maxSamples,
        maxSteps,
        1,
        onTrace
      )
    );
  }

  const itfJson = capturedItf ? rt.JSONbig.stringify(capturedItf) : "";
  return {
    ok: outcome.status !== "error",
    stage: "running",
    main: mainName,
    backend,
    status: outcome.status,
    samples: outcome.samples ?? 0,
    ir: tc.ir,
    irJson: tc.irJson,
    itf: capturedItf,
    itfJson,
    errors: formatQuintErrors(outcome.errors ?? []),
    elapsedMs: +(performance.now() - t0).toFixed(3),
  };
}

/**
 * Default shared library path for `libLeanPooCAbi.{dylib,so}`.
 */
export function defaultCAbiLibPath() {
  const ext = process.platform === "darwin" ? "dylib" : "so";
  return path.resolve(
    path.dirname(new URL(import.meta.url).pathname),
    "..",
    ".lake",
    "build",
    "lib",
    `libLeanPooCAbi.${ext}`
  );
}

/**
 * Open `libLeanPooCAbi` directly in-process via `bun:ffi` (zero CLI, zero IPC).
 */
export async function openLeanPooFfi(libPath = defaultCAbiLibPath()) {
  if (typeof Bun === "undefined") {
    throw new Error(
      "openLeanPooFfi uses `bun:ffi` for zero-dependency in-process C11 FFI; run under `bun` or use `LeanPoo.Quint.Bridge`."
    );
  }
  const { dlopen, FFIType, CString } = await import("bun:ffi");
  const lib = dlopen(libPath, {
    leanpoo_cabi_init: { args: [], returns: FFIType.i32 },
    leanpoo_cabi_abi_version: { args: [], returns: FFIType.u32 },
    leanpoo_cabi_free: { args: [FFIType.ptr], returns: FFIType.void },
    leanpoo_cabi_hash128: { args: [FFIType.cstring], returns: FFIType.ptr },
    leanpoo_cabi_quint_extract_features: {
      args: [FFIType.cstring, FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_quint_audit_ir: {
      args: [FFIType.cstring, FFIType.cstring, FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_quint_materialize_policy: {
      args: [FFIType.cstring, FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_quint_parse_itf: {
      args: [FFIType.cstring, FFIType.cstring, FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_quint_plan_orchestration: {
      args: [FFIType.cstring, FFIType.cstring, FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_business_materialize_strategy: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_business_validate_counterexample: {
      args: [FFIType.cstring],
      returns: FFIType.u8,
    },
    leanpoo_cabi_evolution_eval_overlay: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_eval_overlay_chain: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_admit_overlay_edge: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_admit_crossover: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_admit_overlay_crossover: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_verify_graph: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_register_prototype: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_materialize_prototype: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_admit_registry_edge: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_expand_variants: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_admit_registry_crossover: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_seal_registry_prototype: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_registry_summary: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_admit_registry_sweep: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_verify_registry_refinement: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_lineage_certificate: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_reasoning_context: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_apply_reasoning_proposal: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_apply_proposal_batch: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_verify_trajectory_replay: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_checkpoint: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_diff_checkpoints: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_reconcile_checkpoints: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_evaluate_release_gate: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_reconcile_and_gate: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_capability_evaluate_gate: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_spec_evaluate_soundness: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_mixin_compose_and_evaluate: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_step_guided_mixin: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_reflect_agenda: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_reconcile_mixins: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_evaluate_adaptive_scope: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_evaluate_certificate_transfer: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_certify_generation_transition: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
    leanpoo_cabi_evolution_verify_transition_chain: {
      args: [FFIType.cstring],
      returns: FFIType.ptr,
    },
  });

  const enc = (s) => Buffer.from(`${s ?? ""}\0`, "utf8");
  const takeStr = (ptr) => {
    const out = new CString(ptr).toString();
    lib.symbols.leanpoo_cabi_free(ptr);
    return out;
  };
  const takeJson = (ptr) => JSON.parse(takeStr(ptr));

  if (lib.symbols.leanpoo_cabi_init() !== 1) {
    throw new Error(`Failed to initialize LeanPoo runtime in ${libPath}`);
  }

  return {
    libPath,
    abiVersion: () => lib.symbols.leanpoo_cabi_abi_version(),
    hash128: (payload) => takeStr(lib.symbols.leanpoo_cabi_hash128(enc(payload))),
    extractFeatures: (irJson, moduleName = "") =>
      takeJson(lib.symbols.leanpoo_cabi_quint_extract_features(enc(irJson), enc(moduleName))),
    auditIr: (irJson, auditPolicy = {}, moduleName = "") => {
      const polStr = typeof auditPolicy === "string" ? auditPolicy : JSON.stringify(auditPolicy);
      return takeJson(
        lib.symbols.leanpoo_cabi_quint_audit_ir(enc(irJson), enc(polStr), enc(moduleName))
      );
    },
    materializePolicy: (basePolicy, overlay = "") => {
      const baseStr = typeof basePolicy === "string" ? basePolicy : JSON.stringify(basePolicy);
      const ovStr =
        typeof overlay === "string" ? overlay : overlay ? JSON.stringify(overlay) : "";
      return takeJson(
        lib.symbols.leanpoo_cabi_quint_materialize_policy(enc(baseStr), enc(ovStr))
      );
    },
    parseItf: (itfJson, propertyName = "inv", backendName = "quint-inproc") =>
      takeJson(
        lib.symbols.leanpoo_cabi_quint_parse_itf(
          enc(itfJson),
          enc(propertyName),
          enc(backendName)
        )
      ),
    planOrchestration: (irJson, config = {}, moduleName = "") => {
      const cfgStr = typeof config === "string" ? config : JSON.stringify(config);
      return takeJson(
        lib.symbols.leanpoo_cabi_quint_plan_orchestration(
          enc(irJson),
          enc(cfgStr),
          enc(moduleName)
        )
      );
    },
    materializeBusinessStrategy: (overlay = "") => {
      const ovStr =
        typeof overlay === "string" ? overlay : overlay ? JSON.stringify(overlay) : "";
      return takeJson(lib.symbols.leanpoo_cabi_business_materialize_strategy(enc(ovStr)));
    },
    validateCounterexample: (cx) => {
      const s = typeof cx === "string" ? cx : JSON.stringify(cx);
      return lib.symbols.leanpoo_cabi_business_validate_counterexample(enc(s)) === 1;
    },
    evolutionEvalOverlay: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_eval_overlay(enc(s)));
    },
    evolutionEvalOverlayChain: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_eval_overlay_chain(enc(s)));
    },
    evolutionAdmitOverlayEdge: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_admit_overlay_edge(enc(s)));
    },
    evolutionAdmitCrossover: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_admit_crossover(enc(s)));
    },
    evolutionAdmitOverlayCrossover: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_admit_overlay_crossover(enc(s)));
    },
    evolutionVerifyGraph: (graph) => {
      const s = typeof graph === "string" ? graph : JSON.stringify(graph);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_verify_graph(enc(s)));
    },
    evolutionRegisterPrototype: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_register_prototype(enc(s)));
    },
    evolutionMaterializePrototype: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_materialize_prototype(enc(s)));
    },
    evolutionAdmitRegistryEdge: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_admit_registry_edge(enc(s)));
    },
    evolutionExpandVariants: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_expand_variants(enc(s)));
    },
    evolutionAdmitRegistryCrossover: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_admit_registry_crossover(enc(s)));
    },
    evolutionSealRegistryPrototype: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_seal_registry_prototype(enc(s)));
    },
    evolutionRegistrySummary: (reg) => {
      const s = typeof reg === "string" ? reg : JSON.stringify(reg);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_registry_summary(enc(s)));
    },
    evolutionAdmitRegistrySweep: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_admit_registry_sweep(enc(s)));
    },
    evolutionVerifyRegistryRefinement: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_verify_registry_refinement(enc(s)));
    },
    evolutionLineageCertificate: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_lineage_certificate(enc(s)));
    },
    evolutionReasoningContext: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_reasoning_context(enc(s)));
    },
    evolutionApplyReasoningProposal: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_apply_reasoning_proposal(enc(s)));
    },
    evolutionApplyProposalBatch: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_apply_proposal_batch(enc(s)));
    },
    evolutionVerifyTrajectoryReplay: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_verify_trajectory_replay(enc(s)));
    },
    evolutionCheckpoint: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_checkpoint(enc(s)));
    },
    evolutionDiffCheckpoints: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_diff_checkpoints(enc(s)));
    },
    evolutionReconcileCheckpoints: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_reconcile_checkpoints(enc(s)));
    },
    evolutionEvaluateReleaseGate: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_evaluate_release_gate(enc(s)));
    },
    evolutionReconcileAndGate: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_reconcile_and_gate(enc(s)));
    },
    capabilityEvaluateGate: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_capability_evaluate_gate(enc(s)));
    },
    specEvaluateSoundness: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_spec_evaluate_soundness(enc(s)));
    },
    mixinComposeAndEvaluate: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_mixin_compose_and_evaluate(enc(s)));
    },
    evolutionStepGuidedMixin: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_step_guided_mixin(enc(s)));
    },
    evolutionReflectAgenda: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_reflect_agenda(enc(s)));
    },
    evolutionReconcileMixins: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_reconcile_mixins(enc(s)));
    },
    evolutionEvaluateAdaptiveScope: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_evaluate_adaptive_scope(enc(s)));
    },
    evolutionEvaluateCertificateTransfer: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_evaluate_certificate_transfer(enc(s)));
    },
    evolutionCertifyGenerationTransition: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_certify_generation_transition(enc(s)));
    },
    evolutionVerifyTransitionChain: (req) => {
      const s = typeof req === "string" ? req : JSON.stringify(req);
      return takeJson(lib.symbols.leanpoo_cabi_evolution_verify_transition_chain(enc(s)));
    },
    close: () => lib.close(),
  };
}

/**
 * Full single-process closed loop (Bun + `@informalsystems/quint` + `libLeanPooCAbi`):
 *   1. In-memory Quint parse + typecheck + effect-check -> JSON IR
 *   2. Direct C11 FFI call into LeanPoo: `auditIr` + `extractFeatures`
 *   3. In-memory Quint simulation (`ts` or `rust`) -> ITF JSON
 *   4. Direct C11 FFI call into LeanPoo: `parseItf` -> diffs + counterexample witness
 */
export async function analyzeAndVerifyInProcess(ffi, source, options = {}) {
  const t0 = performance.now();
  const sim = await simulateSource(source, options);
  const t1 = performance.now();
  if (!sim.ok) {
    return { ok: false, sim, elapsedMs: +(t1 - t0).toFixed(3) };
  }

  const audit = ffi.auditIr(sim.irJson, options.auditPolicy ?? {}, sim.main);
  const t2 = performance.now();
  const itf = sim.itfJson
    ? ffi.parseItf(sim.itfJson, options.invariant ?? "inv", `quint-${sim.backend}-inproc`)
    : null;
  const t3 = performance.now();

  return {
    ok: true,
    main: sim.main,
    simStatus: sim.status,
    samples: sim.samples,
    audit,
    itf,
    timingsMs: {
      quintParseAndSim: +(t1 - t0).toFixed(3),
      leanFfiAuditIr: +(t2 - t1).toFixed(3),
      leanFfiParseItf: +(t3 - t2).toFixed(3),
      total: +(t3 - t0).toFixed(3),
    },
  };
}
