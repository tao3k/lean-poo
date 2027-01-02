#!/usr/bin/env bun
// SPDX-FileCopyrightText: 2026 tao3k team and Contributors
// SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
//
// Live zero-CLI in-process Bun (`bun:ffi`) end-to-end verification against
// `libLeanPooCAbi.{dylib,so}` exercising the full `LeanPoo.Evolution` C11 ABI:
//   - `evolutionEvalOverlay` & `evolutionEvalOverlayChain`
//   - `evolutionAdmitOverlayEdge` & `evolutionAdmitOverlayCrossover`
//   - `evolutionRegisterPrototype`, `evolutionMaterializePrototype`, `evolutionAdmitRegistryEdge`
//   - lossless `evolutionVerifyGraph` roundtrip

import assert from "node:assert/strict";
import { openLeanPooFfi } from "./quint_bridge.mjs";

const ffi = await openLeanPooFfi();

try {
  assert.ok(ffi.abiVersion() >= 1, "ABI version must be >= 1");

  const baseCfg = {
    $sealed: ["kernelDigest"],
    $appendOnly: ["prototypes"],
    $min: { maxDepth: 4, maxExpanded: 64, minHeldOut: 2 },
    kernelDigest: "sha256:cabi-live-kernel",
    maxDepth: 4,
    maxExpanded: 64,
    minHeldOut: 2,
    prototypes: ["core-refutation"],
  };

  // 1. Multi-delta C4 overlay chain (positive + tampered prefix rejection)
  const chainOk = ffi.evolutionEvalOverlayChain({
    baseConfig: baseCfg,
    patches: [
      { maxDepth: 8, "prototypes+": ["inductive-ctrex"] },
      { maxExpanded: 128, minHeldOut: 4, "prototypes+": ["replay-oracle"] },
    ],
    kernelDigest: "sha256:cabi-live-kernel",
    generation: 1,
    newlyDiscovered: [
      { defectId: "w-chain-1", kernelCertified: true, eliminatedAfter: true },
    ],
  });
  assert.equal(chainOk.ok, true);
  assert.equal(chainOk.verdict, "improved");

  const chainBad = ffi.evolutionEvalOverlayChain({
    baseConfig: baseCfg,
    patches: [
      { kernelDigest: "sha256:evil" },
      { maxDepth: 16, "prototypes+": ["innocent-suffix"] },
    ],
    kernelDigest: "sha256:cabi-live-kernel",
    generation: 1,
  });
  assert.equal(chainBad.ok, true);
  assert.equal(chainBad.verdict, "kernel-tampered");

  // 2. Dynamic C3/C4 PrototypeRegistry registration, materialization & graph admission
  const seedReg = {
    entries: { "base-policy": baseCfg },
    sealedPrototypes: ["base-policy"],
  };

  // Reject overwriting sealed base-policy
  const regSealedFail = ffi.evolutionRegisterPrototype({
    registry: seedReg,
    name: "base-policy",
    prototype: { maxDepth: 99 },
  });
  assert.equal(regSealedFail.ok, false);

  // Register a valid mixin prototype extending base-policy
  const regMixin = ffi.evolutionRegisterPrototype({
    registry: seedReg,
    name: "aba-fence-mixin",
    prototype: {
      extends: "base-policy",
      maxDepth: 10,
      minHeldOut: 4,
      "prototypes+": ["aba-fence-probe"],
    },
    sealAfter: false,
  });
  assert.equal(regMixin.ok, true);
  assert.equal(regMixin.prototypeCount, 2);

  const mat = ffi.evolutionMaterializePrototype({
    registry: regMixin.registry,
    name: "aba-fence-mixin",
    overlayPatch: { maxExpanded: 256 },
  });
  assert.equal(mat.ok, true);
  assert.equal(mat.floor.minDepth, 10);
  assert.equal(mat.floor.minExpanded, 256);

  // Seed graph & admit registry-backed edge directly in-process
  const rootGraph = {
    schema: "leanpoo.evolution-graph.v1",
    rootId: "root",
    nodes: [
      {
        nodeId: "root",
        generation: 0,
        reasoningTraceId: "trace-0",
        kernelDigest: "sha256:cabi-live-kernel",
        floor: {
          minDepth: 4,
          minExpanded: 64,
          minHeldOut: 2,
          requiredPrototypes: ["core-refutation"],
        },
        overlayPatch: {},
        archive: [],
      },
    ],
    edges: [],
  };

  const admitA = ffi.evolutionAdmitRegistryEdge({
    graph: rootGraph,
    registry: regMixin.registry,
    parentId: "root",
    childId: "branch-a",
    reasoningTraceId: "trace-a",
    rationale: "register and admit branch-a diamond prototype",
    basePrototype: "base-policy",
    candidatePrototype: "branch-a-proto",
    candidateDefinition: {
      extends: "aba-fence-mixin",
      maxDepth: 12,
      "prototypes+": ["branch-a-check"],
    },
    sealCandidate: true,
    newlyDiscovered: [
      { defectId: "w-a", kernelCertified: true, eliminatedAfter: true },
    ],
  });
  assert.equal(admitA.ok, true);
  assert.equal(admitA.admitted, true);
  assert.equal(admitA.verdict, "improved");

  // Admit a second branch B via overlay edge & recombine via dual-parent C4 overlay crossover
  const cfgA = {
    ...baseCfg,
    $min: { maxDepth: 12, maxExpanded: 64, minHeldOut: 4 },
    maxDepth: 12,
    minHeldOut: 4,
    prototypes: ["core-refutation", "aba-fence-probe", "branch-a-check"],
  };
  const cfgB = {
    ...baseCfg,
    $sealed: ["kernelDigest", "auditPolicy"],
    auditPolicy: "strict",
    $min: { maxDepth: 6, maxExpanded: 256, minHeldOut: 3 },
    maxDepth: 6,
    maxExpanded: 256,
    minHeldOut: 3,
    prototypes: ["core-refutation", "branch-b-check"],
  };

  const admitB = ffi.evolutionAdmitOverlayEdge({
    graph: admitA.graph,
    parentId: "root",
    childId: "branch-b",
    reasoningTraceId: "trace-b",
    rationale: "admit branch-b overlay",
    baseConfig: baseCfg,
    overlayPatch: { maxDepth: 6, maxExpanded: 256, minHeldOut: 3, "prototypes+": ["branch-b-check"] },
    newlyDiscovered: [
      { defectId: "w-b", kernelCertified: true, eliminatedAfter: true },
    ],
  });
  assert.equal(admitB.ok, true);
  assert.equal(admitB.admitted, true);

  // Reject dual-parent crossover tampering with Parent B's `$sealed` field
  const xoverBad = ffi.evolutionAdmitOverlayCrossover({
    graph: admitB.graph,
    parentAId: "branch-a",
    parentBId: "branch-b",
    childId: "xover-bad",
    configA: cfgA,
    configB: cfgB,
    crossoverPatch: { auditPolicy: "relaxed", maxDepth: 16, maxExpanded: 512, minHeldOut: 5 },
  });
  assert.equal(xoverBad.ok, true);
  assert.equal(xoverBad.admitted, false);
  assert.equal(xoverBad.verdict, "kernel-tampered");

  // Admit valid dual-parent C4 overlay crossover
  const xoverOk = ffi.evolutionAdmitOverlayCrossover({
    graph: admitB.graph,
    parentAId: "branch-a",
    parentBId: "branch-b",
    childId: "xover-ok",
    reasoningTraceId: "trace-xover",
    rationale: "recombine branch-a and branch-b under dual C4 contracts",
    configA: cfgA,
    configB: cfgB,
    crossoverPatch: {
      maxDepth: 16,
      maxExpanded: 512,
      minHeldOut: 6,
      "prototypes+": ["aba-fence-probe", "branch-a-check", "branch-b-check", "xover-check"],
    },
    newlyDiscovered: [
      { defectId: "w-xover", kernelCertified: true, eliminatedAfter: true },
    ],
  });
  assert.equal(xoverOk.ok, true);
  assert.equal(xoverOk.admitted, true);

  // Verify lossless EvolutionGraph roundtrip through C11 FFI
  const verified = ffi.evolutionVerifyGraph(xoverOk.graph);
  assert.equal(verified.ok, true);
  assert.equal(verified.allEdgesCertified, true);
  assert.equal(verified.nodeCount, 4);
  assert.equal(verified.edgeCount, 4);
  assert.deepEqual(verified.paretoFrontierIds, ["xover-ok"]);

  console.log("BUN_FFI_EVOLUTION_CABI_OK");
} finally {
  ffi.close();
}
