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

  // 3. VariantAlgebra: parametric `$variants` sweep + dual-parent registry diamond crossover
  const sweepOk = ffi.evolutionExpandVariants({
    registry: admitA.registry,
    basePrototype: "base-policy",
    familySpec: {
      extends: "branch-a-proto",
      $variants: [
        { maxDepth: 14, maxExpanded: 128, minHeldOut: 5, "prototypes+": ["sweep-v1"] },
        { maxDepth: 18, maxExpanded: 256, minHeldOut: 6, "prototypes+": ["sweep-v2"] },
      ],
    },
  });
  assert.equal(sweepOk.ok, true);
  assert.equal(sweepOk.variantCount, 2);
  assert.equal(sweepOk.sweep.variants[0].floor.minDepth, 14);
  assert.equal(sweepOk.sweep.variants[1].floor.minExpanded, 256);

  // Reject `$variants` sweep that omits basePrototype from extends
  const sweepNoAnc = ffi.evolutionExpandVariants({
    registry: admitA.registry,
    basePrototype: "base-policy",
    familySpec: {
      $variants: [{ maxDepth: 99, maxExpanded: 999, minHeldOut: 9, prototypes: ["rogue"] }],
    },
  });
  assert.equal(sweepNoAnc.ok, false);

  // Reject `$variants` sweep where one variant weakens maxDepth below base floor
  const sweepWeak = ffi.evolutionExpandVariants({
    registry: admitA.registry,
    basePrototype: "base-policy",
    familySpec: {
      extends: "branch-a-proto",
      $variants: [
        { maxDepth: 14, maxExpanded: 128, minHeldOut: 5 },
        { maxDepth: 2, maxExpanded: 128, minHeldOut: 5 },
      ],
    },
  });
  assert.equal(sweepWeak.ok, false);

  // Register branch-b-proto in registry and perform dual-parent C3/C4 registry crossover
  const regWithB = ffi.evolutionRegisterPrototype({
    registry: admitA.registry,
    name: "branch-b-proto",
    prototype: {
      extends: "base-policy",
      maxDepth: 6,
      maxExpanded: 256,
      minHeldOut: 3,
      "prototypes+": ["branch-b-check"],
    },
    sealAfter: true,
  });
  assert.equal(regWithB.ok, true);

  // Reject single-parent bypass in dual-parent registry crossover
  const regXoverBypass = ffi.evolutionAdmitRegistryCrossover({
    graph: admitB.graph,
    registry: regWithB.registry,
    parentAId: "branch-a",
    parentBId: "branch-b",
    childId: "reg-xover-bypass",
    parentPrototypeA: "branch-a-proto",
    parentPrototypeB: "branch-b-proto",
    childPrototype: "diamond-bypass",
    childDefinition: {
      extends: "branch-a-proto",
      maxDepth: 20,
      maxExpanded: 512,
      minHeldOut: 8,
    },
  });
  assert.equal(regXoverBypass.ok, true);
  assert.equal(regXoverBypass.admitted, false);
  assert.equal(regXoverBypass.verdict, "kernel-tampered");

  // Admit valid dual-parent C3/C4 registry diamond crossover
  const regXoverOk = ffi.evolutionAdmitRegistryCrossover({
    graph: admitB.graph,
    registry: regWithB.registry,
    parentAId: "branch-a",
    parentBId: "branch-b",
    childId: "reg-xover-ok",
    reasoningTraceId: "trace-reg-xover",
    rationale: "recombine branch-a-proto and branch-b-proto via C3 diamond",
    parentPrototypeA: "branch-a-proto",
    parentPrototypeB: "branch-b-proto",
    childPrototype: "diamond-certified",
    childDefinition: {
      extends: ["branch-a-proto", "branch-b-proto"],
      maxDepth: 20,
      maxExpanded: 512,
      minHeldOut: 8,
      "prototypes+": ["diamond-check"],
    },
    overlayPatch: { maxDepth: 24 },
    sealChild: true,
    newlyDiscovered: [
      { defectId: "w-diamond", kernelCertified: true, eliminatedAfter: true },
    ],
  });
  assert.equal(regXoverOk.ok, true);
  assert.equal(regXoverOk.admitted, true);
  assert.equal(regXoverOk.verdict, "improved");

  const verifiedDiamond = ffi.evolutionVerifyGraph(regXoverOk.graph);
  assert.equal(verifiedDiamond.ok, true);
  assert.equal(verifiedDiamond.allEdgesCertified, true);
  assert.equal(verifiedDiamond.nodeCount, 4);
  assert.equal(verifiedDiamond.edgeCount, 4);

  // 4. SweepAdmission: monotonic sealing, lossless registry summary & atomic `$variants` graph admission
  const summaryBefore = ffi.evolutionRegistrySummary(regMixin.registry);
  assert.equal(summaryBefore.ok, true);
  assert.equal(summaryBefore.summary.entryCount, 2);
  assert.equal(summaryBefore.summary.sealedCount, 1);
  assert.equal(summaryBefore.summary.mutableCount, 1);

  const sealedOk = ffi.evolutionSealRegistryPrototype({
    registry: regMixin.registry,
    name: "aba-fence-mixin",
  });
  assert.equal(sealedOk.ok, true);
  assert.equal(sealedOk.sealedCount, 2);
  assert.equal(sealedOk.summary.mutableCount, 0);

  // Overwriting newly sealed prototype must now fail closed
  const overwriteNewlySealed = ffi.evolutionRegisterPrototype({
    registry: sealedOk.registry,
    name: "aba-fence-mixin",
    prototype: { maxDepth: 99 },
  });
  assert.equal(overwriteNewlySealed.ok, false);

  // Atomic `$variants` sweep admission into rootGraph + sealedOk.registry
  const sweepAdmitOk = ffi.evolutionAdmitRegistrySweep({
    graph: rootGraph,
    registry: sealedOk.registry,
    parentId: "root",
    basePrototype: "base-policy",
    familySpec: {
      extends: "aba-fence-mixin",
      $variants: [
        { maxDepth: 14, maxExpanded: 128, minHeldOut: 5, "prototypes+": ["atomic-v1"] },
        { maxDepth: 18, maxExpanded: 256, minHeldOut: 6, "prototypes+": ["atomic-v2"] },
      ],
    },
    bindings: [
      {
        childId: "sweep-child-1",
        protoName: "sweep-proto-1",
        reasoningTraceId: "trace-sweep-1",
        rationale: "atomic variant 1",
        sealVariant: true,
        newlyDiscovered: [{ defectId: "w-s1", kernelCertified: true, eliminatedAfter: true }],
      },
      {
        childId: "sweep-child-2",
        protoName: "sweep-proto-2",
        reasoningTraceId: "trace-sweep-2",
        rationale: "atomic variant 2",
        sealVariant: false,
        newlyDiscovered: [{ defectId: "w-s2", kernelCertified: true, eliminatedAfter: true }],
      },
    ],
  });
  assert.equal(sweepAdmitOk.ok, true);
  assert.equal(sweepAdmitOk.admitted, true);
  assert.equal(sweepAdmitOk.admittedCount, 2);
  assert.equal(sweepAdmitOk.summary.sealedCount, 3);
  assert.equal(sweepAdmitOk.summary.mutableCount, 1);

  const verifiedSweep = ffi.evolutionVerifyGraph(sweepAdmitOk.graph);
  assert.equal(verifiedSweep.ok, true);
  assert.equal(verifiedSweep.allEdgesCertified, true);
  assert.equal(verifiedSweep.nodeCount, 3);
  assert.equal(verifiedSweep.edgeCount, 2);

  // Atomic rejection on duplicate childId in bindings
  const sweepAdmitDup = ffi.evolutionAdmitRegistrySweep({
    graph: rootGraph,
    registry: sealedOk.registry,
    parentId: "root",
    basePrototype: "base-policy",
    familySpec: {
      extends: "aba-fence-mixin",
      $variants: [
        { maxDepth: 14, maxExpanded: 128, minHeldOut: 5 },
        { maxDepth: 18, maxExpanded: 256, minHeldOut: 6 },
      ],
    },
    bindings: [
      {
        childId: "dup-child",
        protoName: "dup-p1",
        newlyDiscovered: [{ defectId: "w-d1", kernelCertified: true, eliminatedAfter: true }],
      },
      {
        childId: "dup-child",
        protoName: "dup-p2",
        newlyDiscovered: [{ defectId: "w-d2", kernelCertified: true, eliminatedAfter: true }],
      },
    ],
  });
  assert.equal(sweepAdmitDup.ok, false);

  // 5. LineageAudit: monotonic registry refinement diff & tamper-evident lineage certificate
  const refineOk = ffi.evolutionVerifyRegistryRefinement({
    before: sealedOk.registry,
    after: sweepAdmitOk.registry,
  });
  assert.equal(refineOk.ok, true);
  assert.equal(refineOk.refines, true);
  assert.deepEqual(refineOk.diff.brokenSeals, []);
  assert.deepEqual(refineOk.diff.newlySealedPrototypes, ["sweep-proto-1"]);

  // Detect tampered registry that drops a sealed prototype
  const tamperedAfter = {
    entries: { "base-policy": { maxDepth: 999 } },
    sealedPrototypes: ["base-policy"],
  };
  const refineBroken = ffi.evolutionVerifyRegistryRefinement({
    before: sealedOk.registry,
    after: tamperedAfter,
  });
  assert.equal(refineBroken.ok, true);
  assert.equal(refineBroken.refines, false);
  assert.equal(refineBroken.diff.brokenSeals.length, 2);

  // Extract tamper-evident lineage certificate for certified sweep graph
  const certOk = ffi.evolutionLineageCertificate({
    graph: sweepAdmitOk.graph,
    registry: sweepAdmitOk.registry,
  });
  assert.equal(certOk.ok, true);
  assert.equal(certOk.certificate.schema, "leanpoo.evolution-certificate.v1");
  assert.equal(certOk.certificate.allEdgesCertified, true);
  assert.equal(certOk.certificate.nodeCount, 3);
  assert.equal(certOk.certificate.edgeCount, 2);
  assert.equal(certOk.certificate.registrySummary.sealedCount, 3);

  // Reject lineage certificate on kernelDigest drift
  const driftedGraph = structuredClone(sweepAdmitOk.graph);
  driftedGraph.nodes[1].kernelDigest = "sha256:tampered";
  const certDrifted = ffi.evolutionLineageCertificate({
    graph: driftedGraph,
    registry: sweepAdmitOk.registry,
  });
  assert.equal(certDrifted.ok, false);

  // Extract structured Reasoning-Evolution context snapshot for LLM runtimes
  const rctxOk = ffi.evolutionReasoningContext({
    graph: sweepAdmitOk.graph,
    registry: sweepAdmitOk.registry,
  });
  assert.equal(rctxOk.ok, true);
  assert.equal(rctxOk.context.schema, "leanpoo.reasoning-evolution-context.v1");
  assert.equal(rctxOk.context.allEdgesCertified, true);
  assert.equal(rctxOk.context.paretoFrontier.length, 1);
  assert.equal(rctxOk.context.registrySummary.sealedCount, 3);

  // 6. ReasoningProtocol: open proposal & structured feedback protocol over C11 FFI
  const propSealOk = ffi.evolutionApplyReasoningProposal({
    graph: sweepAdmitOk.graph,
    registry: sweepAdmitOk.registry,
    proposal: {
      schema: "leanpoo.reasoning-proposal.v1",
      reasoningTraceId: "trace-bun-seal",
      rationale: "seal sweep-proto-2 after verification",
      kind: "seal-prototype",
      name: "sweep-proto-2",
    },
  });
  assert.equal(propSealOk.ok, true);
  assert.equal(propSealOk.admitted, true);
  assert.equal(propSealOk.code, "accepted");
  assert.equal(propSealOk.feedback.schema, "leanpoo.reasoning-feedback.v1");
  assert.equal(propSealOk.feedback.registryDiff.refines, true);
  assert.deepEqual(propSealOk.feedback.registryDiff.newlySealedPrototypes, ["sweep-proto-2"]);
  assert.equal(propSealOk.feedback.nextContext.registrySummary.sealedCount, 4);

  // Reject sealed overwrite via ReasoningProtocol with typed FeedbackCode + exact rollback
  const propSealAttack = ffi.evolutionApplyReasoningProposal({
    graph: propSealOk.graph,
    registry: propSealOk.registry,
    proposal: {
      schema: "leanpoo.reasoning-proposal.v1",
      reasoningTraceId: "trace-bun-sealed-attack",
      kind: "register-prototype",
      name: "sweep-proto-2",
      prototype: { maxDepth: 1 },
    },
  });
  assert.equal(propSealAttack.ok, true);
  assert.equal(propSealAttack.admitted, false);
  assert.equal(propSealAttack.code, "sealed-violation");
  assert.equal(propSealAttack.feedback.registryDiff.refines, true);
  assert.deepEqual(propSealAttack.registry, propSealOk.registry);

  // 7. Transaction: multi-proposal atomic commit, atomic rollback, and best-effort ledger over C11 FFI
  const batchAtomicOk = ffi.evolutionApplyProposalBatch({
    graph: propSealOk.graph,
    registry: propSealOk.registry,
    batch: {
      schema: "leanpoo.reasoning-batch.v1",
      sessionId: "bun-sess-atomic-ok",
      mode: "atomic",
      proposals: [
        {
          schema: "leanpoo.reasoning-proposal.v1",
          reasoningTraceId: "trace-batch-1",
          kind: "register-prototype",
          name: "batch-proto-1",
          prototype: { extends: "base-policy", maxDepth: 22 },
          sealAfter: false,
        },
        {
          schema: "leanpoo.reasoning-proposal.v1",
          reasoningTraceId: "trace-batch-2",
          kind: "seal-prototype",
          name: "batch-proto-1",
        },
      ],
    },
  });
  assert.equal(batchAtomicOk.ok, true);
  assert.equal(batchAtomicOk.committed, true);
  assert.equal(batchAtomicOk.appliedCount, 2);
  assert.equal(batchAtomicOk.rejectedCount, 0);
  assert.equal(batchAtomicOk.outcome.schema, "leanpoo.reasoning-batch-outcome.v1");
  assert.equal(batchAtomicOk.outcome.registryDiff.refines, true);
  assert.deepEqual(batchAtomicOk.outcome.registryDiff.newlySealedPrototypes, ["batch-proto-1"]);

  // Atomic rollback: step 1 registers a new prototype, step 2 tries to overwrite sealed base -> entire state rolls back
  const batchAtomicRollback = ffi.evolutionApplyProposalBatch({
    graph: batchAtomicOk.graph,
    registry: batchAtomicOk.registry,
    batch: {
      schema: "leanpoo.reasoning-batch.v1",
      sessionId: "bun-sess-atomic-rollback",
      mode: "atomic",
      proposals: [
        {
          schema: "leanpoo.reasoning-proposal.v1",
          reasoningTraceId: "trace-rb-1",
          kind: "register-prototype",
          name: "rolled-back-proto",
          prototype: { extends: "base-policy", maxDepth: 24 },
          sealAfter: false,
        },
        {
          schema: "leanpoo.reasoning-proposal.v1",
          reasoningTraceId: "trace-rb-2",
          kind: "register-prototype",
          name: "batch-proto-1",
          prototype: { maxDepth: 1 },
          sealAfter: false,
        },
      ],
    },
  });
  assert.equal(batchAtomicRollback.ok, true);
  assert.equal(batchAtomicRollback.committed, false);
  assert.equal(batchAtomicRollback.appliedCount, 0);
  assert.equal(batchAtomicRollback.rejectedCount, 1);
  assert.equal(batchAtomicRollback.outcome.feedbackCount, 2);
  assert.equal(batchAtomicRollback.outcome.feedbacks[1].code, "sealed-violation");
  assert.deepEqual(batchAtomicRollback.registry, batchAtomicOk.registry);
  assert.deepEqual(batchAtomicRollback.graph, batchAtomicOk.graph);

  // Best-effort mode: admits lawful step 1 & 3, records exact sealed-violation for step 2
  const batchBestEffort = ffi.evolutionApplyProposalBatch({
    graph: batchAtomicOk.graph,
    registry: batchAtomicOk.registry,
    batch: {
      schema: "leanpoo.reasoning-batch.v1",
      sessionId: "bun-sess-best-effort",
      mode: "best-effort",
      proposals: [
        {
          schema: "leanpoo.reasoning-proposal.v1",
          reasoningTraceId: "trace-be-1",
          kind: "register-prototype",
          name: "be-proto-1",
          prototype: { extends: "base-policy", maxDepth: 26 },
          sealAfter: false,
        },
        {
          schema: "leanpoo.reasoning-proposal.v1",
          reasoningTraceId: "trace-be-2",
          kind: "register-prototype",
          name: "batch-proto-1",
          prototype: { maxDepth: 1 },
          sealAfter: false,
        },
        {
          schema: "leanpoo.reasoning-proposal.v1",
          reasoningTraceId: "trace-be-3",
          kind: "seal-prototype",
          name: "be-proto-1",
        },
      ],
    },
  });
  assert.equal(batchBestEffort.ok, true);
  assert.equal(batchBestEffort.committed, true);
  assert.equal(batchBestEffort.appliedCount, 2);
  assert.equal(batchBestEffort.rejectedCount, 1);
  assert.equal(batchBestEffort.outcome.feedbacks[1].code, "sealed-violation");
  assert.equal(batchBestEffort.outcome.registryDiff.refines, true);

  // 8. Trajectory replay & digest-bound cross-session Checkpoint (20th & 21st C11 exports)
  const replayOk = ffi.evolutionVerifyTrajectoryReplay({
    graph: rootGraph,
    registry: sealedOk.registry,
    sessionId: "bun-traj-replay-1",
    proposals: [
      {
        schema: "leanpoo.reasoning-proposal.v1",
        reasoningTraceId: "trace-rep-1",
        kind: "register-prototype",
        name: "replay-proto-1",
        prototype: { extends: "base-policy", maxDepth: 28 },
        sealAfter: false,
      },
      {
        schema: "leanpoo.reasoning-proposal.v1",
        reasoningTraceId: "trace-rep-2",
        kind: "seal-prototype",
        name: "replay-proto-1",
      },
    ],
  });
  assert.equal(replayOk.ok, true);
  assert.equal(replayOk.committed, true);
  assert.equal(replayOk.appliedCount, 2);

  const cpCreate = ffi.evolutionCheckpoint({
    action: "create",
    checkpointId: "bun-cp-0",
    sessionId: "bun-sess-0",
    graph: rootGraph,
    registry: sealedOk.registry,
  });
  assert.equal(cpCreate.ok, true);
  assert.equal(cpCreate.checkpoint.schema, "leanpoo.evolution-checkpoint.v1");
  assert.equal(cpCreate.checkpointDigest.length, 32);

  const cpVerify = ffi.evolutionCheckpoint({
    action: "verify",
    checkpoint: cpCreate.checkpoint,
  });
  assert.equal(cpVerify.ok, true);
  assert.equal(cpVerify.valid, true);

  const cpTampered = ffi.evolutionCheckpoint({
    action: "verify",
    checkpoint: {
      ...cpCreate.checkpoint,
      checkpointDigest: "00000000000000000000000000000000",
    },
  });
  assert.equal(cpTampered.ok, false);

  const cpReplay = ffi.evolutionCheckpoint({
    action: "replay",
    checkpoint: cpCreate.checkpoint,
    nextCheckpointId: "bun-cp-1",
    nextSessionId: "bun-sess-1",
    proposals: [
      {
        schema: "leanpoo.reasoning-proposal.v1",
        reasoningTraceId: "trace-cprep-1",
        kind: "register-prototype",
        name: "cp-replayed-proto",
        prototype: { extends: "base-policy", maxDepth: 30 },
        sealAfter: true,
      },
    ],
  });
  assert.equal(cpReplay.ok, true);
  assert.equal(cpReplay.committed, true);
  assert.equal(cpReplay.appliedCount, 1);
  assert.equal(cpReplay.kernelDigest, cpCreate.kernelDigest);
  assert.notEqual(cpReplay.checkpointDigest, cpCreate.checkpointDigest);

  const cpReplayVerify = ffi.evolutionCheckpoint({
    action: "verify",
    checkpoint: cpReplay.checkpoint,
  });
  assert.equal(cpReplayVerify.ok, true);
  assert.equal(cpReplayVerify.valid, true);

  // 9. Checkpoint diff & multi-branch federated reconciliation (22nd & 23rd C11 exports)
  const cpDiff = ffi.evolutionDiffCheckpoints({
    before: cpCreate.checkpoint,
    after: cpReplay.checkpoint,
  });
  assert.equal(cpDiff.ok, true);
  assert.equal(cpDiff.sameKernel, true);
  assert.equal(cpDiff.refines, true);
  assert.equal(cpDiff.diff.schema, "leanpoo.checkpoint-diff.v1");
  assert.deepEqual(cpDiff.diff.addedPrototypes, ["cp-replayed-proto"]);
  assert.deepEqual(cpDiff.diff.newlySealedPrototypes, ["cp-replayed-proto"]);
  assert.deepEqual(cpDiff.diff.brokenSeals, []);

  // Parallel sibling branch B from the same verified source checkpoint
  const cpBranchB = ffi.evolutionCheckpoint({
    action: "replay",
    checkpoint: cpCreate.checkpoint,
    nextCheckpointId: "bun-cp-branch-b",
    nextSessionId: "bun-sess-branch-b",
    proposals: [
      {
        schema: "leanpoo.reasoning-proposal.v1",
        reasoningTraceId: "trace-branch-b-1",
        kind: "register-prototype",
        name: "cp-sibling-proto",
        prototype: { extends: "base-policy", maxDepth: 34 },
        sealAfter: true,
      },
    ],
  });
  assert.equal(cpBranchB.ok, true);

  const cpReconciled = ffi.evolutionReconcileCheckpoints({
    left: cpReplay.checkpoint,
    right: cpBranchB.checkpoint,
    mergedCheckpointId: "bun-cp-merged",
    mergedSessionId: "bun-sess-merged",
  });
  assert.equal(cpReconciled.ok, true);
  assert.equal(cpReconciled.kernelDigest, cpCreate.kernelDigest);
  assert.equal(cpReconciled.checkpoint.schema, "leanpoo.evolution-checkpoint.v1");

  const cpReconciledVerify = ffi.evolutionCheckpoint({
    action: "verify",
    checkpoint: cpReconciled.checkpoint,
  });
  assert.equal(cpReconciledVerify.ok, true);
  assert.equal(cpReconciledVerify.valid, true);

  // Conflict detection: divergent definition for the same prototype name must fail closed
  const cpConflictBranch = ffi.evolutionCheckpoint({
    action: "replay",
    checkpoint: cpCreate.checkpoint,
    nextCheckpointId: "bun-cp-conflict",
    nextSessionId: "bun-sess-conflict",
    proposals: [
      {
        schema: "leanpoo.reasoning-proposal.v1",
        reasoningTraceId: "trace-conflict-1",
        kind: "register-prototype",
        name: "cp-replayed-proto",
        prototype: { extends: "base-policy", maxDepth: 99 },
        sealAfter: true,
      },
    ],
  });
  assert.equal(cpConflictBranch.ok, true);
  const cpReconcileConflict = ffi.evolutionReconcileCheckpoints({
    left: cpReplay.checkpoint,
    right: cpConflictBranch.checkpoint,
    mergedCheckpointId: "bun-cp-conflict-merged",
    mergedSessionId: "bun-sess-conflict-merged",
  });
  assert.equal(cpReconcileConflict.ok, false);

  // 10. Proved Release Gate & Atomic Reconcile-and-Gate (24th & 25th C11 exports)
  const gatePass = ffi.evolutionEvaluateReleaseGate({
    policy: {
      schema: "leanpoo.release-policy.v1",
      expectedKernelDigest: cpCreate.kernelDigest,
      minNodeCount: 1,
      minEdgeCount: 0,
      requiredSealedPrototypes: ["base-policy", "cp-replayed-proto", "cp-sibling-proto"],
      requireNonRegression: true,
    },
    checkpoint: cpReconciled.checkpoint,
    baseline: cpCreate.checkpoint,
  });
  assert.equal(gatePass.ok, true);
  assert.equal(gatePass.admitted, true);
  assert.equal(gatePass.verdict.schema, "leanpoo.release-verdict.v1");
  assert.deepEqual(gatePass.verdict.violations, []);
  assert.equal(gatePass.verdict.baselineDiff.refines, true);

  // Policy violation: missing required sealed prototype -> admitted = false with explicit violation
  const gateDenied = ffi.evolutionEvaluateReleaseGate({
    policy: {
      schema: "leanpoo.release-policy.v1",
      expectedKernelDigest: cpCreate.kernelDigest,
      minNodeCount: 1,
      requiredSealedPrototypes: ["base-policy", "unregistered-required-proto"],
      requireNonRegression: true,
    },
    checkpoint: cpReconciled.checkpoint,
    baseline: cpCreate.checkpoint,
  });
  assert.equal(gateDenied.ok, true);
  assert.equal(gateDenied.admitted, false);
  assert.equal(gateDenied.verdict.violations.length, 1);

  // Atomic reconcile + gate in one stateless call
  const atomicGate = ffi.evolutionReconcileAndGate({
    policy: {
      schema: "leanpoo.release-policy.v1",
      expectedKernelDigest: cpCreate.kernelDigest,
      minNodeCount: 1,
      requiredSealedPrototypes: ["base-policy", "cp-replayed-proto", "cp-sibling-proto"],
      requireNonRegression: true,
    },
    left: cpReplay.checkpoint,
    right: cpBranchB.checkpoint,
    mergedCheckpointId: "bun-cp-atomic-gated",
    mergedSessionId: "bun-sess-atomic-gated",
    baseline: cpCreate.checkpoint,
  });
  assert.equal(atomicGate.ok, true);
  assert.equal(atomicGate.admitted, true);
  assert.equal(atomicGate.kernelDigest, cpCreate.kernelDigest);
  assert.equal(atomicGate.verdict.schema, "leanpoo.release-verdict.v1");
  assert.equal(atomicGate.checkpoint.schema, "leanpoo.evolution-checkpoint.v1");

  // 26th export: Declarative CapabilityGate (Layer-1 Lean base + Layer-2 JSON extension)
  const kontExt = {
    "requiredSlots+": ["kont"],
    slotSpecs: {
      kont: {
        whenToUse: "Enable when evolving C4 prototypes or reconciling multi-branch reasoning lineage.",
        mandatoryTriggers: ["adaptive-overlay", "multi-generation-lineage"],
        requiredObligations: ["kernelDigest", "baseC4Prototype", "releaseGatePolicy"],
        entrypoints: ["LeanPoo.Evolution.ReasoningProtocol", "leanpoo_cabi_evolution_evaluate_release_gate"],
        minimalTemplate: {
          mode: "enabled",
          rationale: "<why KONT reasoning evolution is needed>",
          targetHazards: ["<hazard>"],
          providedObligations: ["kernelDigest", "baseC4Prototype", "releaseGatePolicy"],
        },
        hardChecksEnforced: ["no-bare-boolean-escape", "c4-sealed-non-weakening"],
      },
    },
  };
  // Bare boolean escape rejected fail-closed
  const cgBare = ffi.capabilityEvaluateGate({
    extensions: [kontExt],
    observedTriggers: ["adaptive-overlay"],
    decisions: { kont: false },
  });
  assert.equal(cgBare.ok, false);
  // Triggered escape rejected with concise guide
  const cgEscape = ffi.capabilityEvaluateGate({
    extensions: [kontExt],
    observedTriggers: ["adaptive-overlay"],
    decisions: {
      kont: {
        mode: "disabled",
        rationale: "Claiming we can skip KONT even though adaptive overlays are present.",
        basis: { kind: "pure-stateless", evidence: "Not actually stateless in this target." },
      },
    },
  });
  assert.equal(cgEscape.ok, true);
  assert.equal(cgEscape.admitted, false);
  assert.equal(cgEscape.verdict.verdicts[0].status, "rejected-trigger-escape");
  assert.ok(cgEscape.verdict.verdicts[0].guide.entrypoints.length >= 2);
  // Enabled with missing obligations emits exact missing list + guide
  const cgMissing = ffi.capabilityEvaluateGate({
    extensions: [kontExt],
    observedTriggers: ["adaptive-overlay"],
    decisions: {
      kont: {
        mode: "enabled",
        rationale: "Need KONT reasoning evolution for adaptive C4 overlay hardening.",
        targetHazards: ["floor-weakening"],
        providedObligations: ["kernelDigest"],
      },
    },
  });
  assert.equal(cgMissing.ok, true);
  assert.equal(cgMissing.admitted, false);
  assert.equal(cgMissing.verdict.verdicts[0].status, "rejected-unmet-obligations");
  assert.deepEqual(cgMissing.verdict.verdicts[0].missingObligations, ["baseC4Prototype", "releaseGatePolicy"]);
  // Enabled with all obligations passes cleanly with guide=null
  const cgPass = ffi.capabilityEvaluateGate({
    extensions: [kontExt],
    observedTriggers: ["adaptive-overlay"],
    decisions: {
      kont: {
        mode: "enabled",
        rationale: "Need KONT reasoning evolution for adaptive C4 overlay hardening.",
        targetHazards: ["floor-weakening"],
        providedObligations: ["kernelDigest", "baseC4Prototype", "releaseGatePolicy"],
      },
    },
  });
  assert.equal(cgPass.ok, true);
  assert.equal(cgPass.admitted, true);
  assert.equal(cgPass.verdict.verdicts[0].status, "admitted-enabled");
  assert.equal(cgPass.verdict.verdicts[0].guide, null);

  // 27th export: Constructive Non-Vacuity & Specification Soundness Gate
  const ssExt = {
    minPremiseWitnesses: 2,
    minMutantRefutations: 2,
    "requiredWitnessClasses+": ["multi-segment-init", "guard-page-wraparound"],
  };
  const ssWeak = ffi.specEvaluateSoundness({
    extensions: [{ requirePremiseWitness: false }],
    claim: {
      targetId: "wasm-sandbox",
      premiseWitnessCount: 2,
      uninhabitedPremises: [],
      mutantRefutationCount: 2,
      hostDifferentialMismatches: 0,
      providedWitnessClasses: [],
    },
  });
  assert.equal(ssWeak.ok, false);
  const ssVac = ffi.specEvaluateSoundness({
    extensions: [ssExt],
    claim: {
      targetId: "wasm-sandbox",
      premiseWitnessCount: 2,
      uninhabitedPremises: ["seg-id-cardinality-one-only"],
      mutantRefutationCount: 3,
      hostDifferentialMismatches: 0,
      providedWitnessClasses: ["multi-segment-init", "guard-page-wraparound"],
    },
  });
  assert.equal(ssVac.ok, true);
  assert.equal(ssVac.admitted, false);
  assert.equal(ssVac.verdict.status, "rejected-vacuous-premise");
  const ssTaut = ffi.specEvaluateSoundness({
    extensions: [ssExt],
    claim: {
      targetId: "wasm-sandbox",
      premiseWitnessCount: 2,
      uninhabitedPremises: [],
      mutantRefutationCount: 1,
      hostDifferentialMismatches: 0,
      providedWitnessClasses: ["multi-segment-init", "guard-page-wraparound"],
    },
  });
  assert.equal(ssTaut.ok, true);
  assert.equal(ssTaut.admitted, false);
  assert.equal(ssTaut.verdict.status, "rejected-tautological-postcondition");
  const ssPass = ffi.specEvaluateSoundness({
    extensions: [ssExt],
    claim: {
      targetId: "wasm-sandbox",
      premiseWitnessCount: 3,
      uninhabitedPremises: [],
      mutantRefutationCount: 4,
      hostDifferentialMismatches: 0,
      providedWitnessClasses: ["multi-segment-init", "guard-page-wraparound"],
    },
  });
  assert.equal(ssPass.ok, true);
  assert.equal(ssPass.admitted, true);
  assert.equal(ssPass.verdict.status, "admitted-non-vacuous");

  // 28th export: Declarative POO Mixin Composition (60-70% Base + Optional Mixins + 30-40% Specialization)
  const pmBaseA = {
    baseId: "base-concurrency",
    description: "60-70% language-agnostic concurrency backbone.",
    prototype: {
      $sealed: ["atomicFailClosed"],
      $min: { minScalePoints: 2 },
      atomicFailClosed: true,
      minScalePoints: 2,
      "activeInvariants+": ["atomic-fault-framing"],
    },
  };
  const pmMixinNi = {
    mixinId: "mixin-non-interference",
    description: "2-safety cross-principal isolation.",
    whenToAdopt: "Adopt for shared multi-principal state.",
    reasoningPrompts: ["Which state is principal-scoped vs shared?"],
    mandatoryTriggers: ["multi-principal-state"],
    requiredSlots: ["lowEquivalence", "isolationTheorem"],
    guideTemplate: {
      mode: "adopted",
      reasoning: "<why 2-safety isolation applies>",
      boundSlots: { lowEquivalence: "<public projection>", isolationTheorem: "<NI proof>" },
    },
    prototype: { "activeInvariants+": ["two-safety-ni"] },
  };
  const pmMixinMig = {
    mixinId: "mixin-state-migration",
    description: "Persistent schema upgrade preservation.",
    whenToAdopt: "Adopt when persistent state migrates across versions.",
    reasoningPrompts: ["Does state cross schema versions?"],
    mandatoryTriggers: ["versioned-schema"],
    requiredSlots: ["migrationMap"],
    guideTemplate: {
      mode: "adopted",
      reasoning: "<why state migration applies>",
      boundSlots: { migrationMap: "<upgrade fn>" },
    },
    prototype: { "activeInvariants+": ["migration-soundness"] },
  };
  const pmBare = ffi.mixinComposeAndEvaluate({
    projectId: "demo-bare",
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi],
    selectedBases: ["base-concurrency"],
    observedTriggers: ["multi-principal-state"],
    mixinDecisions: { "mixin-non-interference": false },
  });
  assert.equal(pmBare.ok, false);
  const pmMiss = ffi.mixinComposeAndEvaluate({
    projectId: "demo-miss",
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi],
    selectedBases: ["base-concurrency"],
    observedTriggers: ["multi-principal-state"],
    mixinDecisions: {
      "mixin-non-interference": {
        mode: "adopted",
        reasoning: "Multi-tenant cache requires strict cross-principal isolation.",
        boundSlots: { lowEquivalence: "tenantIdEq" },
      },
    },
  });
  assert.equal(pmMiss.ok, true);
  assert.equal(pmMiss.admitted, false);
  assert.equal(pmMiss.verdict.mixinVerdicts[0].status, "rejected-unbound-slots");
  assert.deepEqual(pmMiss.verdict.mixinVerdicts[0].missingSlots, ["isolationTheorem"]);
  const pmPass = ffi.mixinComposeAndEvaluate({
    projectId: "demo-ok",
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi, pmMixinMig],
    selectedBases: ["base-concurrency"],
    observedTriggers: ["multi-principal-state"],
    mixinDecisions: {
      "mixin-non-interference": {
        mode: "adopted",
        reasoning: "Multi-tenant cache requires strict cross-principal isolation.",
        boundSlots: { lowEquivalence: "tenantIdEq", isolationTheorem: "tenant_ni_theorem" },
      },
    },
    specialization: { minScalePoints: 4, "activeInvariants+": ["project-specific-lease"] },
  });
  assert.equal(pmPass.ok, true);
  assert.equal(pmPass.admitted, true);
  assert.deepEqual(pmPass.verdict.adoptedMixins, ["mixin-non-interference"]);
  assert.deepEqual(pmPass.verdict.deferredMixins, ["mixin-state-migration"]);

  // 29th export: Slot-Guided Monotonic Mixin Evolution (PrototypeMixin + SpecSoundness + Monotonic Retention)
  const geSoundOk = {
    targetId: "demo-guided",
    premiseWitnessCount: 2,
    uninhabitedPremises: [],
    mutantRefutationCount: 2,
    hostDifferentialMismatches: 0,
    providedWitnessClasses: [],
  };
  const geStep1 = ffi.evolutionStepGuidedMixin({
    prior: { generation: 0, inheritedBases: [], adoptedMixins: [] },
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi, pmMixinMig],
    proposal: {
      projectId: "demo-guided",
      selectedBases: ["base-concurrency"],
      observedTriggers: ["multi-principal-state"],
      mixinDecisions: {
        "mixin-non-interference": {
          mode: "adopted",
          reasoning: "Multi-tenant cache requires strict cross-principal isolation.",
          boundSlots: { lowEquivalence: "tenantIdEq", isolationTheorem: "tenant_ni_theorem" },
        },
      },
      soundnessClaim: geSoundOk,
    },
  });
  assert.equal(geStep1.ok, true);
  assert.equal(geStep1.committed, true);
  assert.equal(geStep1.nextState.generation, 1);
  // Attempting to drop adopted mixin in gen 2 fails closed with rejected-mixin-drop
  const geDropMixin = ffi.evolutionStepGuidedMixin({
    prior: geStep1.nextState,
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi, pmMixinMig],
    proposal: {
      projectId: "demo-guided",
      selectedBases: ["base-concurrency"],
      observedTriggers: [],
      mixinDecisions: {},
      soundnessClaim: geSoundOk,
    },
  });
  assert.equal(geDropMixin.ok, true);
  assert.equal(geDropMixin.committed, false);
  assert.equal(geDropMixin.verdict.status, "rejected-mixin-drop");

  // 30th & 31st exports: Declarative Reasoning Agenda Reflection + Parallel-Branch Mixin Reconciliation
  // (enforcing unified BaseContract capability anti-escape + PrototypeMixin + SpecSoundness)
  const capExt = {
    "requiredSlots+": ["engine"],
    slotSpecs: {
      engine: {
        whenToUse: "Enable external reasoning engine for multi-branch evolution.",
        mandatoryTriggers: ["adaptive-evolution"],
        requiredObligations: ["kernelDigest"],
        entrypoints: ["LeanPoo.Evolution.MixinReconciliation"],
        minimalTemplate: {
          mode: "enabled",
          rationale: "<why engine is needed>",
          targetHazards: ["<hazard>"],
          providedObligations: ["kernelDigest"],
        },
        hardChecksEnforced: ["no-omitted-slot", "no-bare-boolean-escape"],
      },
    },
  };
  const agendaResp = ffi.evolutionReflectAgenda({
    capabilityExtensions: [capExt],
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi, pmMixinMig],
    observedTriggers: ["adaptive-evolution", "multi-principal-state"],
  });
  assert.equal(agendaResp.ok, true);
  assert.equal(agendaResp.agenda.requiredCapabilitySlots.length, 1);
  assert.equal(agendaResp.agenda.requiredCapabilitySlots[0].mandatoryNow, true);
  assert.equal(agendaResp.agenda.triggeredMixins.length, 1);
  assert.equal(agendaResp.agenda.optionalMixins.length, 1);

  // Capability escape inside evolution step fails closed with capabilityGuides
  const geCapEscape = ffi.evolutionStepGuidedMixin({
    prior: { generation: 0, inheritedBases: [], adoptedMixins: [] },
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi, pmMixinMig],
    proposal: {
      projectId: "demo-cap-escape",
      capabilityExtensions: [capExt],
      capabilityDecisions: {},
      selectedBases: ["base-concurrency"],
      observedTriggers: ["adaptive-evolution", "multi-principal-state"],
      mixinDecisions: {
        "mixin-non-interference": {
          mode: "adopted",
          reasoning: "Multi-tenant cache requires strict cross-principal isolation.",
          boundSlots: { lowEquivalence: "tenantIdEq", isolationTheorem: "tenant_ni_theorem" },
        },
      },
      soundnessClaim: geSoundOk,
    },
  });
  assert.equal(geCapEscape.ok, true);
  assert.equal(geCapEscape.committed, false);
  assert.equal(geCapEscape.verdict.status, "rejected-capability-escape");
  assert.equal(geCapEscape.verdict.capabilityGuides.length, 1);

  const recOk = ffi.evolutionReconcileMixins({
    left: geStep1.nextState,
    right: {
      generation: 1,
      inheritedBases: ["base-concurrency"],
      adoptedMixins: [],
      mergedPrototype: geStep1.nextState.mergedPrototype,
    },
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi, pmMixinMig],
    proposal: {
      projectId: "demo-guided",
      capabilityExtensions: [capExt],
      leftCapabilityDecisions: {
        engine: {
          mode: "enabled",
          rationale: "Parallel branch reconciliation requires external reasoning engine supervision.",
          targetHazards: ["branch-regression"],
          providedObligations: ["kernelDigest"],
        },
      },
      rightCapabilityDecisions: {},
      observedTriggers: ["adaptive-evolution", "multi-principal-state"],
      leftMixinDecisions: {
        "mixin-non-interference": {
          mode: "adopted",
          reasoning: "Multi-tenant cache requires strict cross-principal isolation.",
          boundSlots: { lowEquivalence: "tenantIdEq", isolationTheorem: "tenant_ni_theorem" },
        },
      },
      rightMixinDecisions: {},
      mergedSpecialization: {},
      soundnessExtensions: [],
      soundnessClaim: geSoundOk,
    },
  });
  assert.equal(recOk.ok, true);
  assert.equal(recOk.committed, true);
  assert.equal(recOk.mergedState.generation, 2);

  // 32nd FFI: Project-Adaptive Scope (0-base bespoke project allowed when triggers covered; uncovered trigger fails closed)
  const asUncovered = ffi.evolutionEvaluateAdaptiveScope({
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi, pmMixinMig],
    proposal: {
      projectId: "bespoke-0base",
      capabilityExtensions: [capExt],
      capabilityDecisions: {
        engine: {
          mode: "enabled",
          rationale: "Bespoke adaptive verification requires external engine supervision.",
          targetHazards: ["floor-weakening"],
          providedObligations: ["kernelDigest"],
        },
      },
      selectedBases: [],
      observedTriggers: ["adaptive-evolution", "bespoke-weak-memory"],
      mixinDecisions: {},
      specialization: { "activeInvariants+": ["custom-rob-order"] },
      soundnessClaim: geSoundOk,
      specializedCoverages: [],
    },
  });
  assert.equal(asUncovered.ok, true);
  assert.equal(asUncovered.admitted, false);
  assert.equal(asUncovered.verdict.status, "rejected-uncovered-triggers");
  assert.deepEqual(asUncovered.verdict.uncoveredTriggers, ["bespoke-weak-memory"]);

  const asCovered = ffi.evolutionEvaluateAdaptiveScope({
    baseCatalog: [pmBaseA],
    mixinCatalog: [pmMixinNi, pmMixinMig],
    prior: { generation: 1, inheritedBases: [], adoptedMixins: [] },
    priorBindings: {},
    proposal: {
      projectId: "bespoke-0base",
      capabilityExtensions: [capExt],
      capabilityDecisions: {
        engine: {
          mode: "enabled",
          rationale: "Bespoke adaptive verification requires external engine supervision.",
          targetHazards: ["floor-weakening"],
          providedObligations: ["kernelDigest"],
        },
      },
      selectedBases: [],
      observedTriggers: ["adaptive-evolution", "bespoke-weak-memory"],
      mixinDecisions: {},
      specialization: { "activeInvariants+": ["custom-rob-order"] },
      soundnessClaim: geSoundOk,
      specializedCoverages: [
        {
          trigger: "bespoke-weak-memory",
          specializedInvariant: "custom-rob-order",
          proofRef: "OooCpu.commit_refines_weak_memory",
        },
      ],
    },
  });
  assert.equal(asCovered.ok, true);
  assert.equal(asCovered.admitted, true);
  assert.equal(asCovered.verdict.inheritedBaseCount, 0);
  assert.equal(asCovered.verdict.specializedBindingCount, 1);

  // 33rd FFI: Kernel-Certified Proof-Certificate Transfer & Selective Re-Verification Gate
  const ctPriorLedger = [
    {
      obligationId: "base-alpha",
      kind: "base",
      bindingDigest: "sha256:base-alpha-v1",
      theoremRef: "Proj.BaseAlpha.sound",
      kernelHash: "lean4-kernel:abc111",
    },
    {
      obligationId: "mixin-ni",
      kind: "mixin",
      bindingDigest: "sha256:mix-ni-v1",
      theoremRef: "Proj.MixinNi.sound",
      kernelHash: "lean4-kernel:abc222",
    },
  ];
  const ctDiff = {
    fromGeneration: 1,
    toGeneration: 2,
    preservedBases: ["base-alpha"],
    invalidatedBases: [],
    newlyRequiredBases: [],
    preservedMixins: ["mixin-ni"],
    invalidatedMixins: ["mixin-mig"],
    newlyRequiredMixins: [],
  };
  const ctStale = ffi.evolutionEvaluateCertificateTransfer({
    projectId: "cert-transfer-test",
    fromGeneration: 1,
    toGeneration: 2,
    priorLedger: ctPriorLedger,
    obligationDiff: ctDiff,
    bindingDigests: {
      "base-alpha": "sha256:base-alpha-v1",
      "mixin-ni": "sha256:mix-ni-FORGED",
      "mixin-mig": "sha256:mix-mig-v2",
    },
    reproofReceipts: [],
  });
  assert.equal(ctStale.ok, true);
  assert.equal(ctStale.admitted, false);
  assert.equal(ctStale.verdict.status, "rejected-stale-certificate");
  assert.equal(ctStale.verdict.nextLedger.length, 0);

  const ctMissing = ffi.evolutionEvaluateCertificateTransfer({
    projectId: "cert-transfer-test",
    fromGeneration: 1,
    toGeneration: 2,
    priorLedger: ctPriorLedger,
    obligationDiff: ctDiff,
    bindingDigests: {
      "base-alpha": "sha256:base-alpha-v1",
      "mixin-ni": "sha256:mix-ni-v1",
      "mixin-mig": "sha256:mix-mig-v2",
    },
    reproofReceipts: [
      {
        obligationId: "mixin-mig",
        kind: "mixin",
        bindingDigest: "sha256:mix-mig-v2",
        theoremRef: "Proj.MixinMig.vacuous",
        kernelHash: "lean4-kernel:def333",
        soundnessAdmitted: false,
      },
    ],
  });
  assert.equal(ctMissing.ok, true);
  assert.equal(ctMissing.admitted, false);
  assert.equal(ctMissing.verdict.status, "rejected-missing-reproof");

  const ctOk = ffi.evolutionEvaluateCertificateTransfer({
    projectId: "cert-transfer-test",
    fromGeneration: 1,
    toGeneration: 2,
    priorLedger: ctPriorLedger,
    obligationDiff: ctDiff,
    bindingDigests: {
      "base-alpha": "sha256:base-alpha-v1",
      "mixin-ni": "sha256:mix-ni-v1",
      "mixin-mig": "sha256:mix-mig-v2",
    },
    reproofReceipts: [
      {
        obligationId: "mixin-mig",
        kind: "mixin",
        bindingDigest: "sha256:mix-mig-v2",
        theoremRef: "Proj.MixinMig.sound_v2",
        kernelHash: "lean4-kernel:def333",
        soundnessAdmitted: true,
      },
    ],
  });
  assert.equal(ctOk.ok, true);
  assert.equal(ctOk.admitted, true);
  assert.equal(ctOk.verdict.status, "admitted");
  assert.deepEqual(ctOk.verdict.transferredObligations, ["base-alpha", "mixin-ni"]);
  assert.deepEqual(ctOk.verdict.reprovedObligations, ["mixin-mig"]);
  assert.equal(ctOk.verdict.nextLedger.length, 3);

  // 34th C11/Bun FFI: Atomic Cross-Generation Transition Certifier
  const cgCapExt = {
    "requiredSlots+": ["reasoner-a"],
    slotSpecs: {
      "reasoner-a": {
        whenToUse: "Enable primary deductive reasoner on state transitions.",
        mandatoryTriggers: ["state-transition"],
        requiredObligations: ["record-lineage"],
        entrypoints: ["LeanPoo.Evolution"],
        minimalTemplate: {
          mode: "enabled",
          rationale: "<why reasoner-a is needed>",
          targetHazards: ["<hazard>"],
          providedObligations: ["record-lineage"],
        },
        hardChecksEnforced: ["no-omitted-slot"],
      },
    },
  };
  const cgBaseCatalog = [
    {
      baseId: "base-alpha",
      description: "Generic base prototype",
      prototype: {
        $sealed: ["atomicCommit"],
        atomicCommit: true,
        "activeInvariants+": ["alpha-core"],
      },
    },
  ];
  const cgMixinCatalog = [
    {
      mixinId: "mixin-ni",
      description: "Non-interference mixin",
      whenToAdopt: "Domain isolation",
      mandatoryTriggers: ["domain-isolation"],
      requiredSlots: ["securityLattice"],
      reasoningPrompts: ["Name the lattice."],
      guideTemplate: {
        mode: "adopted",
        reasoning: "<why non-interference is needed>",
        boundSlots: { securityLattice: "<lattice>" },
      },
      prototype: { "activeInvariants+": ["ni-preserved"] },
    },
    {
      mixinId: "mixin-mig",
      description: "Migration witness mixin",
      whenToAdopt: "Schema upgrade",
      mandatoryTriggers: ["schema-upgrade"],
      requiredSlots: ["migrationWitness"],
      reasoningPrompts: ["Provide upgrade witness."],
      guideTemplate: {
        mode: "adopted",
        reasoning: "<why migration witness is needed>",
        boundSlots: { migrationWitness: "<witness>" },
      },
      prototype: { "activeInvariants+": ["mig-witness"] },
    },
  ];
  const cgNiV1 = {
    mode: "adopted",
    reasoning: "Domain isolation active with lattice L0.",
    boundSlots: { securityLattice: "L0" },
  };
  const cgMigV2 = {
    mode: "adopted",
    reasoning: "Schema upgrade witness W2 verified.",
    boundSlots: { migrationWitness: "W2" },
  };
  const cgBaseReq = {
    builtInCapabilitySlots: ["reasoner-a"],
    builtInCapabilityExtensions: [cgCapExt],
    baseCatalog: cgBaseCatalog,
    mixinCatalog: cgMixinCatalog,
    prior: {
      generation: 1,
      inheritedBases: ["base-alpha"],
      adoptedMixins: ["mixin-ni"],
      mergedPrototype: { activeInvariants: ["alpha-core", "ni-preserved"] },
    },
    priorBindings: { "mixin-ni": cgNiV1 },
    priorLedger: [
      {
        obligationId: "base-alpha",
        kind: "base",
        bindingDigest: "sha256:alpha-v1",
        theoremRef: "Proj.Alpha.v1",
        kernelHash: "lean4:k1",
      },
      {
        obligationId: "mixin-ni",
        kind: "mixin",
        bindingDigest: "sha256:ni-v1",
        theoremRef: "Proj.Ni.v1",
        kernelHash: "lean4:k1",
      },
    ],
    proposal: {
      projectId: "cross-gen-cabi",
      capabilityExtensions: [],
      capabilityDecisions: {
        "reasoner-a": {
          mode: "enabled",
          rationale: "Enabled reasoner with full lineage tracking.",
          targetHazards: ["floor-weakening"],
          providedObligations: ["record-lineage"],
        },
      },
      selectedBases: ["base-alpha"],
      observedTriggers: ["state-transition", "domain-isolation", "schema-upgrade"],
      verifiedTheorems: [],
      mixinDecisions: { "mixin-ni": cgNiV1, "mixin-mig": cgMigV2 },
      specialization: { "activeInvariants+": ["spec-v2"] },
      soundnessExtensions: [],
      soundnessClaim: {
        targetId: "cross-gen-cabi",
        premiseWitnessCount: 2,
        uninhabitedPremises: [],
        mutantRefutationCount: 2,
        hostDifferentialMismatches: 0,
        providedWitnessClasses: [],
      },
      baseTriggerCoverage: [{ baseId: "base-alpha", coveredTriggers: ["state-transition"] }],
      specializedCoverages: [],
    },
    bindingDigests: {
      "base-alpha": "sha256:alpha-v1",
      "mixin-ni": "sha256:ni-v1",
      "mixin-mig": "sha256:mig-v2",
    },
    reproofReceipts: [
      {
        obligationId: "mixin-mig",
        kind: "mixin",
        bindingDigest: "sha256:mig-v2",
        theoremRef: "Proj.Mig.v2",
        kernelHash: "lean4:k2",
        soundnessAdmitted: true,
      },
    ],
  };

  // (a) Built-in slot override fails closed atomically
  const cgcOverride = ffi.evolutionCertifyGenerationTransition({
    ...cgBaseReq,
    proposal: {
      ...cgBaseReq.proposal,
      capabilityExtensions: [{ slotSpecs: { "reasoner-a": {} } }],
    },
  });
  assert.equal(cgcOverride.ok, true);
  assert.equal(cgcOverride.certified, false);
  assert.equal(cgcOverride.verdict.status, "rejected-builtin-slot-override");
  assert.equal(cgcOverride.verdict.nextLedger.length, 0);

  // (b) Missing reproof on kernel-computed newlyRequired mixin-mig fails closed
  const cgcMissing = ffi.evolutionCertifyGenerationTransition({
    ...cgBaseReq,
    reproofReceipts: [],
  });
  assert.equal(cgcMissing.ok, true);
  assert.equal(cgcMissing.certified, false);
  assert.equal(cgcMissing.verdict.status, "rejected-certificate-transfer");
  assert.equal(cgcMissing.verdict.nextLedger.length, 0);

  // (c) Full atomic Gen 1 -> Gen 2 closure succeeds with 3 certified nextLedger entries
  const cgcOk = ffi.evolutionCertifyGenerationTransition(cgBaseReq);
  assert.equal(cgcOk.ok, true);
  assert.equal(cgcOk.certified, true);
  assert.equal(cgcOk.verdict.status, "certified");
  assert.equal(cgcOk.verdict.nextState.generation, 2);
  assert.equal(cgcOk.verdict.nextLedger.length, 3);

  // 35th export: Inductive Multi-Generation Transition Chain & Ledger Continuity Certifier
  const tcGenesis = cgBaseReq.priorLedger;
  const tcGen2Ledger = cgcOk.verdict.nextLedger;
  const tcGen3Ledger = [
    tcGen2Ledger[0],
    {
      obligationId: "mixin-ni",
      kind: "mixin",
      bindingDigest: "sha256:ni-v3",
      theoremRef: "Proj.Ni.v3",
      kernelHash: "lean4:k3",
    },
    tcGen2Ledger[2],
  ];
  const tcStep1 = {
    fromGeneration: 1,
    toGeneration: 2,
    status: "certified",
    priorLedger: tcGenesis,
    nextLedger: tcGen2Ledger,
    transferredObligations: ["base-alpha", "mixin-ni"],
    reprovedObligations: ["mixin-mig"],
    inheritedBases: ["base-alpha"],
    adoptedMixins: ["mixin-ni", "mixin-mig"],
  };
  const tcStep2 = {
    fromGeneration: 2,
    toGeneration: 3,
    status: "certified",
    priorLedger: tcGen2Ledger,
    nextLedger: tcGen3Ledger,
    transferredObligations: ["base-alpha", "mixin-mig"],
    reprovedObligations: ["mixin-ni"],
    inheritedBases: ["base-alpha"],
    adoptedMixins: ["mixin-ni", "mixin-mig"],
  };
  // (a) Inter-hop ledger tampering (dropping mixin-mig before hop 2) fails closed
  const tcTamper = ffi.evolutionVerifyTransitionChain({
    projectId: "chain-cabi",
    genesisGeneration: 1,
    genesisLedger: tcGenesis,
    steps: [tcStep1, { ...tcStep2, priorLedger: tcGenesis }],
  });
  assert.equal(tcTamper.ok, true);
  assert.equal(tcTamper.certified, false);
  assert.equal(tcTamper.verdict.status, "rejected-ledger-tamper");
  assert.equal(tcTamper.verdict.firstBreak.hopIndex, 1);
  assert.equal(tcTamper.verdict.finalLedger.length, 0);

  // (b) Forged unprovenanced entry in nextLedger fails closed
  const tcUnprov = ffi.evolutionVerifyTransitionChain({
    projectId: "chain-cabi",
    genesisGeneration: 1,
    genesisLedger: tcGenesis,
    steps: [
      tcStep1,
      {
        ...tcStep2,
        nextLedger: [
          ...tcGen3Ledger,
          {
            obligationId: "mixin-ghost",
            kind: "mixin",
            bindingDigest: "sha256:ghost",
            theoremRef: "Proj.Ghost",
            kernelHash: "lean4:k9",
          },
        ],
      },
    ],
  });
  assert.equal(tcUnprov.ok, true);
  assert.equal(tcUnprov.certified, false);
  assert.equal(tcUnprov.verdict.status, "rejected-unprovenanced-entry");
  assert.equal(tcUnprov.verdict.firstBreak.hopIndex, 1);

  // (c) Clean Gen 1 -> Gen 2 -> Gen 3 chain certifies with full provenance
  const tcOk = ffi.evolutionVerifyTransitionChain({
    projectId: "chain-cabi",
    genesisGeneration: 1,
    genesisLedger: tcGenesis,
    steps: [tcStep1, tcStep2],
  });
  assert.equal(tcOk.ok, true);
  assert.equal(tcOk.certified, true);
  assert.equal(tcOk.verdict.status, "certified");
  assert.equal(tcOk.verdict.finalGeneration, 3);
  assert.equal(tcOk.verdict.hopCount, 2);
  assert.equal(tcOk.verdict.provenanceAttestedCount, 3);
  assert.equal(tcOk.verdict.finalLedger.length, 3);

  console.log("BUN_FFI_EVOLUTION_CABI_OK");
} finally {
  ffi.close();
}
