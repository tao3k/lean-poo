/*
 * SPDX-FileCopyrightText: 2026 tao3k team and Contributors
 * SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
 *
 * Plain C11 String-ABI Header for Universal `LeanPoo` In-Process FFI
 * (`include/leanpoo_cabi.h`).
 *
 * Requires NO `<lean/lean.h>` and NO `lean_object*` refcounting on the caller
 * side, enabling zero-CLI in-process calls from Bun (`bun:ffi`), Node, Python
 * (`ctypes`), Rust (`libloading`), Go (`cgo`), and Gerbil Scheme across Quint,
 * Business, and Evolution control planes.
 *
 * Ownership contract:
 * - Every `const char *` argument is borrowed for the duration of the call
 *   (`NULL` is treated as `""`).
 * - Every returned `char *` is heap-allocated UTF-8 owned by the caller and
 *   MUST be released via `leanpoo_cabi_free`.
 */

#ifndef LEANPOO_CABI_H
#define LEANPOO_CABI_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Initialize the Lean runtime and LeanPoo module graph once (idempotent, MT-safe).
 * Returns 1 on success, 0 on failure. Automatically called by every entry point. */
int leanpoo_cabi_init(void);

/* Monotonic ABI version exported by `LeanPoo.FFI.Exports`. */
uint32_t leanpoo_cabi_abi_version(void);

/* Release a UTF-8 buffer returned by any `leanpoo_cabi_*` function. */
void leanpoo_cabi_free(char *ptr);

/* 128-bit `CodeSubject` attestation digest over arbitrary payload bytes. */
char *leanpoo_cabi_hash128(const char *payload);

/* Universal Quint IR structural feature extraction (`QntIrFeatures` JSON). */
char *leanpoo_cabi_quint_extract_features(
    const char *ir_json,
    const char *module_name);

/* Universal frame-aware Quint IR static effect audit (`IrAuditFinding[]` JSON). */
char *leanpoo_cabi_quint_audit_ir(
    const char *ir_json,
    const char *audit_policy_json,
    const char *module_name);

/* Universal C3/C4 JSON-POO `QuintSuitePolicy` materialization with optional overlay. */
char *leanpoo_cabi_quint_materialize_policy(
    const char *base_policy_json,
    const char *overlay_json);

/* Universal ITF counterexample trace parser, per-step state diffs, and
 * `leanpoo.counterexample.v1` witness export. */
char *leanpoo_cabi_quint_parse_itf(
    const char *itf_json,
    const char *property_name,
    const char *backend_name);

/* Universal multi-backend orchestration planner (`OrchestrationPlan` JSON)
 * driven by extracted Quint IR features and dynamic `OrchestratorConfig` JSON. */
char *leanpoo_cabi_quint_plan_orchestration(
    const char *ir_json,
    const char *config_json,
    const char *module_name);

/* Business-domain convenience wrapper materializing the default business
 * strategy prototype with an optional Agent JSON overlay. */
char *leanpoo_cabi_business_materialize_strategy(const char *overlay_json);

/* Fail-closed `leanpoo.counterexample.v1` schema admission (`1` valid, `0` rejected). */
uint8_t leanpoo_cabi_business_validate_counterexample(const char *cx_json);

/* Zero-CLI in-process Evolution Control-Plane C11 FFI (`LeanPoo.FFI.EvolutionExports`). */
char *leanpoo_cabi_evolution_eval_overlay(const char *req_json);
char *leanpoo_cabi_evolution_eval_overlay_chain(const char *req_json);
char *leanpoo_cabi_evolution_admit_overlay_edge(const char *req_json);
char *leanpoo_cabi_evolution_admit_crossover(const char *req_json);
char *leanpoo_cabi_evolution_admit_overlay_crossover(const char *req_json);
char *leanpoo_cabi_evolution_verify_graph(const char *graph_json);

/* Dynamic C3/C4 Prototype Registry & Variant Algebra C11 FFI
 * (`LeanPoo.Evolution.AdaptiveRegistry`, `LeanPoo.Evolution.VariantAlgebra`). */
char *leanpoo_cabi_evolution_register_prototype(const char *req_json);
char *leanpoo_cabi_evolution_materialize_prototype(const char *req_json);
char *leanpoo_cabi_evolution_admit_registry_edge(const char *req_json);
char *leanpoo_cabi_evolution_expand_variants(const char *req_json);
char *leanpoo_cabi_evolution_admit_registry_crossover(const char *req_json);

/* Atomic Variant-Sweep Admission, Monotonic Sealing & Registry Reflection
 * (`LeanPoo.Evolution.SweepAdmission`). */
char *leanpoo_cabi_evolution_seal_registry_prototype(const char *req_json);
char *leanpoo_cabi_evolution_registry_summary(const char *reg_json);
char *leanpoo_cabi_evolution_admit_registry_sweep(const char *req_json);

/* Monotonic Registry Refinement, Tamper-Evident Lineage Certificates &
 * Reasoning-Evolution Context (`LeanPoo.Evolution.LineageAudit`). */
char *leanpoo_cabi_evolution_verify_registry_refinement(const char *req_json);
char *leanpoo_cabi_evolution_lineage_certificate(const char *req_json);
char *leanpoo_cabi_evolution_reasoning_context(const char *req_json);

/* Open Reasoning-Evolution Proposal & Structured Feedback Protocol
 * (`LeanPoo.Evolution.ReasoningProtocol`). */
char *leanpoo_cabi_evolution_apply_reasoning_proposal(const char *req_json);

/* Open Multi-Proposal Transactional Sessions, Checkpoints, Reconciliation &
 * Proved Release Gates (`LeanPoo.Evolution.Transaction`,
 * `LeanPoo.Evolution.Checkpoint`, `LeanPoo.Evolution.Reconciliation`,
 * `LeanPoo.Evolution.ReleaseGate`). */
char *leanpoo_cabi_evolution_apply_proposal_batch(const char *req_json);
char *leanpoo_cabi_evolution_verify_trajectory_replay(const char *req_json);
char *leanpoo_cabi_evolution_checkpoint(const char *req_json);
char *leanpoo_cabi_evolution_diff_checkpoints(const char *req_json);
char *leanpoo_cabi_evolution_reconcile_checkpoints(const char *req_json);
char *leanpoo_cabi_evolution_evaluate_release_gate(const char *req_json);
char *leanpoo_cabi_evolution_reconcile_and_gate(const char *req_json);

/* Declarative, Functional Capability Gate (`LeanPoo.Verification.CapabilityGate`). */
char *leanpoo_cabi_capability_evaluate_gate(const char *req_json);

/* Constructive Non-Vacuity & Specification Soundness (`LeanPoo.Verification.SpecSoundness`). */
char *leanpoo_cabi_spec_evaluate_soundness(const char *req_json);

/* Declarative POO Mixin Composition & Slot Reasoning (`LeanPoo.Verification.PrototypeMixin`). */
char *leanpoo_cabi_mixin_compose_and_evaluate(const char *req_json);

/* Slot-Guided Monotonic Mixin Evolution (`LeanPoo.Evolution.MixinEvolution`). */
char *leanpoo_cabi_evolution_step_guided_mixin(const char *req_json);

/* Declarative Reasoning Agenda Reflection & Parallel-Branch Mixin Reconciliation
   (`LeanPoo.Evolution.MixinReconciliation`). */
char *leanpoo_cabi_evolution_reflect_agenda(const char *req_json);
char *leanpoo_cabi_evolution_reconcile_mixins(const char *req_json);

/* Project-Adaptive Specialization Coverage & Cross-Generation Proof-Repair
   Impact Analysis (`LeanPoo.Evolution.AdaptiveSpecialization`). */
char *leanpoo_cabi_evolution_evaluate_adaptive_scope(const char *req_json);

/* Kernel-Certified Proof-Certificate Transfer & Selective Re-Verification Gate
   (`LeanPoo.Evolution.CertificateTransfer`). */
char *leanpoo_cabi_evolution_evaluate_certificate_transfer(const char *req_json);

/* Indivisible Atomic Cross-Generation Transition Certifier
   (`LeanPoo.Evolution.CrossGenerationClosure`). */
char *leanpoo_cabi_evolution_certify_generation_transition(const char *req_json);

/* Inductive Multi-Generation Transition Chain & Ledger Continuity Certifier
   (`LeanPoo.Evolution.TransitionChainAudit`). */
char *leanpoo_cabi_evolution_verify_transition_chain(const char *req_json);

#ifdef __cplusplus
}
#endif

#endif /* LEANPOO_CABI_H */
