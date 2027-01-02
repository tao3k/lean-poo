/*
 * SPDX-FileCopyrightText: 2026 tao3k team and Contributors
 * SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
 *
 * Plain C11 String-ABI Shared Library Shim for Universal `LeanPoo` + Quint FFI
 * (`ffi/leanpoo_cabi.c`).
 *
 * Wraps Lean 4's `lean_object*` ABI (`libLeanPoo_LeanPoo`) behind a minimal,
 * thread-safe, `const char *` -> `char *` C11 interface so external hosts
 * (Bun `bun:ffi`, Node, Python `ctypes`, Rust, Go, Gerbil) can invoke
 * `LeanPoo`'s kernel-verified IR/ITF/Policy/Strategy engines directly in-process
 * with ZERO CLI process spawning and ZERO `<lean/lean.h>` dependency.
 */

#include "leanpoo_cabi.h"

#include <lean/lean.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_io_mark_end_initialization(void);

extern lean_object *initialize_LeanPoo_LeanPoo(uint8_t builtin);

extern uint32_t leanpoo_ffi_abi_version;
extern lean_object *leanpoo_ffi_hash128_str(lean_object *payload);

extern lean_object *leanpoo_ffi_quint_extract_features(
    lean_object *ir_json,
    lean_object *module_name);
extern lean_object *leanpoo_ffi_quint_audit_ir(
    lean_object *ir_json,
    lean_object *audit_policy_json,
    lean_object *module_name);
extern lean_object *leanpoo_ffi_quint_materialize_policy(
    lean_object *base_policy_json,
    lean_object *overlay_json);
extern lean_object *leanpoo_ffi_quint_parse_itf(
    lean_object *itf_json,
    lean_object *property_name,
    lean_object *backend_name);
extern lean_object *leanpoo_ffi_quint_plan_orchestration(
    lean_object *ir_json,
    lean_object *config_json,
    lean_object *module_name);

extern lean_object *leanpoo_ffi_business_materialize_strategy(
    lean_object *overlay_json);
extern uint8_t leanpoo_ffi_business_validate_counterexample_json(
    lean_object *cx_json);

extern lean_object *leanpoo_ffi_evolution_eval_overlay(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_eval_overlay_chain(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_admit_overlay_edge(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_admit_crossover(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_admit_overlay_crossover(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_verify_graph(lean_object *graph_json);
extern lean_object *leanpoo_ffi_evolution_register_prototype(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_materialize_prototype(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_admit_registry_edge(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_expand_variants(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_admit_registry_crossover(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_seal_registry_prototype(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_registry_summary(lean_object *reg_json);
extern lean_object *leanpoo_ffi_evolution_admit_registry_sweep(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_verify_registry_refinement(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_lineage_certificate(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_reasoning_context(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_apply_reasoning_proposal(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_apply_proposal_batch(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_verify_trajectory_replay(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_checkpoint(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_diff_checkpoints(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_reconcile_checkpoints(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_evaluate_release_gate(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_reconcile_and_gate(lean_object *req_json);
extern lean_object *leanpoo_ffi_capability_evaluate_gate(lean_object *req_json);
extern lean_object *leanpoo_ffi_spec_evaluate_soundness(lean_object *req_json);
extern lean_object *leanpoo_ffi_mixin_compose_and_evaluate(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_step_guided_mixin(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_reflect_agenda(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_reconcile_mixins(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_evaluate_adaptive_scope(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_evaluate_certificate_transfer(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_certify_generation_transition(lean_object *req_json);
extern lean_object *leanpoo_ffi_evolution_verify_transition_chain(lean_object *req_json);

static pthread_once_t g_leanpoo_cabi_once = PTHREAD_ONCE_INIT;
static int g_leanpoo_cabi_ready = 0;
static __thread int tl_leanpoo_cabi_thread_ready = 0;

static void leanpoo_cabi_init_once(void) {
    lean_initialize_runtime_module();
    lean_object *res = initialize_LeanPoo_LeanPoo(1);
    if (!lean_io_result_is_error(res)) {
        lean_dec_ref(res);
        lean_io_mark_end_initialization();
        g_leanpoo_cabi_ready = 1;
        tl_leanpoo_cabi_thread_ready = 1;
    } else {
        lean_dec_ref(res);
        g_leanpoo_cabi_ready = 0;
    }
}

int leanpoo_cabi_init(void) {
    pthread_once(&g_leanpoo_cabi_once, leanpoo_cabi_init_once);
    if (!g_leanpoo_cabi_ready) {
        return 0;
    }
    if (!tl_leanpoo_cabi_thread_ready) {
        lean_initialize_thread();
        tl_leanpoo_cabi_thread_ready = 1;
    }
    return 1;
}

static char *leanpoo_cabi_dup_str(const char *src) {
    if (src == NULL) {
        src = "";
    }
    size_t n = strlen(src);
    char *out = (char *)malloc(n + 1);
    if (out == NULL) {
        return NULL;
    }
    memcpy(out, src, n + 1);
    return out;
}

static char *leanpoo_cabi_err_json(const char *msg) {
    const char *prefix = "{\"ok\":false,\"error\":\"";
    const char *suffix = "\"}";
    size_t n = strlen(prefix) + strlen(msg) + strlen(suffix);
    char *out = (char *)malloc(n + 1);
    if (out == NULL) {
        return NULL;
    }
    memcpy(out, prefix, strlen(prefix));
    memcpy(out + strlen(prefix), msg, strlen(msg));
    memcpy(out + strlen(prefix) + strlen(msg), suffix, strlen(suffix) + 1);
    return out;
}

static lean_object *leanpoo_cabi_mk_str(const char *s) {
    return lean_mk_string(s != NULL ? s : "");
}

static char *leanpoo_cabi_take_lean_str(lean_object *obj) {
    if (obj == NULL) {
        return leanpoo_cabi_err_json("null lean_object result");
    }
    char *copy = leanpoo_cabi_dup_str(lean_string_cstr(obj));
    lean_dec_ref(obj);
    return copy;
}

uint32_t leanpoo_cabi_abi_version(void) {
    if (!leanpoo_cabi_init()) {
        return 0u;
    }
    return leanpoo_ffi_abi_version;
}

void leanpoo_cabi_free(char *ptr) {
    free(ptr);
}

char *leanpoo_cabi_hash128(const char *payload) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_hash128_str(leanpoo_cabi_mk_str(payload)));
}

char *leanpoo_cabi_quint_extract_features(
    const char *ir_json,
    const char *module_name) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_quint_extract_features(
            leanpoo_cabi_mk_str(ir_json),
            leanpoo_cabi_mk_str(module_name)));
}

char *leanpoo_cabi_quint_audit_ir(
    const char *ir_json,
    const char *audit_policy_json,
    const char *module_name) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_quint_audit_ir(
            leanpoo_cabi_mk_str(ir_json),
            leanpoo_cabi_mk_str(audit_policy_json),
            leanpoo_cabi_mk_str(module_name)));
}

char *leanpoo_cabi_quint_materialize_policy(
    const char *base_policy_json,
    const char *overlay_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_quint_materialize_policy(
            leanpoo_cabi_mk_str(base_policy_json),
            leanpoo_cabi_mk_str(overlay_json)));
}

char *leanpoo_cabi_quint_parse_itf(
    const char *itf_json,
    const char *property_name,
    const char *backend_name) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_quint_parse_itf(
            leanpoo_cabi_mk_str(itf_json),
            leanpoo_cabi_mk_str(property_name),
            leanpoo_cabi_mk_str(backend_name)));
}

char *leanpoo_cabi_quint_plan_orchestration(
    const char *ir_json,
    const char *config_json,
    const char *module_name) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_quint_plan_orchestration(
            leanpoo_cabi_mk_str(ir_json),
            leanpoo_cabi_mk_str(config_json),
            leanpoo_cabi_mk_str(module_name)));
}

char *leanpoo_cabi_business_materialize_strategy(const char *overlay_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_business_materialize_strategy(
            leanpoo_cabi_mk_str(overlay_json)));
}

uint8_t leanpoo_cabi_business_validate_counterexample(const char *cx_json) {
    if (!leanpoo_cabi_init()) {
        return 0u;
    }
    return leanpoo_ffi_business_validate_counterexample_json(
        leanpoo_cabi_mk_str(cx_json));
}

char *leanpoo_cabi_evolution_eval_overlay(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_eval_overlay(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_eval_overlay_chain(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_eval_overlay_chain(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_admit_overlay_edge(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_admit_overlay_edge(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_admit_crossover(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_admit_crossover(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_admit_overlay_crossover(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_admit_overlay_crossover(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_verify_graph(const char *graph_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_verify_graph(leanpoo_cabi_mk_str(graph_json)));
}

char *leanpoo_cabi_evolution_register_prototype(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_register_prototype(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_materialize_prototype(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_materialize_prototype(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_admit_registry_edge(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_admit_registry_edge(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_expand_variants(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_expand_variants(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_admit_registry_crossover(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_admit_registry_crossover(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_seal_registry_prototype(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_seal_registry_prototype(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_registry_summary(const char *reg_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_registry_summary(leanpoo_cabi_mk_str(reg_json)));
}

char *leanpoo_cabi_evolution_admit_registry_sweep(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_admit_registry_sweep(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_verify_registry_refinement(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_verify_registry_refinement(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_lineage_certificate(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_lineage_certificate(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_reasoning_context(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_reasoning_context(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_apply_reasoning_proposal(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_apply_reasoning_proposal(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_apply_proposal_batch(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_apply_proposal_batch(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_verify_trajectory_replay(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_verify_trajectory_replay(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_checkpoint(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_checkpoint(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_diff_checkpoints(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_diff_checkpoints(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_reconcile_checkpoints(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_reconcile_checkpoints(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_evaluate_release_gate(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_evaluate_release_gate(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_reconcile_and_gate(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_reconcile_and_gate(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_capability_evaluate_gate(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_capability_evaluate_gate(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_spec_evaluate_soundness(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_spec_evaluate_soundness(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_mixin_compose_and_evaluate(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_mixin_compose_and_evaluate(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_step_guided_mixin(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_step_guided_mixin(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_reflect_agenda(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_reflect_agenda(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_reconcile_mixins(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_reconcile_mixins(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_evaluate_adaptive_scope(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_evaluate_adaptive_scope(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_evaluate_certificate_transfer(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_evaluate_certificate_transfer(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_certify_generation_transition(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_certify_generation_transition(leanpoo_cabi_mk_str(req_json)));
}

char *leanpoo_cabi_evolution_verify_transition_chain(const char *req_json) {
    if (!leanpoo_cabi_init()) {
        return leanpoo_cabi_err_json("leanpoo runtime initialization failed");
    }
    return leanpoo_cabi_take_lean_str(
        leanpoo_ffi_evolution_verify_transition_chain(leanpoo_cabi_mk_str(req_json)));
}
