/*
 * SPDX-FileCopyrightText: 2026 tao3k team and Contributors
 * SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
 *
 * Public Zero-Serialization Direct C11 Object & Scalar ABI Header for `LeanPoo`
 * (`include/leanpoo_ffi.h`).
 *
 * Exposes native `lean_object*` handles (promoted via `lean_mark_mt` to atomic
 * multi-threaded reference counting so handles can be shared across all Gambit
 * `-:pN` SMP worker pthreads and GC finalizers) alongside unboxed C scalars —
 * ZERO JSON AND ZERO BINARY SERIALIZATION!
 */

#ifndef LEANPOO_FFI_H
#define LEANPOO_FFI_H

#include <lean/lean.h>
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

extern void lean_initialize_thread(void);
extern uint32_t leanpoo_ffi_abi_version;
extern lean_object *initialize_LeanPoo_LeanPoo_FFI_Exports(uint8_t builtin);
extern uint8_t leanpoo_ffi_obl_affected64(uint64_t dep_mask, uint64_t touched_mask);
extern lean_object *leanpoo_ffi_u64_array_empty(size_t cap);
extern lean_object *leanpoo_ffi_u64_array_push(lean_object *arr, uint64_t mask);
extern uint64_t leanpoo_ffi_pending_mask64(lean_object *dep_masks, uint64_t touched_mask);
extern uint64_t leanpoo_ffi_close_pending64(
    uint64_t prev_cert_mask,
    uint64_t full_mask,
    uint64_t pending_mask,
    uint64_t discharged_mask);
extern lean_object *leanpoo_ffi_c3_graph_nil;
extern lean_object *leanpoo_ffi_c3_graph_cons(
    lean_object *name,
    lean_object *parents,
    lean_object *g);
extern lean_object *leanpoo_ffi_c3_graph_reverse(lean_object *g);
extern lean_object *leanpoo_ffi_c4_graph_of_c3(lean_object *g);
extern lean_object *leanpoo_ffi_c3_linearize(lean_object *g, lean_object *root);
extern uint32_t leanpoo_ffi_c4_error_code(lean_object *err);
extern lean_object *leanpoo_ffi_c4_error_node(lean_object *err);
extern lean_object *leanpoo_ffi_impact_nodes(lean_object *g, lean_object *changed);
extern lean_object *leanpoo_ffi_hash128_str(lean_object *payload);

/* Universal Zero-CLI Quint IR / ITF / Policy exports (`LeanPoo.FFI.QuintExports`). */
extern lean_object *initialize_LeanPoo_LeanPoo_FFI_QuintExports(uint8_t builtin);
extern lean_object *leanpoo_ffi_quint_emit(lean_object *spec);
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

static pthread_once_t g_leanpoo_once = PTHREAD_ONCE_INIT;
static int g_leanpoo_init_ok = 0;
static __thread int tl_leanpoo_thread_ready = 0;

static void leanpoo_global_init_once(void) {
    lean_object *res = initialize_LeanPoo_LeanPoo_FFI_Exports(1);
    if (!lean_io_result_is_error(res)) {
        lean_dec_ref(res);
        lean_io_mark_end_initialization();
        g_leanpoo_init_ok = 1;
        tl_leanpoo_thread_ready = 1;
    } else {
        lean_dec_ref(res);
        g_leanpoo_init_ok = 0;
    }
}

static inline int leanpoo_c_ensure_ready(void) {
    pthread_once(&g_leanpoo_once, leanpoo_global_init_once);
    if (!g_leanpoo_init_ok) return 0;
    if (!tl_leanpoo_thread_ready) {
        lean_initialize_thread();
        tl_leanpoo_thread_ready = 1;
    }
    return 1;
}

/* Mark any heap `lean_object*` escaping to host FFI handles as atomic MT-refcounted. */
static inline lean_object *leanpoo_c_export_handle(lean_object *o) {
    if (o != NULL && !lean_is_scalar(o)) {
        lean_mark_mt(o);
    }
    return o;
}

static inline void leanpoo_c_release_handle(lean_object *o) {
    if (o != NULL) {
        lean_dec(o);
    }
}

static inline uint32_t leanpoo_c_abi_version(void) {
    if (!leanpoo_c_ensure_ready()) return 0u;
    return leanpoo_ffi_abi_version;
}

static inline uint8_t leanpoo_c_obl_affected64(uint64_t dep_mask, uint64_t touched_mask) {
    if (!leanpoo_c_ensure_ready()) return 1u;
    return leanpoo_ffi_obl_affected64(dep_mask, touched_mask);
}

static inline uint64_t leanpoo_c_close_pending64(
    uint64_t prev_cert_mask,
    uint64_t full_mask,
    uint64_t pending_mask,
    uint64_t discharged_mask) {
    if (!leanpoo_c_ensure_ready()) return UINT64_C(0);
    return leanpoo_ffi_close_pending64(
        prev_cert_mask, full_mask, pending_mask, discharged_mask);
}

/* Persistent `Array UInt64` obligation table builders & O(1)-handle query */
static inline lean_object *leanpoo_c_u64_array_from_buf(const uint64_t *masks, size_t n) {
    if (!leanpoo_c_ensure_ready()) return NULL;
    lean_object *arr = leanpoo_ffi_u64_array_empty(n);
    for (size_t i = 0; i < n; ++i) {
        arr = leanpoo_ffi_u64_array_push(arr, masks[i]);
    }
    return leanpoo_c_export_handle(arr);
}

static inline uint64_t leanpoo_c_pending_mask64_handle(
    lean_object *arr_handle,
    uint64_t touched_mask) {
    if (!leanpoo_c_ensure_ready() || arr_handle == NULL) return ~UINT64_C(0);
    lean_inc(arr_handle);
    return leanpoo_ffi_pending_mask64(arr_handle, touched_mask);
}

/* Direct `List String` & `C3.Graph` / `C4.Graph` native constructors (zero codec!) */
static inline lean_object *leanpoo_c_str_list_nil(void) {
    leanpoo_c_ensure_ready();
    return lean_box(0);
}

static inline lean_object *leanpoo_c_str_list_cons(const char *s, lean_object *tail) {
    if (!leanpoo_c_ensure_ready()) return lean_box(0);
    lean_inc(tail);
    lean_object * node = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(node, 0, lean_mk_string(s));
    lean_ctor_set(node, 1, tail);
    return leanpoo_c_export_handle(node);
}

static inline int leanpoo_c_str_list_nonempty(lean_object *xs) {
    return (xs != NULL && !lean_is_scalar(xs) && lean_obj_tag(xs) == 1) ? 1 : 0;
}

static inline char *leanpoo_c_str_list_head(lean_object *xs) {
    return (char *)lean_string_cstr(lean_ctor_get(xs, 0));
}

static inline lean_object *leanpoo_c_str_list_tail(lean_object *xs) {
    lean_object *t = lean_ctor_get(xs, 1);
    lean_inc(t);
    return leanpoo_c_export_handle(t);
}

static inline lean_object *leanpoo_c_c3_graph_nil_handle(void) {
    if (!leanpoo_c_ensure_ready()) return lean_box(0);
    lean_inc(leanpoo_ffi_c3_graph_nil);
    return leanpoo_c_export_handle(leanpoo_ffi_c3_graph_nil);
}

static inline lean_object *leanpoo_c_c3_graph_cons_handle(
    const char *name,
    lean_object *parents_handle,
    lean_object *graph_handle) {
    if (!leanpoo_c_ensure_ready()) return lean_box(0);
    lean_inc(parents_handle);
    lean_inc(graph_handle);
    lean_object *g = leanpoo_ffi_c3_graph_cons(
        lean_mk_string(name), parents_handle, graph_handle);
    return leanpoo_c_export_handle(g);
}

static inline lean_object *leanpoo_c_c3_graph_reverse_handle(lean_object *graph_handle) {
    if (!leanpoo_c_ensure_ready()) return lean_box(0);
    lean_inc(graph_handle);
    return leanpoo_c_export_handle(leanpoo_ffi_c3_graph_reverse(graph_handle));
}

static inline lean_object *leanpoo_c_c4_graph_of_c3_handle(lean_object *c3_handle) {
    if (!leanpoo_c_ensure_ready()) return NULL;
    lean_inc(c3_handle);
    return leanpoo_c_export_handle(leanpoo_ffi_c4_graph_of_c3(c3_handle));
}

/* Direct `Except C4.Error (List String)` evaluation & projection */
static inline lean_object *leanpoo_c_c3_linearize_handle(
    lean_object *c3_handle,
    const char *root_cstr) {
    if (!leanpoo_c_ensure_ready()) return NULL;
    lean_inc(c3_handle);
    lean_object *res = leanpoo_ffi_c3_linearize(c3_handle, lean_mk_string(root_cstr));
    return leanpoo_c_export_handle(res);
}

static inline int leanpoo_c_except_is_ok(lean_object *ex) {
    return (ex != NULL && !lean_is_scalar(ex) && lean_obj_tag(ex) == 1) ? 1 : 0;
}

static inline lean_object *leanpoo_c_except_ok_list(lean_object *ex) {
    lean_object *xs = lean_ctor_get(ex, 0);
    lean_inc(xs);
    return leanpoo_c_export_handle(xs);
}

static inline uint32_t leanpoo_c_except_err_code(lean_object *ex) {
    lean_object *err = lean_ctor_get(ex, 0);
    lean_inc(err);
    return leanpoo_ffi_c4_error_code(err);
}

static inline lean_object *leanpoo_c_except_err_node_str(lean_object *ex) {
    lean_object *err = lean_ctor_get(ex, 0);
    lean_inc(err);
    return leanpoo_c_export_handle(leanpoo_ffi_c4_error_node(err));
}

static inline char *leanpoo_c_string_cstr(lean_object *s) {
    return (s != NULL && !lean_is_scalar(s)) ? (char *)lean_string_cstr(s) : (char *)"";
}

static inline lean_object *leanpoo_c_impact_nodes_handle(
    lean_object *c4_handle,
    lean_object *changed_list_handle) {
    if (!leanpoo_c_ensure_ready()) return lean_box(0);
    lean_inc(c4_handle);
    lean_inc(changed_list_handle);
    return leanpoo_c_export_handle(
        leanpoo_ffi_impact_nodes(c4_handle, changed_list_handle));
}

static inline lean_object *leanpoo_c_hash128_str_obj(const char *payload) {
    if (!leanpoo_c_ensure_ready()) return NULL;
    return leanpoo_c_export_handle(leanpoo_ffi_hash128_str(lean_mk_string(payload)));
}

#ifdef __cplusplus
}
#endif

#endif /* LEANPOO_FFI_H */
