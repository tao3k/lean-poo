set shell := ["bash", "-eu", "-c"]

# Lake owns incremental `.olean`/`.trace` caching and parallel compilation.
# `lakefile.toml` exports ONLY the public `LeanPoo` library (and `leanpoo-verify`)
# so downstream Lake consumers never have `Examples`/`Tests` roots hijacked.
# Internal dev targets (`Examples`, `Tests`, `Benchmarks`) live in `lakefile.dev.toml`.
lean := "lake --no-build env lean"
lake_dev := "lake -f lakefile.dev.toml"

default:
    @just --list

# Build the public LeanPoo library only (matching downstream Lake consumers).
build-lib:
    lake build LeanPoo

# Build the universal C11 string-ABI shared library (`libLeanPooCAbi.{dylib,so}`)
# for zero-CLI in-process FFI callers (Bun `bun:ffi`, Python `ctypes`, Rust, Go, Gerbil).
build-ffi:
    lake build LeanPoo:shared
    @lean_prefix="$(lean --print-prefix)"; \
      ext="so"; [ "$(uname -s)" = "Darwin" ] && ext="dylib"; \
      cc -O2 -fPIC -shared \
        -Iinclude -I"$lean_prefix/include" \
        ffi/leanpoo_cabi.c \
        -L.lake/build/lib -lLeanPoo_LeanPoo \
        -L"$lean_prefix/lib/lean" -lleanshared -lLake_shared \
        -Wl,-rpath,"$(pwd)/.lake/build/lib" \
        -Wl,-rpath,"$lean_prefix/lib/lean" \
        -o ".lake/build/lib/libLeanPooCAbi.$ext"

# Run the live zero-CLI Bun (`bun:ffi`) Evolution C11 ABI end-to-end verification.
check-ffi-evolution: build-ffi
    bun --no-install ffi/test_evolution_cabi.mjs

# Run the empirical CLI vs Zero-CLI Quint <-> libLeanPoo benchmark (requires `bun` + `quint`).
bench-quint-zero-cli: build-ffi
    bun --no-install ffi/bench_zero_cli.mjs

# Check the standalone source-owned C4 types via Lake's incremental cache.
check-types:
    lake build LeanPoo.C4.Types

# Fast incremental gate: public library + CLI + Tests (skips legacy POOF examples/benchmarks/docs).
check-fast:
    {{lake_dev}} build LeanPoo leanpoo-verify Tests

# Fast Business DSL, Challenge engine, Quint bridge, and Business examples gate.
check-business:
    {{lake_dev}} build \
        LeanPoo.Business.Interface \
        LeanPoo.Business.Combinators \
        LeanPoo.Business.Syntax \
        LeanPoo.Business.Projection \
        LeanPoo.Business.Metatheory \
        LeanPoo.Business.Quantitative \
        LeanPoo.Business.Concurrency \
        LeanPoo.Business.LockFreeSlot \
        LeanPoo.Business.ProtocolConcurrency \
        LeanPoo.Business.TieredDispatch \
        LeanPoo.Business.SpinlockSafepoint \
        LeanPoo.Business.SharedBitfield \
        LeanPoo.Evolution.Ratchet \
        LeanPoo.Evolution.Graph \
        LeanPoo.Evolution.OverlayBridge \
        LeanPoo.Evolution.JsonCodec \
        LeanPoo.Evolution.Frontier \
        LeanPoo.Evolution.PrototypeExtension \
        LeanPoo.Evolution.AdaptiveRegistry \
        LeanPoo.Evolution.VariantAlgebra \
        LeanPoo.Evolution.SweepAdmission \
        LeanPoo.Evolution.LineageAudit \
        LeanPoo.Evolution.ReasoningProtocol \
        LeanPoo.Evolution.Transaction \
        LeanPoo.Evolution.Checkpoint \
        LeanPoo.Evolution.Reconciliation \
        LeanPoo.Evolution \
        LeanPoo.Challenge.Contract \
        LeanPoo.Challenge.Hyperproperty \
        LeanPoo.Challenge.Inductive \
        LeanPoo.Challenge.Relational \
        LeanPoo.Challenge.Replay \
        LeanPoo.Challenge.StateMachine \
        LeanPoo.Challenge.StructuralProbe \
        LeanPoo.Challenge.Generators \
        LeanPoo.Challenge.ExecBridge \
        LeanPoo.Challenge.Refutation \
        LeanPoo.Challenge.Extensions \
        LeanPoo.Challenge.Audit \
        LeanPoo.Challenge.Synthesis \
        LeanPoo.Challenge.Oracle \
        LeanPoo.Challenge.Strengthening \
        LeanPoo.Challenge.Quantitative \
        LeanPoo.Challenge.Concurrency \
        LeanPoo.Challenge.ProtocolConcurrency \
        LeanPoo.Challenge.DispatchAndSafepoint \
        LeanPoo.Challenge.JsonFieldDiscipline \
        LeanPoo.Challenge.JsonHyperReplay \
        LeanPoo.Challenge.SurfaceModel \
        LeanPoo.Challenge.JsonSchedule \
        Tests.BusinessSyntax \
        Tests.ChallengePipeline \
        Tests.ChallengeSynthesis \
        Tests.ChallengeStrengthening \
        Tests.ChallengeQuantitative \
        Tests.ChallengeConcurrencyAndPareto \
        Tests.ChallengeProtocolConcurrency \
        Tests.ChallengeDispatchAndSafepoint \
        Tests.ChallengeHyperproperty \
        Tests.EvolutionGraph \
        Tests.EvolutionOverlayBridge \
        Tests.EvolutionFrontierAndFFI \
        Tests.EvolutionPrototypeExtension \
        Tests.EvolutionAdaptiveRegistry \
        Tests.EvolutionVariantAlgebra \
        Tests.EvolutionSweepAdmission \
        Tests.EvolutionLineageAudit \
        Tests.EvolutionReasoningProtocol \
        Tests.EvolutionTransaction \
        Tests.EvolutionCheckpoint \
        Tests.EvolutionReconciliation \
        Tests.EvolutionReleaseGate \
        Tests.CapabilityGate \
        Tests.SpecSoundness \
        Tests.PrototypeMixin \
        Tests.MixinEvolution \
        Tests.MixinReconciliation \
        Tests.AdaptiveSpecialization \
        Tests.CertificateTransfer \
        Tests.CrossGenerationClosure \
        Tests.TransitionChainAudit \
        Tests.ChallengeReplay \
        Tests.ChallengeJsonFieldDiscipline \
        Tests.ChallengeJsonHyperReplay \
        Tests.ChallengeStructuralAndExec \
        Tests.ChallengeSurfaceAndJson
    just check-business-examples

# Build and verify all positive Tests modules via Lake's native incremental cache.
check-tests:
    {{lake_dev}} build LeanPoo Tests

# Build and verify all root Examples modules via Lake's native incremental cache.
check-example:
    {{lake_dev}} build LeanPoo Examples

# Build and verify the decoupled Examples/Business standalone Lake consumer package.
check-business-examples:
    cd Examples/Business && lake build

# Verify the negative unbounded-body diagnostic times out within 1s (exit 124).
check-negative:
    lake build LeanPoo.Object.Debug
    just _check-negative

[private]
_check-negative:
    @debug_rc=0; timeout --signal=TERM --kill-after=1s 1s {{lean}} -M 2048 -T 10000000 Diagnostics/DebugUnboundedBody.lean >/dev/null 2>&1 || debug_rc=$?; test "$debug_rc" -eq 124

# Run verbose incremental / debug diagnostics on demand.
check-incremental verbose="false":
    lake build LeanPoo.Object.Debug LeanPoo.Proof.Revision LeanPoo.Proof.Runtime LeanPoo.Object.Lazy
    @if [ "{{verbose}}" = "true" ]; then LEANPOO_VERBOSE=1 timeout --signal=TERM --kill-after=3s 30s {{lean}} -M 2048 -T 10000000 Tests/IncrementalObject.lean; else {{lake_dev}} build Tests.IncrementalObject; fi

check-debug verbose="false": check-negative
    @if [ "{{verbose}}" = "true" ]; then LEANPOO_VERBOSE=1 timeout --signal=TERM --kill-after=3s 30s {{lean}} -M 2048 -T 10000000 Tests/DebugObject.lean; else {{lake_dev}} build Tests.DebugObject; fi

# Run Python audit/source-differential unit tests.
check-tools:
    python3 -m unittest discover -s tools/tests -p 'test_*.py'

# Parse every maintained Org document and verify the POOF audit receipt.
check-docs:
    @pids=(); \
      python3 tools/audit_poof.py --check & pids+=($!); \
      python3 -m unittest tools.tests.org_reader -v & pids+=($!); \
      python3 tools/check_docs.py & pids+=($!); \
      rc=0; for p in "${pids[@]}"; do wait "$p" || rc=1; done; exit "$rc"

# Execute the reviewed original Racket blocks and compare all 24 Lean observations.
check-poof-source racket="racket":
    python3 tools/poof_source_check.py --racket "{{racket}}" --compare-lean

# Build and execute compiled native benchmark/admission controls.
check-native:
    {{lake_dev}} build \
        indexedRegistryScale \
        scopedTransactionScale \
        keyIndexScale \
        cachedPreparationScale \
        contextSlotScale \
        resultIndexScale \
        dataflowObject
    just _check-native

[private]
_check-native:
    @pids=(); \
      just _check-native-registry & pids+=($!); \
      just _check-native-scoped & pids+=($!); \
      just _check-native-key-index & pids+=($!); \
      just _check-native-cached & pids+=($!); \
      just _check-native-context & pids+=($!); \
      just _check-native-result-index & pids+=($!); \
      just _check-native-dataflow & pids+=($!); \
      rc=0; for p in "${pids[@]}"; do wait "$p" || rc=1; done; exit "$rc"

# Complete local verification gate powered directly by Lake's native build cache.
check:
    {{lake_dev}} build \
        LeanPoo \
        leanpoo-verify \
        Tests \
        Examples \
        indexedRegistryScale \
        scopedTransactionScale \
        keyIndexScale \
        cachedPreparationScale \
        contextSlotScale \
        resultIndexScale \
        dataflowObject
    @pids=(); \
      just _check-negative & pids+=($!); \
      just _check-native & pids+=($!); \
      just check-business-examples & pids+=($!); \
      just check-tools & pids+=($!); \
      just check-docs & pids+=($!); \
      rc=0; for p in "${pids[@]}"; do wait "$p" || rc=1; done; exit "$rc"

# Build and verify everything.
build: check

# Remove generated Lean build artifacts.
clean:
    lake clean
    rm -rf Examples/Business/.lake

# Benchmarks
benchmark-declaration:
    lake build LeanPoo.Object.Schema
    {{lean}} --run Benchmarks/DeclarationScale.lean

benchmark-strict-definition:
    lake build LeanPoo.Object.StrictBuilder
    {{lean}} --run Benchmarks/StrictDefinitionScale.lean

benchmark-revision:
    lake build LeanPoo.Object.Resolve
    {{lean}} --run Benchmarks/RevisionScale.lean

benchmark-schema-merge:
    lake build LeanPoo.Object.Schema
    {{lean}} --run Benchmarks/SchemaMergeScale.lean

benchmark-c4:
    {{lake_dev}} build c4Scale
    timeout --signal=TERM --kill-after=3s 120s .lake/build/bin/c4Scale

benchmark-memoization:
    lake build LeanPoo.Object.Memo
    {{lean}} --run Benchmarks/MemoizationScale.lean
    {{lean}} --run Benchmarks/MemoizationChainScale.lean

benchmark-effective-methods:
    lake build LeanPoo.Object.MultimethodCombination
    {{lean}} --run Benchmarks/PreparedDispatchScale.lean

benchmark-inline-dispatch:
    lake build LeanPoo.Object.InlineDispatch
    {{lean}} --run Benchmarks/InlineDispatchScale.lean

benchmark-method-dictionary:
    lake build LeanPoo.Object.MethodDictionary
    {{lean}} --run Benchmarks/MethodDictionaryScale.lean

benchmark-layout:
    lake build LeanPoo.Object.Layout
    {{lean}} --run Benchmarks/LayoutScale.lean

benchmark-mutable-prototype:
    lake build LeanPoo.Prototype.Mutable
    {{lean}} --run Benchmarks/MutablePrototypeScale.lean

benchmark-dataflow:
    {{lake_dev}} build legacyThunkShapeScale dataflowShapeScale
    timeout --signal=TERM --kill-after=3s 120s .lake/build/bin/legacyThunkShapeScale
    timeout --signal=TERM --kill-after=3s 120s .lake/build/bin/dataflowShapeScale

# Native admission checks (no timing thresholds)
[private]
_check-native-registry:
    .lake/build/bin/indexedRegistryScale list 64 16 4 latest
    .lake/build/bin/indexedRegistryScale indexed 64 16 4 latest
    .lake/build/bin/indexedRegistryScale list 64 16 4 retained
    .lake/build/bin/indexedRegistryScale indexed 64 16 4 retained

[private]
_check-native-scoped:
    .lake/build/bin/scopedTransactionScale full outside 64 16 4
    .lake/build/bin/scopedTransactionScale scoped outside 64 16 4
    .lake/build/bin/scopedTransactionScale full keys 64 16 4
    .lake/build/bin/scopedTransactionScale scoped keys 64 16 4
    .lake/build/bin/scopedTransactionScale full positive 64 16 4
    .lake/build/bin/scopedTransactionScale scoped positive 64 16 4
    .lake/build/bin/scopedTransactionScale full unknown 64 16 4
    .lake/build/bin/scopedTransactionScale scoped unknown 64 16 4

[private]
_check-native-key-index:
    .lake/build/bin/keyIndexScale list outside 64 16 4
    .lake/build/bin/keyIndexScale indexed outside 64 16 4
    .lake/build/bin/keyIndexScale list keys 64 16 4
    .lake/build/bin/keyIndexScale indexed keys 64 16 4
    .lake/build/bin/keyIndexScale list early 64 16 4
    .lake/build/bin/keyIndexScale indexed early 64 16 4
    .lake/build/bin/keyIndexScale list late 64 16 4
    .lake/build/bin/keyIndexScale indexed late 64 16 4
    .lake/build/bin/keyIndexScale list unknown 64 16 4
    .lake/build/bin/keyIndexScale indexed unknown 64 16 4

[private]
_check-native-cached:
    .lake/build/bin/cachedPreparationScale indexed outside 64 16 4
    .lake/build/bin/cachedPreparationScale cached outside 64 16 4
    .lake/build/bin/cachedPreparationScale indexed keys 64 16 4
    .lake/build/bin/cachedPreparationScale cached keys 64 16 4
    .lake/build/bin/cachedPreparationScale indexed early 64 16 4
    .lake/build/bin/cachedPreparationScale cached early 64 16 4
    .lake/build/bin/cachedPreparationScale indexed late 64 16 4
    .lake/build/bin/cachedPreparationScale cached late 64 16 4
    .lake/build/bin/cachedPreparationScale indexed unknown 64 16 4
    .lake/build/bin/cachedPreparationScale cached unknown 64 16 4

[private]
_check-native-context:
    .lake/build/bin/contextSlotScale uncached hit 0 4 32
    .lake/build/bin/contextSlotScale cached hit 0 4 32
    .lake/build/bin/contextSlotScale uncached hit 16 4 32
    .lake/build/bin/contextSlotScale cached hit 16 4 32
    .lake/build/bin/contextSlotScale uncached miss 16 4 32
    .lake/build/bin/contextSlotScale cached miss 16 4 32
    .lake/build/bin/contextSlotScale uncached blocks 16 4 32
    .lake/build/bin/contextSlotScale cached blocks 16 4 32
    .lake/build/bin/contextSlotScale structural same 128 8
    .lake/build/bin/contextSlotScale structural equal 128 8
    .lake/build/bin/contextSlotScale structural miss 128 8
    .lake/build/bin/contextSlotScale structural-reference 128 8

[private]
_check-native-result-index:
    .lake/build/bin/resultIndexScale list head uniform 8 32 17
    .lake/build/bin/resultIndexScale indexed head uniform 8 32 17
    .lake/build/bin/resultIndexScale list tail uniform 8 32 17
    .lake/build/bin/resultIndexScale indexed tail uniform 8 32 17
    .lake/build/bin/resultIndexScale list cycle uniform 8 32 17
    .lake/build/bin/resultIndexScale indexed cycle uniform 8 32 17
    .lake/build/bin/resultIndexScale list tail collision 8 32 17
    .lake/build/bin/resultIndexScale indexed tail collision 8 32 17

[private]
_check-native-dataflow:
    timeout --signal=TERM --kill-after=3s 120s .lake/build/bin/dataflowObject
