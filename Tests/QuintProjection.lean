import LeanPoo.Quint.Emit
import LeanPoo.Quint.Loader
import LeanPoo.Quint.Policy
import LeanPoo.Verification.LeanDag
import LeanPoo.Verification.Conformance
import LeanPoo.Functional.EmpiricalRefutation
import LeanPoo.Proof.EmpiricalRefinement
import Examples.QuintProjection

/-!
Kernel-checked Red-Team / Blue-Team test suite for `LeanPoo.Quint`
(0 `sorryAx`, 0 `native_decide`):
1. Automatic frame-condition disjointness and total coverage across all vars.
2. Monotonic conjunctive invariant stacking (`addInvariants_preserves_existing`).
3. `QntSpec` mixin commutation with `QntSpec.dictionaryBridge`.
4. Red-team negative mutants derived via `deriveMutant` provably preserve the
   exact state schema and invariant oracle (`invAll`) of the positive prototype.
5. `C4Dispatch`-driven spec composition (`composeSpecByC4_preserves_oracle`).
6. Dual-projection `BoundedQuintProjection.trace_sound` end-to-end conservation.
-/

namespace LeanPoo.Tests.QuintProjection

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open LeanPoo.Examples.QuintProjection

/-! ## 1. Automatic Frame-Condition Soundness on Real Composed Prototype -/

theorem beginAcquire_frame_disjoint :
    ∀ act ∈ positiveLedgerSpec.actions,
      ∀ v ∈ positiveLedgerSpec.frameVars act, v ∉ act.updatedVars :=
  fun act _ v hv => frameVars_disjoint_updates positiveLedgerSpec act v hv

theorem beginAcquire_frame_covers_all :
    ∀ act ∈ positiveLedgerSpec.actions,
      ∀ v ∈ positiveLedgerSpec.vars,
        v.name ∈ act.updatedVars ∨ v.name ∈ positiveLedgerSpec.frameVars act :=
  fun act _ v hv => frameVars_cover_all_vars positiveLedgerSpec act v hv

/-! ## 2. Red-Team Mutant Oracle Preservation (Fairness Proof) -/

theorem mutantForgetOddSeq_preserves_oracle :
    mutantForgetOddSeq.vars = positiveLedgerSpec.vars ∧
    mutantForgetOddSeq.invariants = positiveLedgerSpec.invariants := by
  apply QntSpec.deriveMutant_preserves_oracle
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact QntSpec.setRuns_oraclePreserving []
  · exact QntSpec.dropActionUpdate_oraclePreserving "beginAcquire" "seq"

theorem mutantSkipReaderRecheck_preserves_oracle :
    mutantSkipReaderRecheck.vars = positiveLedgerSpec.vars ∧
    mutantSkipReaderRecheck.invariants = positiveLedgerSpec.invariants := by
  apply QntSpec.deriveMutant_preserves_oracle
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact QntSpec.setRuns_oraclePreserving []
  · exact QntSpec.replaceActionUpdate_oraclePreserving "readerFinishCheck" "tornRead" _

theorem mutantDropReleaseGuard_preserves_oracle :
    mutantDropReleaseGuard.vars = positiveLedgerSpec.vars ∧
    mutantDropReleaseGuard.invariants = positiveLedgerSpec.invariants := by
  apply QntSpec.deriveMutant_preserves_oracle
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact QntSpec.setRuns_oraclePreserving []
  · exact QntSpec.dropActionGuard_oraclePreserving "releaseAll" 2

/-! ## 2b. Multi-Subsystem Product Automatic Cross-Framing Proofs -/

theorem product_ledger_actions_frame_audit_vars
    (act : QntAction)
    (v : QntVar) (hv : v ∈ auditSubsysSpec.vars)
    (hDisj : v.name ∉ act.updatedVars) :
    v.name ∈ (QntSpec.product positiveLedgerSpec auditSubsysSpec "conserved_ledger_audit").frameVars act :=
  QntSpec.product_left_action_frames_right positiveLedgerSpec auditSubsysSpec
    "conserved_ledger_audit" act v hv hDisj

theorem product_audit_actions_frame_ledger_vars
    (act : QntAction)
    (v : QntVar) (hv : v ∈ positiveLedgerSpec.vars)
    (hDisj : v.name ∉ act.updatedVars) :
    v.name ∈ (QntSpec.product positiveLedgerSpec auditSubsysSpec "conserved_ledger_audit").frameVars act :=
  QntSpec.product_right_action_frames_left positiveLedgerSpec auditSubsysSpec
    "conserved_ledger_audit" act v hv hDisj

/-! ## 3. Dictionary Bridge Commutation & Guard Extension Preservation -/

theorem qnt_mixin_bridge_commutes (m1 m2 : QntSpec.Mixin) :
    let bridge := QntSpec.dictionaryBridge
    bridge.toPrototype bridge bridge (compose m2 m1) =
      compose (bridge.toPrototype bridge bridge m2)
              (bridge.toPrototype bridge bridge m1) :=
  QntSpec.mixin_dictionary_commutes m1 m2

theorem guard_extension_keeps_action_names (gs : List QntExpr) :
    (QntSpec.stack [QntSpec.extendActionGuards "beginAcquire" gs] positiveLedgerSpec).actionNames =
      positiveLedgerSpec.actionNames :=
  QntSpec.extendActionGuards_preserves_names positiveLedgerSpec "beginAcquire" gs

/-! ## 4. Unbounded Dual-Projection Trace Soundness -/

theorem dualProjection_unbounded_trace_sound
    {s0 s1 : UnboundedLedger} {tr : List LedgerEffect}
    (hInit : s0.free + s0.leased = s0.total ∧ s0.seq % 2 = 0)
    (hTr : AuthorizedTrace dualProjection.protocol.toEffectSystem s0 tr s1) :
    s1.free + s1.leased = s1.total ∧ s1.seq % 2 = 0 :=
  dualProjection.trace_sound hInit hTr

/-! ## 5. Executable Emission Sanity Guards -/

private def emittedText : String := dualProjection.emitQuintFile
private def deltaText : String :=
  emitDeltaSuite dualProjection.header "conserved_ledger_base"
    dualProjection.positiveSpec dualProjection.mutants
private def composedText : String := composedLedgerAuditSpec.emitModule

#guard (emittedText.splitOn "module conserved_ledger_positive").length == 2
#guard (emittedText.splitOn "module neg1_forget_odd_seqlock").length == 2
#guard (emittedText.splitOn "module neg2_reader_skips_v1_recheck").length == 2
#guard (emittedText.splitOn "module neg3_drop_release_guard").length == 2
#guard (emittedText.splitOn "val invAll = all").length == 5
#guard (emittedText.splitOn "leased' = leased,").length >= 2
#guard (emittedText.splitOn "run positiveAcquireReleaseTrace").length == 2
#guard (deltaText.splitOn "module conserved_ledger_base").length == 2
#guard (deltaText.splitOn "import conserved_ledger_base.*").length == 5
#guard (deltaText.splitOn "action beginAcquire__mut").length == 2
#guard (deltaText.splitOn "action readerFinishCheck__mut").length == 2
#guard (deltaText.splitOn "action releaseAll__mut").length == 2
#guard deltaText.length < emittedText.length
#guard (composedText.splitOn "type AuditTag = int").length == 2
#guard (composedText.splitOn "var auditLog: AuditTag -> int").length == 2
#guard (composedText.splitOn "pure def validAuditTag(t: AuditTag): bool").length == 2
#guard (composedText.splitOn "nondet tag = oneOf(Set(1, 2))").length == 2
#guard (composedText.splitOn ".then(3.reps(_ => recordAudit(1)))").length == 2
#guard (composedText.splitOn "auditEpoch' = auditEpoch,").length >= 2
#guard (composedText.splitOn "free' = free,").length >= 2
#guard !LeanPoo.Quint.QuintBackend.test.needsApalacheServer
#guard !(LeanPoo.Quint.QuintBackend.sim 500).needsApalacheServer
#guard LeanPoo.Quint.QuintBackend.tlc.needsApalacheServer
#guard LeanPoo.Quint.QuintBackend.apalache.needsApalacheServer

private def guardedLookupSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addStepCalls [.call "touch" [.int 1], .call "touch" [.int 2]],
      QntSpec.addActions
        [ { name := "touch",
            params := [{ name := "k", ty := .int }],
            guards := [(QntExpr.var "k").inSet ((QntExpr.var "m").keys)],
            postGuardLets := [("cur", (QntExpr.var "m").get (QntExpr.var "k"))],
            updates := [("m", (QntExpr.var "m").put (QntExpr.var "k") ((QntExpr.var "cur").add (.int 1)))],
            includeInStep := false } ],
      QntSpec.addVars
        [ { name := "m", ty := .map .int .int, init := .mapLit [(.int 1, .int 0)] } ] ]
    (QntSpec.empty "guarded_lookup_test")

private def guardedLookupText : String := guardedLookupSpec.emitModule
#guard (guardedLookupText.splitOn "k.in(m.keys()),\n    val cur = m.get(k)\n    all {").length == 2
#guard (guardedLookupText.splitOn "touch(1),\n    touch(2),").length == 2

private def promotedDeltaBase : QntSpec :=
  QntSpec.stack
    [ QntSpec.addActions
        [ { name := "helperFault", updates := [("x", .int 1)], includeInStep := false },
          { name := "okStep", updates := [("x", .int 0)] } ],
      QntSpec.addVars [{ name := "x", ty := .int, init := .int 0 }] ]
    (QntSpec.empty "promoted_delta_pos")

private def promotedDeltaMut : QntSpec :=
  QntSpec.deriveMutant promotedDeltaBase "neg_promoted_helper"
    [ QntSpec.setActionInStep "helperFault" true ]

private def promotedDeltaText : String :=
  LeanPoo.Quint.emitDeltaSuite "" "promoted_delta_base" promotedDeltaBase [promotedDeltaMut]

#guard (promotedDeltaText.splitOn "baseStep,\n    helperFault,").length == 2
#guard ((dualProjection.toArtifact "conserved_ledger_suite.qnt").toCheckJobs
  (includeTlc := false) (includeApalache := false) (includeMutants := true)
  (includeTest := true) (includeSim := true) (mutantBackend := .sim 500)).length == 5

-- Regression: delta mutant changing only a parameter's `fixedArg` must emit a
-- mutated `step` arm rather than falling back to `action step = baseStep`.
private def fixedArgDeltaBase : QntSpec :=
  QntSpec.stack
    [ QntSpec.addActions
        [ { name := "stepChecked",
            params := [{ name := "safe", ty := .bool, fixedArg := some (.bool true) }],
            updates := [("ok", QntExpr.var "safe")] } ],
      QntSpec.addVars [{ name := "ok", ty := .bool, init := .bool true }] ]
    (QntSpec.empty "fixed_arg_pos")

private def fixedArgDeltaMut : QntSpec :=
  QntSpec.deriveMutant fixedArgDeltaBase "neg_fixed_arg"
    [ QntSpec.overrideAction "stepChecked" fun a =>
        { a with params := [{ name := "safe", ty := .bool, fixedArg := some (.bool false) }] } ]

private def fixedArgDeltaText : String :=
  LeanPoo.Quint.emitDeltaSuite "" "fixed_arg_base" fixedArgDeltaBase [fixedArgDeltaMut]

#guard (fixedArgDeltaText.splitOn "stepChecked(false),").length == 2

-- Regression: `.library` and `.extension` multi-file module emission & Runner jobs.
private def pureLibSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.setModuleKind .library,
      QntSpec.addConsts [{ name := "CAP", value := .int 8 }] ]
    (QntSpec.empty "pure_lib")

private def pureLibText : String := pureLibSpec.emitModule
#guard (pureLibText.splitOn "action init").length == 1
#guard (pureLibText.splitOn "action step").length == 1
#guard (pureLibText.splitOn "val invAll").length == 1
#guard !LeanPoo.Quint.QuintBackend.typecheck.needsApalacheServer
#guard (({ relPath := "pure_lib.qnt", positive := pureLibSpec } : QntArtifact).toCheckJobs
  (includeTest := true) (includeSim := true)).length == 1

private def extTestSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.setModuleKind (.extension ["x", "y"]),
      QntSpec.addImports [{ spec := "import base.* from \"./base\"" }],
      QntSpec.addActions
        [ { name := "pokeX",
            nondets := [("v", .setLit [.int 1, .int 2])],
            updates := [("x", QntExpr.var "v")],
            includeInStep := false } ],
      QntSpec.addRuns [{ name := "t1", steps := [.call "pokeX" [], .expect (.bool true)] }] ]
    (QntSpec.empty "ext_tests")

private def extTestText : String := extTestSpec.emitModule
#guard (extTestText.splitOn "nondet v = oneOf(Set(1, 2))").length == 2
#guard (extTestText.splitOn "y' = y,").length == 2
#guard (extTestText.splitOn "action init").length == 1
#guard (({ relPath := "ext_tests.qnt", positive := extTestSpec } : QntArtifact).toCheckJobs
  (includeTest := true) (includeSim := true)).length == 1

-- Regression: delta positive module re-exports base and mutant propagates external imports.
#guard (fixedArgDeltaText.splitOn "export fixed_arg_base.*").length == 2

-- Regression: overriding an `includeInStep := false` action called via `stepCalls`
-- rewrites those `stepCalls` arms to `<action>__mut(...)` inside delta mutants.
private def stepCallSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addVars [{ name := "score", ty := .int, init := .int 0 }],
      QntSpec.addActions
        [ { name := "probe",
            params := [{ name := "v", ty := .int }],
            guards := [QntExpr.gt (QntExpr.var "v") (.int 0)],
            updates := [("score", QntExpr.var "v")],
            includeInStep := false } ],
      QntSpec.addStepCalls [.call "probe" [.int 1], .call "probe" [.int (-1)]],
      QntSpec.addInvariants [{ name := "invPos", expr := QntExpr.ge (QntExpr.var "score") (.int 0) }] ]
    (QntSpec.empty "step_call_pos")

private def stepCallMutant : QntSpec :=
  QntSpec.deriveMutant stepCallSpec "step_call_neg"
    [QntSpec.dropActionGuard "probe" 0]

private def stepCallDeltaText : String :=
  LeanPoo.Quint.emitDeltaSuite "" "step_call_base" stepCallSpec [stepCallMutant]

#guard (stepCallDeltaText.splitOn "probe__mut(1),").length == 2
#guard (stepCallDeltaText.splitOn "probe__mut(-1),").length == 2

-- Regression: red-team mutant soundness guard rejects parse/type errors and accepts genuine violations.
#guard !(LeanPoo.Quint.isGenuineQuintViolation 1 "" "Error [QNT404]: Name 'X' not found\nerror: parsing failed")
#guard !(LeanPoo.Quint.isGenuineQuintViolation 0 "[ok] No violation found" "")
#guard LeanPoo.Quint.isGenuineQuintViolation 1 "[violation] Found an issue (10ms)." ""

-- Regression: direct `.qnt` source loader (`LeanPoo.Quint.Loader`) parses multi-module
-- positive + negative-mutant files with intra-file inheritance and zero Lean AST rewrite.
private def sampleMultiModQnt : String :=
  "// module fake_in_comment { action step = false }\n" ++
  "/* module fake_block_comment { val invAll = false } */\n" ++
  "module base_core {\n" ++
  "  var x: int\n" ++
  "  var y: int\n" ++
  "  action init = all { x' = 0, y' = 0 }\n" ++
  "  val invBounds = x >= 0\n" ++
  "  val invAll = invBounds and y >= 0\n" ++
  "}\n" ++
  "module pos_main {\n" ++
  "  import base_core.*\n" ++
  "  action step = all { x' = x + 1, y' = y }\n" ++
  "  run smokeTest = init.then(step).expect(invAll)\n" ++
  "}\n" ++
  "module neg_drop_bound {\n" ++
  "  import base_core.*\n" ++
  "  action step = all { x' = -1, y' = y }\n" ++
  "}\n"

private def sampleAnalysis : LeanPoo.Quint.QntFileAnalysis :=
  LeanPoo.Quint.scanQuintSource "sample/multi.qnt" sampleMultiModQnt

private def sampleJobs : List LeanPoo.Quint.QuintCheckJob :=
  sampleAnalysis.toCheckJobs

#guard sampleAnalysis.modules.length == 3
#guard (sampleAnalysis.modules.head?.map LeanPoo.Quint.QntModuleInfo.vars) == some ["x", "y"]
#guard sampleJobs.length == 3
#guard sampleJobs.any (fun j => j.backend == .test && j.mainModule? == some "pos_main" && j.expect == .pass)
#guard sampleJobs.any (fun j => j.mainModule? == some "pos_main" && j.invariant == "invAll" && j.expect == .pass)
#guard sampleJobs.any (fun j => j.mainModule? == some "neg_drop_bound" && j.invariant == "invAll" && j.expect == .fail)

-- Regression: zero-rewrite POO extension inheriting an existing `.qnt` file by path.
private def inheritedExtSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addActions
        [{ name := "pokeX", updates := [("x", .int 1)], includeInStep := false }],
      QntSpec.addRuns
        [{ name := "extPokeTest", steps := [.call "pokeX" [], .expect (.bool true)] }] ]
    (QntSpec.inheritFromFile "ext_over_existing" "./existing" "existing_mod" ["x", "y"])

private def inheritedExtText : String := inheritedExtSpec.emitModule
#guard (inheritedExtText.splitOn "import existing_mod.* from \"./existing\"").length == 2
#guard (inheritedExtText.splitOn "y' = y,").length == 2

-- Regression: bounded process-group & RSS guard defaults on `RunnerConfig`.
private def defaultRunnerCfg : LeanPoo.Quint.RunnerConfig := {}
#guard defaultRunnerCfg.jobTimeoutMs == 45000
#guard defaultRunnerCfg.maxJobRssMb == 1024
#guard defaultRunnerCfg.nodeHeapMb == 768
#guard defaultRunnerCfg.rayonThreads == 1

-- Regression: Rust fixed-i64 overflow (`QNT601`) and non-OOM timeouts trigger guarded
-- TypeScript BigInt fallback on `.test`/`.sim`, while parse/type/violation/OOM do not.
#guard LeanPoo.Quint.needsBigIntBackendFallback .test false false 1 "" "Error [QNT601]: Integer overflow in arithmetic operations: 2 ^ 64"
#guard LeanPoo.Quint.needsBigIntBackendFallback (.sim 500) false false 1 "Error [QNT601]: overflow" ""
#guard LeanPoo.Quint.needsBigIntBackendFallback .test true false 124 "" ""
#guard !(LeanPoo.Quint.needsBigIntBackendFallback .test false true 137 "" "")
#guard !(LeanPoo.Quint.needsBigIntBackendFallback .test false false 1 "" "Error [QNT404]: Name 'X' not found")
#guard !(LeanPoo.Quint.needsBigIntBackendFallback (.sim 500) false false 1 "[violation] Found an issue" "")
#guard !(LeanPoo.Quint.needsBigIntBackendFallback .apalache true false 124 "" "")

-- Regression: single-module specs using `stepSafe` and inline negative-mutant step
-- actions (`stepMut1`, `negMutant1Step`, `stepWithNegMutant1`, `stepWithMutants`)
-- derive both positive (`--step=stepSafe`) and red-team (`--step=<mut>`) jobs while
-- ignoring ordinary helper actions (`stepAdvanceLayer`) and internal `__mut` helpers.
private def sampleInlineMutQnt : String :=
  "module inline_decoupling_spec {\n" ++
  "  var x: int\n" ++
  "  action init = all { x' = 0 }\n" ++
  "  action stepAdvanceLayer = all { x' = x }\n" ++
  "  action stepSafe = all { x' = x }\n" ++
  "  action stepMut1 = all { x' = -1 }\n" ++
  "  action negMutant2Step = all { x' = -2 }\n" ++
  "  action stepHelper__mut = all { x' = -3 }\n" ++
  "  val InvSafe = x >= 0\n" ++
  "}\n"

private def sampleInlineJobs : List LeanPoo.Quint.QuintCheckJob :=
  (LeanPoo.Quint.scanQuintSource "sample/inline.qnt" sampleInlineMutQnt).toCheckJobs

#guard sampleInlineJobs.length == 3
#guard sampleInlineJobs.any (fun j => j.stepAction? == some "stepSafe" && j.invariant == "InvSafe" && j.expect == .pass)
#guard sampleInlineJobs.any (fun j => j.stepAction? == some "stepMut1" && j.invariant == "InvSafe" && j.expect == .fail)
#guard sampleInlineJobs.any (fun j => j.stepAction? == some "negMutant2Step" && j.invariant == "InvSafe" && j.expect == .fail)
#guard !(sampleInlineJobs.any (fun j => j.stepAction? == some "stepAdvanceLayer"))
#guard !(sampleInlineJobs.any (fun j => j.stepAction? == some "stepHelper__mut"))

-- Regression: multi-module `.extension` artifacts with `companionModules` render
-- all modules and derive `[POS-TEST]` jobs for both `positive` and every companion.
private def multiModCompSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addRuns
        [ { name := "compTraceTest",
            steps := [.call "compBad" [], .expect (.not (.var "invAll"))] } ],
      QntSpec.addActions
        [ { name := "compBad", guards := [], updates := [("z", .int 1)], includeInStep := false } ] ]
    (QntSpec.inheritFromFile "comp_ext" "./existing" "existing_mod2" ["z"])

private def multiModArtifact : QntArtifact :=
  { relPath := "multi_ext.qnt"
    positive := inheritedExtSpec
    companionModules := [multiModCompSpec] }

private def multiModRendered : String := multiModArtifact.render
private def multiModJobs : List LeanPoo.Quint.QuintCheckJob :=
  multiModArtifact.toCheckJobs (includeTlc := false) (includeApalache := false)
    (includeMutants := false) (includeTest := true) (includeSim := false)

#guard (multiModRendered.splitOn "module ext_over_existing").length == 2
#guard (multiModRendered.splitOn "module comp_ext").length == 2
#guard multiModJobs.length == 2
#guard multiModJobs.any (fun j => j.mainModule? == some "ext_over_existing" && j.backend == .test)
#guard multiModJobs.any (fun j => j.mainModule? == some "comp_ext" && j.backend == .test)

-- Regression: Lean 4 import scanner (`scanLeanImports`), topological wave planner
-- (`planLeanWaves`), and transitive closure filtering (`filterWithTransitiveDeps`).
private def sampleLeanSrc : String :=
  "/- leading /- nested -/ comment\n" ++
  "   import FakeInComment -/\n" ++
  "-- import FakeInLineComment\n" ++
  "import LeanPoo.Quint.Spec\n" ++
  "public import Std.Data.HashMap\n" ++
  "import LocalBase\n" ++
  "def x : Nat := 1\n" ++
  "import NotInHeader\n"

#guard LeanPoo.Verification.scanLeanImports sampleLeanSrc ==
  ["LeanPoo.Quint.Spec", "Std.Data.HashMap", "LocalBase"]

private def sampleLeanNodes : List LeanPoo.Verification.LeanNode :=
  [ { relPath := "Base.lean", moduleName := "Base", imports := ["LeanPoo.Quint.Spec"] },
    { relPath := "Mid.lean", moduleName := "Mid", imports := ["Base", "Std"] },
    { relPath := "Top.lean", moduleName := "Top", imports := ["Mid"] },
    { relPath := "Ext.lean", moduleName := "Ext", imports := ["MissingExternalLib"] },
    { relPath := "ExtDown.lean", moduleName := "ExtDown", imports := ["Ext"] } ]

private def sampleLeanPlan : LeanPoo.Verification.LeanDagPlan :=
  LeanPoo.Verification.planLeanWaves sampleLeanNodes
    (fun m => m == "LeanPoo.Quint.Spec" || m == "Std")

#guard sampleLeanPlan.waves.length == 3
#guard (sampleLeanPlan.waves.map (fun w => w.map (·.moduleName))) == [["Base"], ["Mid"], ["Top"]]
#guard sampleLeanPlan.externalMissing.length == 2
#guard sampleLeanPlan.cyclic.isEmpty

private def sampleClosure : List LeanPoo.Verification.LeanNode :=
  LeanPoo.Verification.filterWithTransitiveDeps sampleLeanNodes (fun nd => nd.moduleName == "Mid")

#guard (sampleClosure.map (·.moduleName)) == ["Base", "Mid"]

-- Regression: anti-confirmation-bias conformance & unique fault-injection guards.
#guard LeanPoo.Verification.conformanceCampaignPassed
  [{ traceIndex := 0, quintGenerated := true, implExitZero := true }] == true
#guard LeanPoo.Verification.conformanceCampaignPassed
  [ { traceIndex := 0, quintGenerated := true, implExitZero := true },
    { traceIndex := 1, quintGenerated := true, implExitZero := false } ] == false
#guard LeanPoo.Verification.applyUniqueFault "a + b" "a" "c" == some "c + b"
#guard LeanPoo.Verification.applyUniqueFault "a + a" "a" "c" == none
#guard LeanPoo.Verification.applyUniqueFault "x + y" "z" "c" == none
#guard LeanPoo.Verification.faultCampaignPassed true
  [{ caseName := "t1", uniqueAnchor := true, oracleRejectedFault := true }] == true
#guard LeanPoo.Verification.faultCampaignPassed true
  [{ caseName := "t1", uniqueAnchor := true, oracleRejectedFault := false }] == false

private def sampleConfIdA : LeanPoo.Verification.ConformanceCacheIdentity :=
  { specHash := "s1", importsHash := "i1", watchHash := "w1",
    mainModule? := some "m", invariant? := none, maxSteps := 20, traces := 10,
    seedStart := 1, implCmd := "gxi", implArgs := ["oracle.ss"] }

private def sampleConfIdB : LeanPoo.Verification.ConformanceCacheIdentity :=
  { sampleConfIdA with watchHash := "w2" }

#guard sampleConfIdA.canonicalString != sampleConfIdB.canonicalString

-- Regression: Code-Bound Empirical Refutation & POO CodeBoundProtocol gates.
private def sampleRealSubject : LeanPoo.Functional.EmpiricalRefutation.CodeSubject :=
  { moduleId := ":demo/real-engine"
    sourceFiles := [("src/engine.ss", "hash-src-v1")]
    specFile := ("spec/engine.qnt", "hash-spec-v1")
    oracleFile := ("oracle/engine-itf.ss", "hash-oracle-v1") }

private def sampleMentalOnlySubject : LeanPoo.Functional.EmpiricalRefutation.CodeSubject :=
  { sampleRealSubject with sourceFiles := [] }

private def sampleConfProbe : LeanPoo.Functional.EmpiricalRefutation.AdversarialProbe :=
  { probeId := "trace-0", kind := .differentialTrace, expectedRejection := false }

private def sampleKillProbe : LeanPoo.Functional.EmpiricalRefutation.AdversarialProbe :=
  { probeId := "fault-0", kind := .faultInjection, expectedRejection := true }

private def samplePermProbe : LeanPoo.Functional.EmpiricalRefutation.AdversarialProbe :=
  { probeId := "perm-0", kind := .permutationInvariance, expectedRejection := true }

private def sampleValidReceipt : LeanPoo.Functional.EmpiricalRefutation.RefutationReceipt :=
  { subject := sampleRealSubject
    targetDigest := "digest-v1"
    observations :=
      [ { probe := sampleConfProbe, executed := true, targetDigestObserved := "digest-v1", observedRejected := false },
        { probe := sampleKillProbe, executed := true, targetDigestObserved := "digest-v1", observedRejected := true } ] }

private def sampleVacuousReceipt : LeanPoo.Functional.EmpiricalRefutation.RefutationReceipt :=
  { subject := sampleRealSubject
    targetDigest := "digest-v1"
    observations :=
      [ { probe := sampleConfProbe, executed := true, targetDigestObserved := "digest-v1", observedRejected := false } ] }

#guard sampleRealSubject.boundToRealCode == true
#guard sampleMentalOnlySubject.boundToRealCode == false
#guard sampleValidReceipt.admitted sampleRealSubject "digest-v1" == true
#guard sampleValidReceipt.admitted sampleRealSubject "digest-v2" == false
#guard sampleValidReceipt.admitted sampleMentalOnlySubject "digest-v1" == false
#guard sampleVacuousReceipt.admitted sampleRealSubject "digest-v1" == false

@[instance_reducible] private def sampleCodeBoundProto : LeanPoo.Proof.CodeBoundProtocol Nat Unit where
  inv n := n ≥ 0
  authorized _ _ := True
  transition n _ n' := n' = n + 1
  step_sound _ _ _ _ _ hTr := by omega
  codeSubject := sampleRealSubject
  adversarialProbes := [sampleConfProbe, sampleKillProbe]
  boundToCode := by decide
  hasConformanceProbe := by decide
  hasRefutationProbe := by decide

@[instance_reducible] private def sampleExtendedProto : LeanPoo.Proof.CodeBoundProtocol Nat Unit :=
  LeanPoo.Proof.CodeBoundProtocol.applyMixin
    (LeanPoo.Proof.CodeBoundProtocol.addAdversarialMixin [samplePermProbe])
    sampleCodeBoundProto

#guard sampleCodeBoundProto.obligation.dischargedBy sampleValidReceipt "digest-v1" == true
#guard sampleExtendedProto.obligation.dischargedBy sampleValidReceipt "digest-v1" == false

-- 12. First-class `.extension` POO combinators, `allInvs` detection, `externalImports` scanning, & JSON-POO `QuintSuitePolicy`
#guard
  let extSpec :=
    QntSpec.stack
      [ QntSpec.addFaultRefutation
          { name := "buggy_fault", guards := [.var "ok"], updates := [("ok", .bool false)] }
          "allInvs" [] "refuteBugTest" (some "stepNeg_bug"),
        QntSpec.addLifecycleRun "posTest" [.step] "allInvs" ]
      (QntSpec.inheritFromFile "sample_ext" "./sample_base" "sample_base" ["ok", "count"])
  let emitted := extSpec.emitModule
  let scanned := LeanPoo.Quint.scanQuintSource "dir/sample_ext.qnt" emitted
  let modOk :=
    match scanned.modules with
    | [m] =>
        (m.externalImports == [("sample_base", "./sample_base")]) &&
        (m.inlineMutantSteps == ["stepNeg_bug"]) &&
        (m.testRuns == ["posTest", "refuteBugTest"])
    | _ => false
  let invOk :=
    LeanPoo.Quint.isInvariantIdent "allInvs" &&
    (LeanPoo.Quint.pickMasterInvariant ["invSub", "allInvs"] == some "allInvs")
  modOk && invOk

#guard
  let polJson :=
    "{" ++
    "\"defaultProfile\":\"balanced\"," ++
    "\"noisePolicy\":\"quarantine-exploratory\"," ++
    "\"scanRoots\":[\"modern-design\"]," ++
    "\"profiles\":{" ++
      "\"deep-io\":{\"extends\":\"aggressive\",\"simSamples\":30000,\"includeTlc\":true}" ++
    "}," ++
    "\"ruleTemplates\":{" ++
      "\"critical\":{\"tier\":\"blocking\",\"$sealed\":[\"tier\"],\"$min\":{\"simSamples\":2000}}" ++
    "}," ++
    "\"rules\":[" ++
      "{\"extends\":\"critical\",\"name\":\"io-deep\",\"match\":\"io-reactor\",\"profile\":\"deep-io\",\"simSamples\":40000}," ++
      "{\"name\":\"exp-hunt\",\"match\":\"gc-pacing\",\"simSamples\":15000,\"tier\":\"exploratory\"}" ++
    "]" ++
    "}"
  match LeanPoo.Quint.parseQuintSuitePolicyE polJson with
  | .ok pol =>
      let bal := (pol.profiles.find? fun kv => kv.1 == "balanced").map Prod.snd |>.get!
      let (ioProf, ioTier, ioEn, _) := pol.resolveEffective bal "modern-design/io-reactor/q.qnt" "io_mod"
      let (gcProf, gcTier, _, _) := pol.resolveEffective bal "modern-design/gc-pacing/q.qnt" "gc_mod"
      let (otherProf, otherTier, _, _) := pol.resolveEffective bal "modern-design/other/q.qnt" "other_mod"
      ioEn && ioProf.simSamples == 40000 && ioProf.includeTlc && ioTier == .blocking &&
      gcProf.simSamples == 15000 && gcTier == .exploratory &&
      otherProf.simSamples == 2000 && otherTier == .blocking
  | .error _ => false

-- Red-team: unknown defaultProfile, missing defaultProfile, unknown typo key, and `$min` violation MUST all fail closed!
#guard (LeanPoo.Quint.parseQuintSuitePolicyE "{\"defaultProfile\":\"nonexistent\"}").isOk == false
#guard (LeanPoo.Quint.parseQuintSuitePolicyE "{}").isOk == false
#guard (LeanPoo.Quint.parseQuintSuitePolicyE "{\"defaultProfile\":\"balanced\",\"typoKey\":1}").isOk == false
#guard
  (LeanPoo.Quint.parseQuintSuitePolicyE
    "{\"defaultProfile\":\"balanced\",\"ruleTemplates\":{\"c\":{\"$min\":{\"simSamples\":2000}}},\"rules\":[{\"extends\":\"c\",\"match\":\"io\",\"simSamples\":100}]}").isOk == false

#print axioms beginAcquire_frame_disjoint
#print axioms mutantForgetOddSeq_preserves_oracle
#print axioms product_ledger_actions_frame_audit_vars
#print axioms dualProjection_unbounded_trace_sound
#print axioms LeanPoo.Quint.isNegativeModuleName_negPrefix
#print axioms LeanPoo.Quint.pickMasterInvariant_prefers_invAll
#print axioms LeanPoo.Quint.inheritFromFile_moduleKind
#print axioms LeanPoo.Quint.isPositiveStepAlias_stepSafe
#print axioms LeanPoo.Quint.isInlineMutantStepName_excludes_internal_mut
#print axioms LeanPoo.Quint.quint_cache_invalidated_by_step_change
#print axioms LeanPoo.Quint.jobGuard_trace_sound
#print axioms LeanPoo.Quint.QntArtifact.toCheckJobs_extension_companions_len
#print axioms LeanPoo.Quint.QntSpec.addExtensionStepMutant_oraclePreserving
#print axioms LeanPoo.Quint.QntSpec.addFaultRefutation_oraclePreserving
#print axioms LeanPoo.Quint.QntSpec.addLifecycleRun_oraclePreserving
#print axioms LeanPoo.Quint.QntSpec.emittedFrameVars_extension_covers_baseVars
#print axioms LeanPoo.Quint.triageQuintOutcomes_blocking_failure_fails
#print axioms LeanPoo.Quint.triageQuintOutcomes_quarantine_ignores_exploratory
#print axioms LeanPoo.Quint.resolveEffective_no_rules_preserves_base
#print axioms LeanPoo.Quint.policyRule_empty_matches_all
#print axioms LeanPoo.Verification.lean_cache_admitted_reuse
#print axioms LeanPoo.Verification.lean_cache_invalidated_by_source_change
#print axioms LeanPoo.Verification.lean_cache_invalidated_by_deps_change
#print axioms LeanPoo.Verification.topoWavePartition_deps_resolved
#print axioms LeanPoo.Verification.planLeanWaves_complete
#print axioms LeanPoo.Verification.conformance_sound_rejects_divergence
#print axioms LeanPoo.Verification.applyUniqueFault_rejects_ambiguous_or_missing
#print axioms LeanPoo.Verification.fault_campaign_sound_rejects_surviving_mutant
#print axioms LeanPoo.Verification.conformance_cache_invalidated_by_spec_change
#print axioms LeanPoo.Verification.conformance_cache_invalidated_by_watch_change
#print axioms LeanPoo.Functional.EmpiricalRefutation.refutation_rejects_unbacked_translation
#print axioms LeanPoo.Functional.EmpiricalRefutation.refutation_rejects_vacuous_oracle
#print axioms LeanPoo.Functional.EmpiricalRefutation.refutation_rejects_missing_conformance
#print axioms LeanPoo.Functional.EmpiricalRefutation.refutation_rejects_any_divergence_or_survivor
#print axioms LeanPoo.Functional.EmpiricalRefutation.refutation_invalidated_by_code_drift
#print axioms LeanPoo.Functional.EmpiricalRefutation.refutation_invalidated_by_subject_drift
#print axioms LeanPoo.Functional.EmpiricalRefutation.extendProbes_monotone_obligation
#print axioms LeanPoo.Functional.EmpiricalRefutation.requireEmpiricalRefutation_refuses_unadmitted
#print axioms LeanPoo.Proof.CodeBoundProtocol.addAdversarialMixin_discharges_parent
#print axioms LeanPoo.Proof.CodeBoundProtocol.guardWithProbeMixin_discharges_parent
#print axioms LeanPoo.Proof.CertifiedEmpiricalProtocol.trace_sound
#print axioms LeanPoo.Proof.CertifiedEmpiricalProtocol.every_probe_satisfied
#print axioms LeanPoo.Proof.CertifiedEmpiricalProtocol.non_vacuous_refutation
#print axioms LeanPoo.Proof.CertifiedEmpiricalProtocol.product_joint_discharged

end LeanPoo.Tests.QuintProjection
