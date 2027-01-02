import LeanPoo.Business.Concurrency
import LeanPoo.Business.Syntax
import LeanPoo.Challenge.Concurrency
import LeanPoo.Challenge.JsonSchedule

/-!
  Tests for `LeanPoo.Business.Concurrency` and `LeanPoo.Challenge.Concurrency`:
  1. `OwnershipDiscipline` + `OwnershipSourceProbe` catching concurrent foreign
     writes to `.ownerThreadOnly` fields and non-atomic RMWs on `.atomicRmwOnly`
     fields, while certifying atomic CAS / owner-thread fixes.
  2. `InterferenceMatrix` catching unsynchronized `(OpA × OpB × Resource × Phase)`
     cross-subsystem conflicts (e.g. concurrent shrink vs Immix sweep, in-situ
     hash rehash vs concurrent mark) and passing once explicit sync rules land.
  3. `PartitionCoverageLaw` / `evalPartitionCoverage` refuting premature scan
     abort gaps (`[5, 50)`) with exact index witness `5` and certifying closed
     partitions (`[0, 50) ∪ [50, 100)`).
  4. `ParetoEnvelopeLaw` / `evalParetoEnvelope` refuting GC storm, pause spike,
     throughput collapse, and RSS bloat regressions while passing Pareto-valid
     measurements.
  5. Open zero-hardcoding JSON-POO self-scheduling via `runJsonPrototypeChain`
     and `capabilitiesJson` across all four new prototypes.
-/

namespace Tests.ChallengeConcurrencyAndPareto

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Challenge

/-! ## 1. Ownership Discipline & Source-Window Audit -/

private def sampleDiscipline : OwnershipDiscipline :=
  { name := "runtime-field-ownership"
    rules :=
      [ ("still_mark_word", .atomicRmwOnly),
        ("wb_card_cache", .ownerThreadOnly),
        ("evac_tracked_state", .atomicRmwOnly) ] }

private def buggyForeignWriteSite : ResourceAccessSite :=
  { siteName := "async_arm_evac_writes_sibling_wb_cache"
    resource := "wb_card_cache"
    context := .concurrent
    op := .write
    isOwnerThread := false
    usesAtomic := false }

private def buggyNonAtomicRmwSite : ResourceAccessSite :=
  { siteName := "async_im_clears_still_mark_non_atomic"
    resource := "still_mark_word"
    context := .concurrent
    op := .rmw
    isOwnerThread := false
    usesAtomic := false }

private def fixedOwnerSite : ResourceAccessSite :=
  { siteName := "im_sync1_flushes_own_wb_cache"
    resource := "wb_card_cache"
    context := .concurrent
    op := .write
    isOwnerThread := true
    usesAtomic := false }

private def fixedAtomicCasSite : ResourceAccessSite :=
  { siteName := "async_im_clears_still_mark_cas"
    resource := "still_mark_word"
    context := .concurrent
    op := .rmw
    isOwnerThread := false
    usesAtomic := true }

#guard sampleDiscipline.admitsSite buggyForeignWriteSite == false
#guard sampleDiscipline.admitsSite buggyNonAtomicRmwSite == false
#guard sampleDiscipline.admitsSite fixedOwnerSite == true
#guard sampleDiscipline.admitsSite fixedAtomicCasSite == true

private def buggyStillSource : String :=
  "void async_init_im() {\n  base[STILL_MARK] &= ~MAJOR_MARK_BIT;\n}\n"

private def fixedStillSource : String :=
  "void async_init_im() {\n  COMPARE_AND_SWAP_WORD(mp, cur, cur & ~MAJOR_MARK_BIT);\n}\n"

private def buggySourceProbe : OwnershipSourceProbe :=
  { label := "still-mark-no-nonatomic-rmw"
    sourceText := buggyStillSource
    functionAnchor := "void async_init_im"
    windowLines := 10
    forbiddenLineTokens := ["STILL_MARK", "&="] }

private def fixedSourceProbe : OwnershipSourceProbe :=
  { buggySourceProbe with sourceText := fixedStillSource }

#guard (evalOwnershipAudit
  { discipline := sampleDiscipline
    sites := [buggyForeignWriteSite] }).isPassed == false

#guard (evalOwnershipAudit
  { discipline := sampleDiscipline
    sites := [fixedOwnerSite, fixedAtomicCasSite]
    sourceProbes := [buggySourceProbe] }).isPassed == false

#guard (evalOwnershipAudit
  { discipline := sampleDiscipline
    sites := [fixedOwnerSite, fixedAtomicCasSite]
    sourceProbes := [fixedSourceProbe] }).isPassed == true

#guard (evalOwnershipAudit
  { discipline := sampleDiscipline
    sites := []
    sourceProbes := [{ fixedSourceProbe with functionAnchor := "nonexistent_fn" }] }).isPassed == false

/-! ## 2. Cross-Subsystem Concurrent Interference Matrix -/

private def sampleOps : List ConcurrentOp :=
  [ { name := "major_scan_obj"
      phases := ["CONCURRENT_MARK"]
      reads := ["obj_hdr", "gcht_body"]
      writes := [] },
    { name := "gcht_rehash_in_situ"
      phases := ["CONCURRENT_MARK"]
      reads := ["gcht_body"]
      writes := ["gcht_body"] },
    { name := "major_sweep_nm"
      phases := ["CONCURRENT_SWEEP"]
      reads := ["obj_hdr"]
      writes := ["card_starts", "immix_has_shrunk"] },
    { name := "gc_shrink_slow"
      phases := ["CONCURRENT_MARK", "CONCURRENT_SWEEP"]
      reads := ["obj_hdr"]
      writes := ["obj_hdr", "card_starts", "immix_has_shrunk"] } ]

private def unsyncMatrix : InterferenceMatrix :=
  { name := "gc-concurrency-matrix"
    ops := sampleOps
    resources := ["obj_hdr", "gcht_body", "card_starts", "immix_has_shrunk"]
    phases := ["CONCURRENT_MARK", "CONCURRENT_SWEEP"]
    syncRules :=
      [ { opA := "major_scan_obj", opB := "gc_shrink_slow", resource := "obj_hdr",
          phase := "CONCURRENT_MARK", protocol := "acquire-header-and-prefix-bounds" } ] }

private def syncedMatrix : InterferenceMatrix :=
  { unsyncMatrix with
    syncRules :=
      unsyncMatrix.syncRules ++
      [ { opA := "major_scan_obj", opB := "gcht_rehash_in_situ", resource := "gcht_body",
          phase := "CONCURRENT_MARK", protocol := "cursor-unit-pin-excludes-rehash" },
        { opA := "major_sweep_nm", opB := "gc_shrink_slow", resource := "obj_hdr",
          phase := "CONCURRENT_SWEEP", protocol := "per-section-sweep-shrink-gate" },
        { opA := "major_sweep_nm", opB := "gc_shrink_slow", resource := "card_starts",
          phase := "CONCURRENT_SWEEP", protocol := "per-section-sweep-shrink-gate" },
        { opA := "major_sweep_nm", opB := "gc_shrink_slow", resource := "immix_has_shrunk",
          phase := "CONCURRENT_SWEEP", protocol := "per-section-sweep-shrink-gate" } ] }

#guard (evalInterferenceMatrix { matrix := unsyncMatrix }).isPassed == false
#guard (evalInterferenceMatrix { matrix := syncedMatrix }).isPassed == true

/-! ## 3. Split-Responsibility Partition Coverage -/

private def buggyShrinkAbortPartition : IntervalPartition :=
  { label := "major_scan_slot-premature-abort"
    totalLen := 100
    actorAEnd := 5
    actorBStart := 50 }

private def fixedShrinkPartition : IntervalPartition :=
  { label := "major_scan_slot-surviving-prefix-complete"
    totalLen := 100
    actorAEnd := 50
    actorBStart := 50 }

#guard buggyShrinkAbortPartition.firstUncovered? == some 5
#guard fixedShrinkPartition.firstUncovered? == none
#guard (evalPartitionCoverage "shrink-scan" [buggyShrinkAbortPartition]).isPassed == false
#guard (evalPartitionCoverage "shrink-scan" [fixedShrinkPartition]).isPassed == true

theorem buggy_shrink_witness_sound :
    5 < buggyShrinkAbortPartition.totalLen ∧
    ¬ (5 < buggyShrinkAbortPartition.actorAEnd) ∧
    ¬ (buggyShrinkAbortPartition.actorBStart ≤ 5) :=
  IntervalPartition.gap_witness_uncovered buggyShrinkAbortPartition 5 rfl

/-! ## 4. Multi-Objective Pareto SLA Envelope -/

private def sampleBudget : ParetoBudget :=
  { minThroughputOpsPerSec := 100000
    maxP99PauseUs := 15000
    maxPauseUs := 50000
    maxPeakRssKiB := 524288
    maxGcStormCount := 0
    maxMajorGcCount := 20 }

private def healthyPoint : ParetoPoint :=
  { label := "poo-graph-100k-p4"
    throughputOpsPerSec := 185000
    p50PauseUs := 450
    p95PauseUs := 2400
    p99PauseUs := 6200
    maxPauseUs := 18000
    peakRssKiB := 196608
    gcStormCount := 0
    majorGcCount := 4
    minorGcCount := 62 }

private def stormPoint : ParetoPoint :=
  { healthyPoint with gcStormCount := 7, majorGcCount := 48, p99PauseUs := 42000 }

#guard (evalParetoEnvelope "gc-pareto" [{ budget := sampleBudget, observed := healthyPoint }]).isPassed == true
#guard (evalParetoEnvelope "gc-pareto" [{ budget := sampleBudget, observed := stormPoint }]).isPassed == false

/-! ## 5. Zero-Hardcoding Open JSON-POO Scheduling -/

private def minimalPassTarget : Target :=
  { name := "concurrency-json-target"
    positiveWitnesses := [("valid", true)]
    backwardProbes := [{ name := "safe", search := fun _ _ => .exhausted 4 }]
    mutants := [{ name := "m1", killed := true }] }

private def jsonConcurrencyOverlayPass : Json :=
  Json.mkObj
    [ ("prototypes+", Json.arr
        #[.str "ownership-audit", .str "partition-coverage",
          .str "pareto-envelope", .str "interference-matrix"]),
      ("ownershipProbes", Json.arr #[Json.mkObj
        [ ("label", .str "still-cas"),
          ("sourceText", .str fixedStillSource),
          ("functionAnchor", .str "void async_init_im"),
          ("forbiddenLineTokens", Json.arr #[.str "STILL_MARK", .str "&="]) ]]),
      ("partitionSamples", Json.arr #[Json.mkObj
        [ ("label", .str "shrink-closed"),
          ("totalLen", Lean.toJson (100 : Nat)),
          ("actorAEnd", Lean.toJson (50 : Nat)),
          ("actorBStart", Lean.toJson (50 : Nat)) ]]),
      ("paretoSamples", Json.arr #[Json.mkObj
        [ ("budget", Json.mkObj
            [ ("minThroughputOpsPerSec", Lean.toJson (100000 : Nat)),
              ("maxP99PauseUs", Lean.toJson (15000 : Nat)),
              ("maxPauseUs", Lean.toJson (50000 : Nat)),
              ("maxPeakRssKiB", Lean.toJson (524288 : Nat)),
              ("maxGcStormCount", Lean.toJson (0 : Nat)),
              ("maxMajorGcCount", Lean.toJson (20 : Nat)) ]),
          ("observed", Json.mkObj
            [ ("label", .str "poo-graph-100k-p4"),
              ("throughputOpsPerSec", Lean.toJson (185000 : Nat)),
              ("p50PauseUs", Lean.toJson (450 : Nat)),
              ("p95PauseUs", Lean.toJson (2400 : Nat)),
              ("p99PauseUs", Lean.toJson (6200 : Nat)),
              ("maxPauseUs", Lean.toJson (18000 : Nat)),
              ("peakRssKiB", Lean.toJson (196608 : Nat)),
              ("gcStormCount", Lean.toJson (0 : Nat)),
              ("majorGcCount", Lean.toJson (4 : Nat)),
              ("minorGcCount", Lean.toJson (62 : Nat)) ]) ]]),
      ("interferenceMatrix", Json.mkObj
        [ ("name", .str "json-gc-matrix"),
          ("resources", Json.arr #[.str "gcht_body"]),
          ("phases", Json.arr #[.str "CONCURRENT_MARK"]),
          ("ops", Json.arr
            #[Json.mkObj [("name", .str "scan"), ("phases", Json.arr #[.str "CONCURRENT_MARK"]),
                          ("reads", Json.arr #[.str "gcht_body"]), ("writes", Json.arr #[])],
              Json.mkObj [("name", .str "rehash"), ("phases", Json.arr #[.str "CONCURRENT_MARK"]),
                          ("reads", Json.arr #[.str "gcht_body"]), ("writes", Json.arr #[.str "gcht_body"])]]),
          ("syncRules", Json.arr #[Json.mkObj
            [ ("opA", .str "scan"), ("opB", .str "rehash"),
              ("resource", .str "gcht_body"), ("phase", .str "CONCURRENT_MARK"),
              ("protocol", .str "cursor-pin") ]]) ]) ]

private def jsonConcurrencyOverlayFail : Json :=
  Json.mkObj
    [ ("prototypes+", Json.arr #[.str "partition-coverage"]),
      ("partitionSamples", Json.arr #[Json.mkObj
        [ ("label", .str "shrink-gap"),
          ("totalLen", Lean.toJson (100 : Nat)),
          ("actorAEnd", Lean.toJson (5 : Nat)),
          ("actorBStart", Lean.toJson (50 : Nat)) ]]) ]

#guard match runJsonPrototypeChain defaultPipeline minimalPassTarget [jsonConcurrencyOverlayPass] with
  | .ok rep => rep.overallPassed && rep.results.length == 7
  | .error _ => false

#guard match runJsonPrototypeChain defaultPipeline minimalPassTarget [jsonConcurrencyOverlayFail] with
  | .ok rep => !rep.overallPassed
  | .error _ => false

#guard match (capabilitiesJson).getObjVal? "prototypes" with
  | .ok (.arr xs) =>
      xs.contains (.str "interference-matrix") &&
      xs.contains (.str "ownership-audit") &&
      xs.contains (.str "partition-coverage") &&
      xs.contains (.str "pareto-envelope")
  | _ => false

/-! ## 6. Scheme-MOP CLOS Dispatch & Quint (`QntSpec`) Compiler Certificates -/

#guard evalOwnershipMop sampleDiscipline.toMopMethods buggyForeignWriteSite == false
#guard evalOwnershipMop sampleDiscipline.toMopMethods buggyNonAtomicRmwSite == false
#guard evalOwnershipMop sampleDiscipline.toMopMethods fixedOwnerSite == true
#guard evalOwnershipMop sampleDiscipline.toMopMethods fixedAtomicCasSite == true

/-- Extending an ownership policy via CLOS `:around` veto without touching core. -/
private def strictMopMethods :=
  sampleDiscipline.toMopMethods.prepend
    (.around fun callNext site =>
      if site.resource == "still_mark_word" && !site.usesAtomic then false
      else callNext ())

#guard evalOwnershipMop strictMopMethods buggyNonAtomicRmwSite == false
#guard evalOwnershipMop strictMopMethods fixedAtomicCasSite == true

/-- MOP prototype composition via `InterferenceMatrix.stack` (`MOP.stackProto`). -/
private def composedMopMatrix : InterferenceMatrix :=
  InterferenceMatrix.stack
    [ InterferenceMatrix.addSyncRules syncedMatrix.syncRules,
      InterferenceMatrix.addPhases ["CONCURRENT_MARK", "CONCURRENT_SWEEP"],
      InterferenceMatrix.addResources ["obj_hdr", "gcht_body", "card_starts", "immix_has_shrunk"],
      InterferenceMatrix.addOps sampleOps ]
    (InterferenceMatrix.empty "gc_mop_concurrency")

#guard composedMopMatrix.missingSyncConflicts.isEmpty == true
#guard composedMopMatrix.toQntSpec.vars.length == 6
#guard composedMopMatrix.toQntSpec.invariants.length == 3
#guard composedMopMatrix.deriveDropSyncMutants.length == 5
#guard (composedMopMatrix.toQntSpec.emitModule.splitOn "no_concurrent_data_race").length > 1
#guard (sampleDiscipline.toQntSpec [fixedOwnerSite, fixedAtomicCasSite]).invariants.length == 3
#guard (IntervalPartition.suiteToQntSpec "shrink_partition" [fixedShrinkPartition]).invariants.length == 1

theorem mop_qnt_drop_mutants_keep_oracle :
    ∀ ms ∈ composedMopMatrix.deriveDropSyncMutants,
      ms.invariants.map LeanPoo.Quint.QntInv.name =
      composedMopMatrix.toQntSpec.invariants.map LeanPoo.Quint.QntInv.name :=
  fun ms hMem => InterferenceMatrix.deriveDropSyncMutants_preserves_invariants composedMopMatrix ms hMem

/-! ## 7. Whole-File Ownership Scanning & Direct Raw Pareto Report Ingestion -/

private def wholeFileCleanProbe : OwnershipSourceProbe :=
  { label := "whole-file-clean"
    sourceText := "void f() {\n  atomic_cas(&x, 0, 1);\n}\nvoid g() {\n  atomic_store(&y, 2);\n}"
    functionAnchor := ""
    forbiddenLineTokens := ["STILL_MARK", "&="] }

private def wholeFileDirtyProbe : OwnershipSourceProbe :=
  { label := "whole-file-dirty"
    sourceText := "void f() {\n  atomic_cas(&x, 0, 1);\n}\nvoid hidden_helper() {\n  base[STILL_MARK] &= ~1;\n}"
    functionAnchor := ""
    forbiddenLineTokens := ["STILL_MARK", "&="] }

#guard (scanOwnershipSourceProbe wholeFileCleanProbe).1 == 1
#guard (scanOwnershipSourceProbe wholeFileCleanProbe).2.isEmpty == true
#guard (scanOwnershipSourceProbe wholeFileDirtyProbe).2.length == 1

private def rawParetoReportOverlay (storms : Nat) : Lean.Json :=
  Lean.Json.mkObj
    [ ("prototypes+", Lean.Json.arr #[.str "pareto-envelope"])
    , ("paretoBudgets", Lean.Json.arr
        #[ Lean.Json.mkObj
            [ ("labelPrefix", .str "poo-graph")
            , ("minThroughputOpsPerSec", .num 2000000)
            , ("maxP99PauseUs", .num 15000)
            , ("maxPauseUs", .num 25000)
            , ("maxPeakRssKiB", .num 131072)
            , ("maxGcStormCount", .num 0)
            , ("maxMajorGcCount", .num 20) ] ])
    , ("paretoReport", Lean.Json.mkObj
        [ ("processors", .num 4)
        , ("workloads", Lean.Json.arr
            #[ Lean.Json.mkObj
                [ ("label", .str "poo-graph-100k-p4")
                , ("throughputOpsPerSec", .num 3740401)
                , ("p50PauseUs", .num 780)
                , ("p95PauseUs", .num 5577)
                , ("p99PauseUs", .num 6659)
                , ("maxPauseUs", .num 6676)
                , ("peakRssKiB", .num 53140)
                , ("gcStormCount", Lean.toJson storms)
                , ("majorGcCount", .num 6)
                , ("minorGcCount", .num 6) ] ]) ]) ]

#guard match runJsonPrototypeChain defaultPipeline minimalPassTarget [rawParetoReportOverlay 0] with
  | .ok rep => rep.overallPassed
  | .error _ => false

#guard match runJsonPrototypeChain defaultPipeline minimalPassTarget [rawParetoReportOverlay 3] with
  | .ok rep => !rep.overallPassed
  | .error _ => false

end Tests.ChallengeConcurrencyAndPareto
