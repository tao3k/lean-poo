/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Concurrent Interference, Ownership Discipline, Split-Partition Coverage &
  Multi-Objective Pareto SLA Challenge Prototypes (`LeanPoo.Challenge.Concurrency`).

  Extends `LeanPoo.Challenge.Audit` via open POO mixins (`addStage`,
  `sealedExtend`, `PrototypeRegistry`) with zero hardcoded allowlists:
  1. `interferenceMatrix` (`concurrency-interference`): enforces complete
     synchronization coverage over the Cartesian `(OpA × OpB × Resource × Phase)`
     conflict matrix paired with live host `HostGuardProbe`s.
  2. `ownershipAudit` (`ownership-discipline`): verifies structured
     `OwnershipDiscipline` site tables AND scans live host source windows
     (`OwnershipSourceProbe.ofFileIO`) for forbidden non-atomic RMWs or
     cross-thread writes to thread-private fields inside concurrent functions.
  3. `partitionCoverage` (`partition-coverage`): challenges split-responsibility
     interval/set coverage across concurrent actors (e.g. concurrent mark
     scanner vs shrink SATB barrier), emitting the exact lowest uncovered
     index witness on failure.
  4. `paretoEnvelope` (`pareto-sla`): audits multi-objective throughput,
     p50/p95/p99/max pause latency, peak RSS, and anti-storm budgets (plus
     optional baseline non-regression), with zero-hardcoding JSON prototype
     variants (`concurrencyRegistry`) that read directly from `target.metadata`
     (including live `{"$file": "..."}` disk loads).

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Challenge.Audit
import LeanPoo.Business.Concurrency
import LeanPoo.Quint.Bridge
import LeanPoo.Quint.Orchestrator

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint
open LeanPoo.Quint.Bridge

set_option genSizeOf false
set_option genInjectivity false

/-! ## 1. Cross-Subsystem Concurrent Interference Matrix Challenge -/

/-- Decidable host-bound interference matrix bundle combining an algebraic
`InterferenceMatrix` with optional live host `HostGuardProbe` landings. -/
structure InterferenceMatrixBundle where
  matrix : InterferenceMatrix
  hostGuards : List HostGuardProbe := []

/-- Collect every unsynchronized concurrent conflict and every failing host
guard into canonical gap tags. -/
def collectInterferenceGaps (b : InterferenceMatrixBundle) : List String :=
  let conflictGaps := b.matrix.missingSyncConflicts.map fun c =>
    s!"unsync-conflict:{b.matrix.name}:{c.opA}<->{c.opB}@{c.resource}[{c.phase}]"
  let hostGaps := b.hostGuards.flatMap fun g =>
    (evalCallsiteGuardOnText g.spec g.sourceText).map fun pair =>
      s!"host-interference-guard:{g.label}:{g.filePath}:{pair.1}:{pair.2}"
  conflictGaps ++ hostGaps

/-- Fail-closed evaluator for concurrent interference matrices. -/
def evalInterferenceMatrix (b : InterferenceMatrixBundle) : Verdict :=
  if b.matrix.ops.isEmpty || b.matrix.resources.isEmpty || b.matrix.phases.isEmpty then
    .vacuous s!"interference matrix '{b.matrix.name}' has empty ops, resources, or phases"
  else
    match collectInterferenceGaps b with
    | [] =>
        .passed (Json.mkObj
          [ ("matrix", .str b.matrix.name),
            ("ops", Lean.toJson b.matrix.ops.length),
            ("resources", Lean.toJson b.matrix.resources.length),
            ("phases", Lean.toJson b.matrix.phases.length),
            ("syncRules", Lean.toJson b.matrix.syncRules.length),
            ("hostGuards", Lean.toJson b.hostGuards.length) ])
    | g :: rest =>
        .openGap (g :: rest)

/-- Kernel soundness: `evalInterferenceMatrix` passes iff `ops`, `resources`,
and `phases` are non-empty and `collectInterferenceGaps = []`. -/
theorem evalInterferenceMatrix_passed_iff (b : InterferenceMatrixBundle) :
    (evalInterferenceMatrix b).isPassed = true ↔
      b.matrix.ops ≠ [] ∧ b.matrix.resources ≠ [] ∧ b.matrix.phases ≠ [] ∧
      collectInterferenceGaps b = [] := by
  unfold evalInterferenceMatrix
  cases hO : b.matrix.ops <;> cases hR : b.matrix.resources <;> cases hP : b.matrix.phases <;>
    simp [Verdict.isPassed]
  cases hG : collectInterferenceGaps b <;> simp

/-- Open POO prototype adding a concurrent interference matrix stage. -/
def interferenceMatrix {Target : Type} (stageName : String)
    (bundle : InterferenceMatrixBundle) : Mixin Target :=
  addStage
    { name := stageName
      category := "concurrency-interference"
      sealed := true
      run := fun _ _ => evalInterferenceMatrix bundle }

/-! ## 2. Live Host Source & Structured Ownership Discipline Challenge -/

/-- Live source-text ownership probe scanning a bounded line window starting at
each occurrence of `functionAnchor` inside `sourceText` and failing closed if:
- `requireAnchorMatch = true` and `functionAnchor` is not found (prevents
  vacuous green checks on renamed functions), OR
- any line inside `[anchorLine, anchorLine + windowLines]` contains ALL
  `forbiddenLineTokens` (e.g. `["___STILL_MARK", "&="]` or
  `["eps->mem.wb_card_cache_"]`) without containing any `allowLineExceptions`. -/
structure OwnershipSourceProbe where
  label : String
  filePath : String := "<host>"
  sourceText : String
  functionAnchor : String
  windowLines : Nat := 120
  forbiddenLineTokens : List String
  allowLineExceptions : List String := []
  requireAnchorMatch : Bool := true
  deriving BEq, Repr

/-- Load a real host source file from disk into an `OwnershipSourceProbe`. -/
def OwnershipSourceProbe.ofFileIO
    (label functionAnchor : String)
    (forbiddenLineTokens : List String)
    (path : System.FilePath)
    (windowLines : Nat := 120)
    (allowLineExceptions : List String := []) :
    IO (Except String OwnershipSourceProbe) := do
  try
    let text ← IO.FS.readFile path
    pure (.ok
      { label := label
        filePath := path.toString
        sourceText := text
        functionAnchor := functionAnchor
        windowLines := windowLines
        forbiddenLineTokens := forbiddenLineTokens
        allowLineExceptions := allowLineExceptions })
  catch e =>
    pure (.error s!"failed to load ownership source file '{path}': {e}")

private def strContainsSub (hay needle : String) : Bool :=
  if needle.isEmpty then true
  else (hay.splitOn needle).length > 1

private def lineMatchesForbidden (p : OwnershipSourceProbe) (line : String) : Bool :=
  !p.forbiddenLineTokens.isEmpty &&
  p.forbiddenLineTokens.all (fun tok => strContainsSub line tok) &&
  !p.allowLineExceptions.any (fun ex => !ex.isEmpty && strContainsSub line ex)

/-- Scan all occurrences of `p.functionAnchor` in `p.sourceText`, returning
`(anchorMatchCount, list of (1-indexed lineNum, lineText) violations)`.
When `p.functionAnchor` is empty (`""`), scans the entire file once in O(N). -/
def scanOwnershipSourceProbe (p : OwnershipSourceProbe) :
    Nat × List (Nat × String) :=
  let lines := p.sourceText.splitOn "\n"
  let indexed := (List.range lines.length).zip lines
  if p.functionAnchor.isEmpty then
    let violations := indexed.filterMap fun (idx, line) =>
      if lineMatchesForbidden p line then some (idx + 1, line.trimAscii.toString) else none
    (if lines.isEmpty then 0 else 1, violations)
  else
    let anchorIdxs := indexed.filterMap fun (idx, line) =>
      if strContainsSub line p.functionAnchor then some idx else none
    let violations := anchorIdxs.flatMap fun startIdx =>
      let window := (indexed.drop startIdx).take (p.windowLines + 1)
      window.filterMap fun (idx, line) =>
        if lineMatchesForbidden p line then some (idx + 1, line.trimAscii.toString) else none
    (anchorIdxs.length, violations)

/-- Combined ownership audit bundle covering structured `OwnershipDiscipline`
access sites AND live host `OwnershipSourceProbe`s. -/
structure OwnershipAuditBundle where
  discipline : OwnershipDiscipline
  sites : List ResourceAccessSite := []
  sourceProbes : List OwnershipSourceProbe := []
  deriving BEq, Repr

/-- Fail-closed evaluator for `OwnershipAuditBundle`:
- Empty sites & empty sourceProbes → `.vacuous`;
- Missing anchor on any source probe with `requireAnchorMatch = true` → `.vacuous`;
- Any structured site violation or forbidden source pattern → `.refuted` with
  structured witness JSON. -/
def evalOwnershipAudit (b : OwnershipAuditBundle) : Verdict :=
  if b.sites.isEmpty && b.sourceProbes.isEmpty then
    .vacuous s!"ownership audit '{b.discipline.name}' has neither sites nor sourceProbes"
  else
    match b.discipline.violations b.sites with
    | bad :: _ =>
        .refuted s!"ownership-site:{b.discipline.name}"
          (Json.mkObj
            [ ("siteName", .str bad.siteName),
              ("resource", .str bad.resource),
              ("isOwnerThread", .bool bad.isOwnerThread),
              ("usesAtomic", .bool bad.usesAtomic) ])
    | [] =>
        let scanned := b.sourceProbes.map fun p => (p, scanOwnershipSourceProbe p)
        match scanned.find? fun (p, anchors, _) => p.requireAnchorMatch && anchors == 0 with
        | some (vac, _, _) =>
            .vacuous s!"ownership source probe '{vac.label}' found 0 occurrences of anchor '{vac.functionAnchor}' in '{vac.filePath}'"
        | none =>
            match scanned.find? fun (_, _, viols) => !viols.isEmpty with
            | some (badP, _, (ln, txt) :: _) =>
                .refuted s!"ownership-source:{b.discipline.name}:{badP.label}"
                  (Json.mkObj
                    [ ("probe", .str badP.label),
                      ("filePath", .str badP.filePath),
                      ("functionAnchor", .str badP.functionAnchor),
                      ("line", Lean.toJson ln),
                      ("snippet", .str txt) ])
            | _ =>
                .passed (Json.mkObj
                  [ ("discipline", .str b.discipline.name),
                    ("sitesChecked", Lean.toJson b.sites.length),
                    ("sourceProbesChecked", Lean.toJson b.sourceProbes.length) ])

/-- Kernel soundness: if `evalOwnershipAudit b` passes, then every declared
structured site satisfies `b.discipline.admitsSite`. -/
theorem evalOwnershipAudit_passed_implies_sites_ok (b : OwnershipAuditBundle)
    (hPass : (evalOwnershipAudit b).isPassed = true) :
    ∀ s ∈ b.sites, b.discipline.admitsSite s = true := by
  unfold evalOwnershipAudit at hPass
  split at hPass
  · simp [Verdict.isPassed] at hPass
  · cases hV : b.discipline.violations b.sites with
    | cons _ _ => simp [hV, Verdict.isPassed] at hPass
    | nil => exact (b.discipline.violations_nil_iff b.sites).mp hV

/-- Open POO prototype adding an ownership-discipline audit stage. -/
def ownershipAudit {Target : Type} (stageName : String)
    (bundle : OwnershipAuditBundle) : Mixin Target :=
  addStage
    { name := stageName
      category := "ownership-discipline"
      sealed := true
      run := fun _ _ => evalOwnershipAudit bundle }

/-! ## 3. Split-Responsibility Partition Coverage Challenge -/

/-- Fail-closed evaluator for a list of `IntervalPartition` coverage samples. -/
def evalPartitionCoverage (suiteName : String)
    (samples : List IntervalPartition) : Verdict :=
  if samples.isEmpty then
    .vacuous s!"partition coverage suite '{suiteName}' has no interval samples"
  else
    match samples.find? fun s => s.firstUncovered?.isSome with
    | some bad =>
        let gapIdx := bad.firstUncovered?.getD 0
        .refuted s!"partition-coverage:{suiteName}"
          (Json.mkObj
            [ ("sample", .str bad.label),
              ("totalLen", Lean.toJson bad.totalLen),
              ("actorAEnd", Lean.toJson bad.actorAEnd),
              ("actorBStart", Lean.toJson bad.actorBStart),
              ("uncoveredIndex", Lean.toJson gapIdx) ])
    | none =>
        .passed (Json.mkObj
          [ ("suite", .str suiteName),
            ("samplesChecked", Lean.toJson samples.length) ])

/-- Kernel soundness: `evalPartitionCoverage` passes iff `samples ≠ []` and
EVERY sample covers every index `i < totalLen`. -/
theorem evalPartitionCoverage_passed_iff (suiteName : String)
    (samples : List IntervalPartition) :
    (evalPartitionCoverage suiteName samples).isPassed = true ↔
      samples ≠ [] ∧
      ∀ s ∈ samples, ∀ i, i < s.totalLen → i < s.actorAEnd ∨ s.actorBStart ≤ i := by
  unfold evalPartitionCoverage
  cases samples with
  | nil => simp [Verdict.isPassed]
  | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq,
        not_false_eq_true, true_and]
      cases hFind : (hd :: tl).find? (fun s => s.firstUncovered?.isSome) with
      | some bad =>
          simp only [Verdict.isPassed, Bool.false_eq_true, false_iff]
          intro hAll
          have hMem := List.mem_of_find?_eq_some hFind
          have hSome := List.find?_some hFind
          have hNone := (IntervalPartition.firstUncovered_none_iff bad).mpr (hAll bad hMem)
          simp [hNone] at hSome
      | none =>
          simp only [Verdict.isPassed, true_iff]
          intro s hMem
          have hF := List.find?_eq_none.mp hFind s hMem
          cases hU : s.firstUncovered? with
          | none => exact (IntervalPartition.firstUncovered_none_iff s).mp hU
          | some _ => simp [hU] at hF

/-- Open POO prototype adding a split-responsibility partition coverage stage. -/
def partitionCoverage {Target : Type} (stageName : String)
    (samples : List IntervalPartition) : Mixin Target :=
  addStage
    { name := stageName
      category := "partition-coverage"
      sealed := true
      run := fun _ _ => evalPartitionCoverage stageName samples }

/-! ## 4. Multi-Objective Pareto SLA Challenge -/

/-- One workload benchmark/chaos SLA sample pairing an observed `ParetoPoint`
against its `ParetoBudget` and optional `baseline?` for non-regression checks. -/
structure ParetoSample where
  budget : ParetoBudget
  observed : ParetoPoint
  baseline? : Option ParetoPoint := none
  maxThroughputRegressionPct : Nat := 10
  maxPauseRegressionPct : Nat := 25
  maxRssRegressionPct : Nat := 15
  deriving BEq, Repr

/-- Decidable check that `s.observed` satisfies `s.budget` and (when `baseline?`
is provided) does not regress past the declared percentage tolerances. -/
def ParetoSample.passes (s : ParetoSample) : Bool :=
  if !s.observed.withinBudget s.budget then
    false
  else
    match s.baseline? with
    | none => true
    | some base =>
        let thrFloor := base.throughputOpsPerSec * (100 - min 100 s.maxThroughputRegressionPct)
        let p99Ceil := base.p99PauseUs * (100 + s.maxPauseRegressionPct)
        let rssCeil := base.peakRssKiB * (100 + s.maxRssRegressionPct)
        decide (thrFloor ≤ s.observed.throughputOpsPerSec * 100) &&
        decide (s.observed.p99PauseUs * 100 ≤ p99Ceil) &&
        decide (s.observed.peakRssKiB * 100 ≤ rssCeil) &&
        decide (s.observed.gcStormCount ≤ base.gcStormCount)

/-- Fail-closed evaluator for multi-objective Pareto SLA samples. -/
def evalParetoEnvelope (suiteName : String)
    (samples : List ParetoSample) : Verdict :=
  if samples.isEmpty then
    .vacuous s!"pareto SLA suite '{suiteName}' has no measured samples"
  else
    match samples.find? fun s => !s.passes with
    | some bad =>
        .refuted s!"pareto-sla:{suiteName}"
          (Json.mkObj
            [ ("workload", .str bad.observed.label),
              ("throughputOpsPerSec", Lean.toJson bad.observed.throughputOpsPerSec),
              ("minThroughputOpsPerSec", Lean.toJson bad.budget.minThroughputOpsPerSec),
              ("p99PauseUs", Lean.toJson bad.observed.p99PauseUs),
              ("maxP99PauseUs", Lean.toJson bad.budget.maxP99PauseUs),
              ("maxPauseUs", Lean.toJson bad.observed.maxPauseUs),
              ("maxPauseBudgetUs", Lean.toJson bad.budget.maxPauseUs),
              ("peakRssKiB", Lean.toJson bad.observed.peakRssKiB),
              ("maxPeakRssKiB", Lean.toJson bad.budget.maxPeakRssKiB),
              ("gcStormCount", Lean.toJson bad.observed.gcStormCount),
              ("majorGcCount", Lean.toJson bad.observed.majorGcCount) ])
    | none =>
        .passed (Json.mkObj
          [ ("suite", .str suiteName),
            ("workloadsVerified", Lean.toJson samples.length) ])

/-- Kernel soundness: `evalParetoEnvelope` passes iff `samples ≠ []` and every
sample passes `ParetoSample.passes`. -/
theorem evalParetoEnvelope_passed_iff (suiteName : String)
    (samples : List ParetoSample) :
    (evalParetoEnvelope suiteName samples).isPassed = true ↔
      samples ≠ [] ∧ ∀ s ∈ samples, s.passes = true := by
  unfold evalParetoEnvelope
  cases samples with
  | nil => simp [Verdict.isPassed]
  | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq,
        not_false_eq_true, true_and]
      cases hFind : (hd :: tl).find? (fun s => !s.passes) with
      | some bad =>
          simp only [Verdict.isPassed, Bool.false_eq_true, false_iff]
          intro hAll
          have hMem := List.mem_of_find?_eq_some hFind
          have hPred := List.find?_some hFind
          simp only [Bool.not_eq_true'] at hPred
          have hOk := hAll bad hMem
          rw [hOk] at hPred
          cases hPred
      | none =>
          simp only [Verdict.isPassed, true_iff]
          intro s hMem
          have hF := List.find?_eq_none.mp hFind s hMem
          cases hP : s.passes
          · simp [hP] at hF
          · rfl

/-- Open POO prototype adding a Pareto SLA envelope stage. -/
def paretoEnvelope {Target : Type} (stageName : String)
    (samples : List ParetoSample) : Mixin Target :=
  addStage
    { name := stageName
      category := "pareto-sla"
      sealed := true
      run := fun _ _ => evalParetoEnvelope stageName samples }

/-! ## 5. Open Zero-Hardcoding Metadata-Driven Prototypes (JSON-POO Native) -/

private def jReqStr (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then .error s!"empty '{k}'" else .ok s
  | _ => .error s!"missing string '{k}'"

private def jOptStr (j : Json) (k d : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def jOptNat (j : Json) (k : String) (d : Nat) : Nat :=
  match j.getObjVal? k with
  | .ok v => (jNatOfJson? v).getD d
  | _ => d

private def jOptBool (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def jStrArr (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr xs) => xs.toList.filterMap fun | .str s => some s | _ => none
  | _ => []

private def decodeOwnershipSourceProbeJ (j : Json) : Except String OwnershipSourceProbe := do
  let label ← jReqStr j "label"
  let sourceText ← jReqStr j "sourceText"
  let anchor := jOptStr j "functionAnchor" ""
  let forbidden := jStrArr j "forbiddenLineTokens"
  if forbidden.isEmpty then .error s!"ownershipProbes[{label}]: empty 'forbiddenLineTokens'"
  .ok
    { label := label
      filePath := jOptStr j "filePath" "<json>"
      sourceText := sourceText
      functionAnchor := anchor
      windowLines := jOptNat j "windowLines" 120
      forbiddenLineTokens := forbidden
      allowLineExceptions := jStrArr j "allowLineExceptions"
      requireAnchorMatch := jOptBool j "requireAnchorMatch" (!anchor.isEmpty) }

private def decodePartitionJ (j : Json) : Except String IntervalPartition := do
  let label ← jReqStr j "label"
  .ok
    { label := label
      totalLen := jOptNat j "totalLen" 0
      actorAEnd := jOptNat j "actorAEnd" 0
      actorBStart := jOptNat j "actorBStart" 0 }

private def decodeParetoPointJ (j : Json) : Except String ParetoPoint := do
  let label ← jReqStr j "label"
  .ok
    { label := label
      throughputOpsPerSec := jOptNat j "throughputOpsPerSec" 0
      p50PauseUs := jOptNat j "p50PauseUs" 0
      p95PauseUs := jOptNat j "p95PauseUs" 0
      p99PauseUs := jOptNat j "p99PauseUs" 0
      maxPauseUs := jOptNat j "maxPauseUs" 0
      peakRssKiB := jOptNat j "peakRssKiB" 0
      gcStormCount := jOptNat j "gcStormCount" 0
      majorGcCount := jOptNat j "majorGcCount" 0
      minorGcCount := jOptNat j "minorGcCount" 0 }

private def decodeParetoSampleJ (j : Json) : Except String ParetoSample := do
  let bj ← match j.getObjVal? "budget" with
    | .ok v => .ok v
    | .error _ => .error "paretoSamples: missing 'budget'"
  let oj ← match j.getObjVal? "observed" with
    | .ok v => .ok v
    | .error _ => .error "paretoSamples: missing 'observed'"
  let obs ← decodeParetoPointJ oj
  let base? ← match j.getObjVal? "baseline" with
    | .error _ => .ok none
    | .ok v => do let p ← decodeParetoPointJ v; .ok (some p)
  .ok
    { budget :=
        { minThroughputOpsPerSec := jOptNat bj "minThroughputOpsPerSec" 0
          maxP99PauseUs := jOptNat bj "maxP99PauseUs" 0
          maxPauseUs := jOptNat bj "maxPauseUs" 0
          maxPeakRssKiB := jOptNat bj "maxPeakRssKiB" 0
          maxGcStormCount := jOptNat bj "maxGcStormCount" 0
          maxMajorGcCount := jOptNat bj "maxMajorGcCount" 0 }
      observed := obs
      baseline? := base?
      maxThroughputRegressionPct := jOptNat j "maxThroughputRegressionPct" 10
      maxPauseRegressionPct := jOptNat j "maxPauseRegressionPct" 25
      maxRssRegressionPct := jOptNat j "maxRssRegressionPct" 15 }

private def decodeConcurrentOpJ (j : Json) : Except String ConcurrentOp := do
  let name ← jReqStr j "name"
  .ok
    { name := name
      phases := jStrArr j "phases"
      reads := jStrArr j "reads"
      writes := jStrArr j "writes" }

private def decodeSyncRuleJ (j : Json) : Except String SyncRule := do
  let opA ← jReqStr j "opA"
  let opB ← jReqStr j "opB"
  let res ← jReqStr j "resource"
  let ph ← jReqStr j "phase"
  let proto ← jReqStr j "protocol"
  .ok { opA := opA, opB := opB, resource := res, phase := ph, protocol := proto }

/-- Metadata-driven `"ownership-audit"` prototype reading `"ownershipProbes"`
from `target.metadata` (usable directly with generic `{"$file": "..."}` loads). -/
def ownershipAuditFromMetadata : Mixin Target :=
  addStage
    { name := "ownership-audit"
      category := "ownership-discipline"
      sealed := false
      run := fun _ target =>
        match target.metadata.getObjVal? "ownershipProbes" with
        | .ok (.arr xs) =>
            match xs.toList.mapM decodeOwnershipSourceProbeJ with
            | .error err => .rejected "ownership-json-invalid" err target.metadata
            | .ok probes =>
                evalOwnershipAudit
                  { discipline := { name := s!"{target.name}:json", rules := [] }
                    sourceProbes := probes }
        | _ => .vacuous s!"target '{target.name}' metadata has no 'ownershipProbes' array" }

/-- Metadata-driven `"partition-coverage"` prototype reading `"partitionSamples"`
from `target.metadata`. -/
def partitionCoverageFromMetadata : Mixin Target :=
  addStage
    { name := "partition-coverage"
      category := "partition-coverage"
      sealed := false
      run := fun _ target =>
        match target.metadata.getObjVal? "partitionSamples" with
        | .ok (.arr xs) =>
            match xs.toList.mapM decodePartitionJ with
            | .error err => .rejected "partition-json-invalid" err target.metadata
            | .ok samples => evalPartitionCoverage target.name samples
        | _ => .vacuous s!"target '{target.name}' metadata has no 'partitionSamples' array" }

private def decodeParetoBudgetJ (bj : Json) : ParetoBudget :=
  { minThroughputOpsPerSec := jOptNat bj "minThroughputOpsPerSec" 0
    maxP99PauseUs := jOptNat bj "maxP99PauseUs" 0
    maxPauseUs := jOptNat bj "maxPauseUs" 0
    maxPeakRssKiB := jOptNat bj "maxPeakRssKiB" 0
    maxGcStormCount := jOptNat bj "maxGcStormCount" 0
    maxMajorGcCount := jOptNat bj "maxMajorGcCount" 0 }

private def decodeParetoBudgetRuleJ (j : Json) : Except String (String × ParetoBudget) := do
  let pfx ← jReqStr j "labelPrefix"
  let bj := match j.getObjVal? "budget" with | .ok v => v | .error _ => j
  .ok (pfx, decodeParetoBudgetJ bj)

private def decodeParetoReportsJ (metaJson : Json) : Except String (List ParetoSample) := do
  let rawReports : List Json ← match metaJson.getObjVal? "paretoReports" with
    | .ok (.arr xs) => .ok xs.toList
    | _ =>
        match metaJson.getObjVal? "paretoReport" with
        | .ok rep => .ok [rep]
        | .error _ => .error "missing 'paretoSamples', 'paretoReport', or 'paretoReports'"
  let rules ← match metaJson.getObjVal? "paretoBudgets" with
    | .ok (.arr xs) => xs.toList.mapM decodeParetoBudgetRuleJ
    | _ => .ok []
  let defaultBudget? := match metaJson.getObjVal? "defaultParetoBudget" with
    | .ok bj => some (decodeParetoBudgetJ bj)
    | .error _ => none
  let mut samples : List ParetoSample := []
  for rep in rawReports do
    let wls ← match rep.getObjVal? "workloads" with
      | .ok (.arr xs) => xs.toList.mapM decodeParetoPointJ
      | _ => .error "paretoReport: missing 'workloads' array"
    for obs in wls do
      let budget? :=
        (rules.find? fun (pfx, _) => strContainsSub obs.label pfx).map Prod.snd
        <|> defaultBudget?
      match budget? with
      | none =>
          throw s!"paretoReport: no matching budget in 'paretoBudgets' or 'defaultParetoBudget' for workload '{obs.label}'"
      | some b =>
          samples := samples ++ [{ budget := b, observed := obs }]
  .ok samples

/-- Metadata-driven `"pareto-envelope"` prototype reading either explicit
`"paretoSamples"` OR live benchmark JSON reports (`"paretoReport"` /
`"paretoReports"`, loadable directly via `{"$jsonFile": "..."}`) paired with
`"paretoBudgets"` prefix rules / `"defaultParetoBudget"`. -/
def paretoEnvelopeFromMetadata : Mixin Target :=
  addStage
    { name := "pareto-envelope"
      category := "pareto-sla"
      sealed := false
      run := fun _ target =>
        match target.metadata.getObjVal? "paretoSamples" with
        | .ok (.arr xs) =>
            match xs.toList.mapM decodeParetoSampleJ with
            | .error err => .rejected "pareto-json-invalid" err target.metadata
            | .ok samples => evalParetoEnvelope target.name samples
        | _ =>
            match decodeParetoReportsJ target.metadata with
            | .ok samples => evalParetoEnvelope target.name samples
            | .error err =>
                if (target.metadata.getObjVal? "paretoReport").isOk ||
                   (target.metadata.getObjVal? "paretoReports").isOk then
                  .rejected "pareto-json-invalid" err target.metadata
                else
                  .vacuous s!"target '{target.name}' metadata has no 'paretoSamples' or 'paretoReport(s)'" }

/-- Metadata-driven `"interference-matrix"` prototype reading
`"interferenceMatrix"` from `target.metadata`. -/
def interferenceMatrixFromMetadata : Mixin Target :=
  addStage
    { name := "interference-matrix"
      category := "concurrency-interference"
      sealed := false
      run := fun _ target =>
        match target.metadata.getObjVal? "interferenceMatrix" with
        | .ok mj =>
            match (do
              let name := jOptStr mj "name" target.name
              let ops ← match mj.getObjVal? "ops" with
                | .ok (.arr xs) => xs.toList.mapM decodeConcurrentOpJ
                | _ => .error "interferenceMatrix: missing 'ops'"
              let rules ← match mj.getObjVal? "syncRules" with
                | .ok (.arr xs) => xs.toList.mapM decodeSyncRuleJ
                | .error _ => .ok []
                | _ => .error "interferenceMatrix: 'syncRules' must be an array"
              .ok { matrix :=
                      { name := name
                        ops := ops
                        resources := jStrArr mj "resources"
                        phases := jStrArr mj "phases"
                        syncRules := rules } : InterferenceMatrixBundle }) with
            | .error err => .rejected "interference-json-invalid" err mj
            | .ok bundle => evalInterferenceMatrix bundle
        | _ => .vacuous s!"target '{target.name}' metadata has no 'interferenceMatrix' object" }

/-- Open registry extension exposing all four concurrency & Pareto prototypes
for zero-hardcoding JSON-POO self-scheduling. -/
def concurrencyRegistry : PrototypeRegistry Target :=
  [ ("interference-matrix", interferenceMatrixFromMetadata),
    ("ownership-audit", ownershipAuditFromMetadata),
    ("partition-coverage", partitionCoverageFromMetadata),
    ("pareto-envelope", paretoEnvelopeFromMetadata) ]

/-! ## 6. Live Zero-CLI Quint Rust FFI Execution Bridge for Concurrency Models -/

/-- Construct a `QuintExecutionReceipt` directly from a live Zero-CLI
`BridgeAuditReport` (kept out of pure kernel `Refutation.lean` so pure proof
consumers do not pull Quint IO/Loader modules). -/
def QuintExecutionReceipt.ofBridgeAudit
    (rep : LeanPoo.Quint.Bridge.BridgeAuditReport)
    (backend : String := "zero-cli-rust")
    (stepsPerSample : Nat := 0)
    (mutantsTotal : Nat := 0)
    (mutantsKilled : Nat := 0) : QuintExecutionReceipt :=
  { moduleName := rep.moduleName
    backend := backend
    samplesExecuted := rep.samples
    stepsPerSample := stepsPerSample
    status := rep.simStatus
    findingCount := rep.findings.length
    mutantsTotal := mutantsTotal
    mutantsKilled := mutantsKilled }

/-- Construct a `QuintExecutionReceipt` directly from a multi-backend
`OrchestrationReport`. -/
def QuintExecutionReceipt.ofOrchestration
    (rep : LeanPoo.Quint.Orchestrator.OrchestrationReport)
    (mutantsTotal : Nat := 0)
    (mutantsKilled : Nat := 0) : QuintExecutionReceipt :=
  let totalSamples := rep.outcomes.foldl (fun acc o => acc + o.samples) 0
  let maxSteps := rep.plan.stages.foldl (fun acc st => max acc st.maxSteps) 0
  let backendSummary :=
    String.intercalate "+" (rep.outcomes.map fun o => o.backend.asString)
  { moduleName := rep.moduleName
    backend := if backendSummary.isEmpty then "orchestrator" else backendSummary
    samplesExecuted := totalSamples
    stepsPerSample := maxSteps
    status := rep.finalStatus
    findingCount := rep.findings.length
    mutantsTotal := mutantsTotal
    mutantsKilled := mutantsKilled }

/-- Run any compiled positive `QntSpec` plus its derived red-team mutant suite
in-memory through `LeanPoo.Quint.Bridge` (Zero-CLI Rust `quint_evaluator` FFI
or TypeScript backend), producing a live `QuintExecutionReceipt` ready to bind
directly into `Target.quintSpec?` / `Target.quintReceipt?` for
`evalQuintEscalation` (`requireLiveQuintReceipt = true`). -/
def verifyQntSuiteZeroCliIO (sess : QuintBridgeSession)
    (posSpec : QntSpec) (mutants : List QntSpec)
    (invariant : String := "invAll")
    (maxSamples : Nat := 2000) (maxSteps : Nat := 20)
    (mutantSamples : Nat := 500) (mutantSteps : Nat := 12)
    (posBackend : BridgeSimBackend := .rust)
    (mutBackend : BridgeSimBackend := .rust) :
    IO (Except String QuintExecutionReceipt) := do
  match ← sess.auditAndSimulateSpec posSpec (policy := {})
      (invariant := invariant) (maxSamples := maxSamples)
      (maxSteps := maxSteps) (backend := posBackend) with
  | .error e => pure (.error s!"Quint bridge error on '{posSpec.moduleName}': {e}")
  | .ok posRep =>
      let mut killed : Nat := 0
      for mSpec in mutants do
        match ← sess.auditAndSimulateSpec mSpec (policy := {})
            (invariant := invariant) (maxSamples := mutantSamples)
            (maxSteps := mutantSteps) (backend := mutBackend) with
        | .error e =>
            return .error s!"Quint bridge error on mutant '{mSpec.moduleName}': {e}"
        | .ok mRep =>
            if mRep.simStatus == "violation" then
              killed := killed + 1
      pure (.ok (QuintExecutionReceipt.ofBridgeAudit posRep
                  (backend := posBackend.asString)
                  (stepsPerSample := maxSteps)
                  (mutantsTotal := mutants.length)
                  (mutantsKilled := killed)))

/-- Compile an `InterferenceMatrix` into a runnable `QntSpec` plus all
automatically derived drop-sync red-team mutants, and verify them live through
the Zero-CLI Quint FFI session. -/
def verifyInterferenceMatrixQuintIO (sess : QuintBridgeSession)
    (m : InterferenceMatrix)
    (maxSamples : Nat := 2000) (maxSteps : Nat := 20)
    (posBackend : BridgeSimBackend := .rust)
    (mutBackend : BridgeSimBackend := .rust) :
    IO (Except String (QntSpec × QuintExecutionReceipt)) := do
  let posSpec := m.toQntSpec
  let mutants := m.deriveDropSyncMutants
  match ← verifyQntSuiteZeroCliIO sess posSpec mutants "invAll"
      maxSamples maxSteps (min maxSamples 500) (min maxSteps 12)
      posBackend mutBackend with
  | .error e => pure (.error e)
  | .ok rec => pure (.ok (posSpec, rec))

/-- Compile an `OwnershipDiscipline` + sites into `QntSpec` and verify live
through the Zero-CLI Quint FFI session (with optional red-team mutant site sets). -/
def verifyOwnershipDisciplineQuintIO (sess : QuintBridgeSession)
    (d : OwnershipDiscipline)
    (safeSites : List ResourceAccessSite)
    (mutantSiteSets : List (String × List ResourceAccessSite) := [])
    (maxSamples : Nat := 1000) (maxSteps : Nat := 12)
    (backend : BridgeSimBackend := .rust) :
    IO (Except String (QntSpec × QuintExecutionReceipt)) := do
  let posSpec := d.toQntSpec safeSites
  let mutants := mutantSiteSets.map fun (mName, mSites) =>
    d.toQntSpec mSites (some mName)
  match ← verifyQntSuiteZeroCliIO sess posSpec mutants "invAll"
      maxSamples maxSteps (min maxSamples 400) (min maxSteps 10)
      backend backend with
  | .error e => pure (.error e)
  | .ok rec => pure (.ok (posSpec, rec))

/-- Attach a compiled concurrency `QntSpec` and live `QuintExecutionReceipt`
onto any `Target` so `quint-escalation` (`requireLiveQuintReceipt = true`)
verifies both IR findings, sample floor, and 100% mutant kill rate. -/
def attachConcurrencyQuint (spec : QntSpec) (rec : QuintExecutionReceipt)
    (t : Target) : Target :=
  { t with quintSpec? := some spec, quintReceipt? := some rec }

end LeanPoo.Challenge
