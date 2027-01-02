import LeanPoo.Challenge.Contract
import LeanPoo.Challenge.Refutation
import LeanPoo.Business.Quantitative

/-!
  Quantitative Conservation, Dual-Sided Anti-Storm & Phase-Barrier Matrix
  Challenge Prototypes (`LeanPoo.Challenge.Quantitative`).

  Extends `LeanPoo.Challenge.Audit` via open POO mixins (`addStage`,
  `sealedExtend`, `PrototypeRegistry`) without breaking any existing stage:
  1. `crossPoolConservation`: refutes cross-pool double-counting (e.g. billing
     off-heap C-malloc still memory into movable msection targets) with an
     explicit counterexample witness `(label, baseVal, perturbedVal, delta)`.
  2. `dualSidedGate`: challenges threshold/escalation gates from BOTH sides —
     rejecting storming steady-state false positives, silent-leak false
     negatives, AND one-sided specs that fail to kill mutants on both sides
     (`.translatorTrap`).
  3. `phaseBarrierMatrix`: enforces complete Cartesian `(Operation × Phase)`
     barrier coverage paired with optional host source `CallsiteGuardSpec`
     landing checks (failing closed with `.openGap` on any uncovered cell).

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification

set_option genSizeOf false
set_option genInjectivity false

/-! ## 1. Cross-Pool Conservation / Non-Double-Counting Challenge -/

/-- Decidable probe checking that perturbing external Pool B occupancy by
`delta` leaves Pool A target sizing AND free headroom strictly unchanged. -/
structure PoolIsolationSample where
  label : String
  delta : Int
  poolADemandBase : Int
  poolADemandPerturbed : Int
  freeHeadroomBase : Int
  freeHeadroomPerturbed : Int
  deriving BEq, Repr

/-- A single sample passes iff Pool A demand and free headroom are invariant
under the Pool B perturbation and free headroom remains non-negative. -/
def PoolIsolationSample.passes (s : PoolIsolationSample) : Bool :=
  (s.poolADemandBase == s.poolADemandPerturbed) &&
    (s.freeHeadroomBase == s.freeHeadroomPerturbed) &&
    decide (0 ≤ s.freeHeadroomBase)

/-- Evaluate a suite of cross-pool conservation samples fail-closed:
empty suite → `.vacuous`; any failing sample → `.refuted` with exact diff. -/
def evalPoolIsolationSamples (suiteName : String)
    (samples : List PoolIsolationSample) : Verdict :=
  if samples.isEmpty then
    .vacuous s!"cross-pool conservation suite '{suiteName}' has no perturbation samples"
  else
    match samples.find? fun s => !s.passes with
    | some bad =>
        .refuted s!"cross-pool-conservation:{suiteName}"
          (Json.mkObj
            [ ("sample", .str bad.label),
              ("delta", Lean.toJson bad.delta),
              ("poolADemandBase", Lean.toJson bad.poolADemandBase),
              ("poolADemandPerturbed", Lean.toJson bad.poolADemandPerturbed),
              ("freeHeadroomBase", Lean.toJson bad.freeHeadroomBase),
              ("freeHeadroomPerturbed", Lean.toJson bad.freeHeadroomPerturbed) ])
    | none =>
        .passed (Json.mkObj
          [ ("suite", .str suiteName),
            ("samplesChecked", Lean.toJson samples.length) ])

/-- Construct a `PoolIsolationSample` directly from a `PoolIsolationLaw`. -/
def PoolIsolationSample.ofLaw {State : Type} (law : PoolIsolationLaw State)
    (label : String) (s : State) (Δ : Int) : PoolIsolationSample :=
  let s' := law.perturbPoolB s Δ
  { label := label
    delta := Δ
    poolADemandBase := law.poolADemand s
    poolADemandPerturbed := law.poolADemand s'
    freeHeadroomBase := law.freeHeadroom s
    freeHeadroomPerturbed := law.freeHeadroom s' }

/-- Kernel soundness: every sample generated from a proved `PoolIsolationLaw`
with `0 ≤ Δ` and `0 ≤ law.freeHeadroom s` passes `PoolIsolationSample.passes`. -/
theorem PoolIsolationSample.ofLaw_passes {State : Type}
    (law : PoolIsolationLaw State) (label : String) (s : State) (Δ : Int)
    (hΔ : 0 ≤ Δ) (hFree : 0 ≤ law.freeHeadroom s) :
    (PoolIsolationSample.ofLaw law label s Δ).passes = true := by
  unfold PoolIsolationSample.ofLaw PoolIsolationSample.passes
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨(law.demand_invariant s Δ hΔ).symm, (law.headroom_cancels s Δ hΔ).symm⟩, hFree⟩

/-- Kernel soundness: `evalPoolIsolationSamples` returns `.passed` iff the
suite is non-empty and every sample passes. -/
theorem evalPoolIsolationSamples_passed_iff (suiteName : String)
    (samples : List PoolIsolationSample) :
    (evalPoolIsolationSamples suiteName samples).isPassed = true ↔
      samples ≠ [] ∧ ∀ s ∈ samples, s.passes = true := by
  unfold evalPoolIsolationSamples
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
          have hT := hAll bad hMem
          rw [hT] at hPred
          cases hPred
      | none =>
          simp only [Verdict.isPassed, true_iff]
          intro s hMem
          have hFalse := List.find?_eq_none.mp hFind s hMem
          cases hP : s.passes
          · simp [hP] at hFalse
          · rfl

/-- Open POO prototype adding a cross-pool conservation stage to any pipeline. -/
def crossPoolConservation {Target : Type} (stageName : String)
    (samples : List PoolIsolationSample) : Mixin Target :=
  addStage
    { name := stageName
      category := "quantitative-conservation"
      sealed := true
      run := fun _ _ => evalPoolIsolationSamples stageName samples }

/-! ## 2. Dual-Sided Anti-Storm & Anti-Leak Gate Challenge -/

/-- Decidable witness entry for one side of a dual-sided gate challenge. -/
structure GateWitness where
  label : String
  actualEscalate : Bool
  deriving BEq, Repr

/-- Complete dual-sided challenge bundle for an escalation / GC-mode gate:
- `steadyWitnesses`: MUST all evaluate to `false` (no pause/escalation storm).
- `criticalWitnesses`: MUST all evaluate to `true` (no silent leak/OOM).
- `stormMutantKilled`: at least one over-triggering storm mutant was refuted.
- `leakMutantKilled`: at least one under-triggering leak mutant was refuted. -/
structure DualSidedGateBundle where
  gateName : String
  steadyWitnesses : List GateWitness
  criticalWitnesses : List GateWitness
  stormMutantKilled : Bool
  leakMutantKilled : Bool
  deriving BEq, Repr

/-- Fail-closed evaluator enforcing dual-sided non-vacuity, anti-storm,
anti-leak, and two-sided mutant coverage. -/
def evalDualSidedGate (b : DualSidedGateBundle) : Verdict :=
  if b.steadyWitnesses.isEmpty || b.criticalWitnesses.isEmpty then
    .vacuous s!"dual-sided gate '{b.gateName}' must provide both steady-state and critical-pressure witnesses"
  else
    match b.steadyWitnesses.find? fun w => w.actualEscalate with
    | some badStorm =>
        .refuted s!"dual-sided-anti-storm:{b.gateName}"
          (Json.mkObj
            [ ("witness", .str badStorm.label),
              ("expectedEscalate", .bool false),
              ("actualEscalate", .bool true) ])
    | none =>
        match b.criticalWitnesses.find? fun w => !w.actualEscalate with
        | some badLeak =>
            .refuted s!"dual-sided-anti-leak:{b.gateName}"
              (Json.mkObj
                [ ("witness", .str badLeak.label),
                  ("expectedEscalate", .bool true),
                  ("actualEscalate", .bool false) ])
        | none =>
            let missingMutants : List String :=
              (if b.stormMutantKilled then [] else [s!"{b.gateName}:missing-storm-mutant"]) ++
              (if b.leakMutantKilled then [] else [s!"{b.gateName}:missing-leak-mutant"])
            if !missingMutants.isEmpty then
              .translatorTrap
                s!"dual-sided gate '{b.gateName}' must kill mutants on BOTH sides (storm and leak)"
                missingMutants
            else
              .passed (Json.mkObj
                [ ("gate", .str b.gateName),
                  ("steadyWitnesses", Lean.toJson b.steadyWitnesses.length),
                  ("criticalWitnesses", Lean.toJson b.criticalWitnesses.length),
                  ("dualMutantsKilled", .bool true) ])

/-- Kernel soundness: a one-sided gate suite that omits either a killed storm
mutant or a killed leak mutant can NEVER pass `evalDualSidedGate`. -/
theorem evalDualSidedGate_requires_both_mutants (b : DualSidedGateBundle)
    (hPass : (evalDualSidedGate b).isPassed = true) :
    b.stormMutantKilled = true ∧ b.leakMutantKilled = true := by
  unfold evalDualSidedGate at hPass
  split at hPass
  · simp [Verdict.isPassed] at hPass
  · cases hS : b.steadyWitnesses.find? (fun w => w.actualEscalate) with
    | some _ => simp [hS, Verdict.isPassed] at hPass
    | none =>
        simp only [hS] at hPass
        cases hC : b.criticalWitnesses.find? (fun w => !w.actualEscalate) with
        | some _ => simp [hC, Verdict.isPassed] at hPass
        | none =>
            simp only [hC] at hPass
            cases hSt : b.stormMutantKilled <;> cases hLk : b.leakMutantKilled <;>
              simp [hSt, hLk, Verdict.isPassed] at hPass ⊢

/-- Open POO prototype adding a dual-sided anti-storm/anti-leak gate stage. -/
def dualSidedGate {Target : Type} (stageName : String)
    (bundle : DualSidedGateBundle) : Mixin Target :=
  addStage
    { name := stageName
      category := "dual-sided-gate"
      sealed := true
      run := fun _ _ => evalDualSidedGate bundle }

/-! ## 3. Cartesian `(Operation × Phase)` Barrier Obligation Matrix Challenge -/

/-- Decidable host-bound phase-barrier obligation matrix combining an algebraic
`PhaseObligationMatrix String String` with optional host C/source probes. -/
structure PhaseBarrierMatrixBundle where
  matrixName : String
  matrix : PhaseObligationMatrix String String
  hostGuards : List HostGuardProbe := []

/-- Collect every uncovered `(op, phase)` cell and every failing host callsite
guard into canonical gap tags. -/
def collectPhaseMatrixGaps (b : PhaseBarrierMatrixBundle) : List String :=
  let cellGaps := b.matrix.missingCells.map fun pair =>
    s!"missing-phase-barrier:{b.matrixName}:{pair.1}@{pair.2}"
  let hostGaps := b.hostGuards.flatMap fun g =>
    (evalCallsiteGuardOnText g.spec g.sourceText).map fun pair =>
      s!"host-matrix-guard:{g.label}:{g.filePath}:{pair.1}:{pair.2}"
  cellGaps ++ hostGaps

/-- Fail-closed evaluator for Cartesian `(Operation × Phase)` barrier coverage. -/
def evalPhaseBarrierMatrix (b : PhaseBarrierMatrixBundle) : Verdict :=
  if b.matrix.ops.isEmpty || b.matrix.phases.isEmpty then
    .vacuous s!"phase-barrier matrix '{b.matrixName}' has empty operations or phases"
  else
    match collectPhaseMatrixGaps b with
    | [] =>
        .passed (Json.mkObj
          [ ("matrix", .str b.matrixName),
            ("ops", Lean.toJson b.matrix.ops.length),
            ("phases", Lean.toJson b.matrix.phases.length),
            ("hostGuards", Lean.toJson b.hostGuards.length) ])
    | g :: rest =>
        .openGap (g :: rest)

/-- Kernel completeness: whenever `evalPhaseBarrierMatrix` passes, EVERY
required `(op, phase)` cell in the Cartesian product is enforced. -/
theorem evalPhaseBarrierMatrix_enforces_all (b : PhaseBarrierMatrixBundle)
    (hPass : (evalPhaseBarrierMatrix b).isPassed = true) :
    ∀ op ∈ b.matrix.ops, ∀ ph ∈ b.matrix.phases,
      b.matrix.requires op ph = true → b.matrix.enforces op ph = true := by
  unfold evalPhaseBarrierMatrix at hPass
  split at hPass
  · simp [Verdict.isPassed] at hPass
  · cases hGaps : collectPhaseMatrixGaps b with
    | cons _ _ => simp [hGaps, Verdict.isPassed] at hPass
    | nil =>
        unfold collectPhaseMatrixGaps at hGaps
        have hCellsNil : b.matrix.missingCells = [] := by
          have hMapNil : (b.matrix.missingCells.map fun pair =>
              s!"missing-phase-barrier:{b.matrixName}:{pair.1}@{pair.2}") = [] :=
            (List.append_eq_nil_iff.mp hGaps).1
          exact List.map_eq_nil_iff.mp hMapNil
        exact (b.matrix.missingCells_nil_iff.mp hCellsNil)

/-- Open POO prototype adding a Cartesian phase-barrier matrix stage. -/
def phaseBarrierMatrix {Target : Type} (stageName : String)
    (bundle : PhaseBarrierMatrixBundle) : Mixin Target :=
  addStage
    { name := stageName
      category := "phase-barrier-matrix"
      sealed := true
      run := fun _ _ => evalPhaseBarrierMatrix bundle }

/-! ## 4. Parametric Scale & Anti-Hardcoding Challenge -/

/-- One multi-scale sensitivity sample contrasting two admissible configurations
(`cfgLowLabel`, `cfgHighLabel`) to prove both scale-invariant safety and
configuration responsiveness. -/
structure ParametricScaleSample where
  label : String
  cfgLowLabel : String
  cfgHighLabel : String
  invariantLowHolds : Bool
  invariantHighHolds : Bool
  specDistinguishes : Bool
  implMatchesLow : Bool
  implMatchesHigh : Bool
  implVariesWithCfg : Bool
  deriving BEq, Repr

/-- A parametric scale sample passes iff safety invariants hold at both scales,
the implementation matches the spec at both scales, and whenever the spec
distinguishes the two configs, the implementation also varies (not hardcoded). -/
def ParametricScaleSample.passes (s : ParametricScaleSample) : Bool :=
  s.invariantLowHolds && s.invariantHighHolds &&
    s.implMatchesLow && s.implMatchesHigh &&
    (!s.specDistinguishes || s.implVariesWithCfg)

/-- Complete parametric-scale anti-hardcoding challenge bundle. -/
structure ParametricScaleBundle where
  suiteName : String
  samples : List ParametricScaleSample
  hardcodeMutantKilled : Bool
  deriving BEq, Repr

/-- Fail-closed evaluator for parametric-scale anti-hardcoding sweeps:
- Empty samples → `.vacuous`
- No responsive sample (`specDistinguishes = true`) → `.vacuous`
- Any failing sample → `.refuted` with structured scale witness
- Unkilled hardcoded mutant → `.translatorTrap` -/
def evalParametricScale (b : ParametricScaleBundle) : Verdict :=
  if b.samples.isEmpty then
    .vacuous s!"parametric-scale suite '{b.suiteName}' has no scale samples"
  else if !b.samples.any (fun s => s.specDistinguishes) then
    .vacuous s!"parametric-scale suite '{b.suiteName}' has no configuration-distinguishing sample"
  else
    match b.samples.find? fun s => !s.passes with
    | some bad =>
        .refuted s!"parametric-scale:{b.suiteName}"
          (Json.mkObj
            [ ("sample", .str bad.label),
              ("cfgLow", .str bad.cfgLowLabel),
              ("cfgHigh", .str bad.cfgHighLabel),
              ("invariantLowHolds", .bool bad.invariantLowHolds),
              ("invariantHighHolds", .bool bad.invariantHighHolds),
              ("implMatchesLow", .bool bad.implMatchesLow),
              ("implMatchesHigh", .bool bad.implMatchesHigh),
              ("specDistinguishes", .bool bad.specDistinguishes),
              ("implVariesWithCfg", .bool bad.implVariesWithCfg) ])
    | none =>
        if !b.hardcodeMutantKilled then
          .translatorTrap
            s!"parametric-scale suite '{b.suiteName}' must refute at least one hardcoded-constant mutant"
            [s!"{b.suiteName}:missing-hardcode-mutant"]
        else
          .passed (Json.mkObj
            [ ("suite", .str b.suiteName),
              ("samplesChecked", Lean.toJson b.samples.length),
              ("hardcodeMutantKilled", .bool true) ])

/-- Kernel soundness: `evalParametricScale` passes only when the suite is
non-empty, includes at least one responsive sample, every sample passes, and a
hardcoded-constant mutant was refuted. -/
theorem evalParametricScale_sound (b : ParametricScaleBundle)
    (hPass : (evalParametricScale b).isPassed = true) :
    b.samples ≠ [] ∧
      (∀ s ∈ b.samples, s.passes = true) ∧
      b.hardcodeMutantKilled = true := by
  unfold evalParametricScale at hPass
  cases hSamples : b.samples with
  | nil => simp [hSamples, Verdict.isPassed] at hPass
  | cons hd tl =>
      simp only [hSamples, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hPass
      split at hPass
      · simp [Verdict.isPassed] at hPass
      · cases hFind : (hd :: tl).find? (fun s => !s.passes) with
        | some _ => simp [hFind, Verdict.isPassed] at hPass
        | none =>
            simp only [hFind] at hPass
            cases hMut : b.hardcodeMutantKilled with
            | false => simp [hMut, Verdict.isPassed] at hPass
            | true =>
                refine ⟨by simp, ?_, rfl⟩
                intro s hMem
                have hFalse := List.find?_eq_none.mp hFind s hMem
                cases hP : s.passes
                · simp [hP] at hFalse
                · rfl

/-- Open POO prototype adding a parametric-scale anti-hardcoding stage. -/
def parametricScale {Target : Type} (stageName : String)
    (bundle : ParametricScaleBundle) : Mixin Target :=
  addStage
    { name := stageName
      category := "parametric-scale"
      sealed := true
      run := fun _ _ => evalParametricScale bundle }

/-! ## 5. Fail-Closed Fault-Injection Challenge (Anti-Defensive Programming) -/

/-- One fault-injection or nominal probe checking fail-closed error handling. -/
structure FailClosedFaultSample where
  label : String
  isFault : Bool
  returnedError : Bool
  deriving BEq, Repr

/-- A fault sample must fail closed (`returnedError = true`); a nominal sample
must succeed (`returnedError = false`). -/
def FailClosedFaultSample.passes (s : FailClosedFaultSample) : Bool :=
  s.returnedError == s.isFault

/-- Complete anti-defensive-programming fault-injection bundle requiring BOTH
nominal progress, fail-closed fault rejection, and a killed silent-fallback
defensive mutant. -/
structure FailClosedFaultBundle where
  suiteName : String
  samples : List FailClosedFaultSample
  silentFallbackMutantKilled : Bool
  deriving BEq, Repr

/-- Fail-closed evaluator catching silent AI defensive fallbacks and vacuous
reject-all stubs alike. -/
def evalFailClosedFault (b : FailClosedFaultBundle) : Verdict :=
  if !b.samples.any (fun s => s.isFault) || !b.samples.any (fun s => !s.isFault) then
    .vacuous s!"fail-closed fault suite '{b.suiteName}' requires both fault and nominal samples"
  else
    match b.samples.find? fun s => !s.passes with
    | some bad =>
        .refuted
          (if bad.isFault then s!"defensive-fallback-swallowed-fault:{b.suiteName}"
           else s!"nominal-input-rejected:{b.suiteName}")
          (Json.mkObj
            [ ("sample", .str bad.label),
              ("isFault", .bool bad.isFault),
              ("returnedError", .bool bad.returnedError) ])
    | none =>
        if !b.silentFallbackMutantKilled then
          .translatorTrap
            s!"fail-closed fault suite '{b.suiteName}' must refute a silent-fallback defensive mutant"
            [s!"{b.suiteName}:missing-silent-fallback-mutant"]
        else
          .passed (Json.mkObj
            [ ("suite", .str b.suiteName),
              ("samplesChecked", Lean.toJson b.samples.length),
              ("silentFallbackMutantKilled", .bool true) ])

/-- Kernel soundness: `evalFailClosedFault` passes only when every fault fails
closed, every nominal sample succeeds, and a silent-fallback defensive mutant
was refuted. -/
theorem evalFailClosedFault_sound (b : FailClosedFaultBundle)
    (hPass : (evalFailClosedFault b).isPassed = true) :
    (∀ s ∈ b.samples, s.returnedError = s.isFault) ∧
      b.silentFallbackMutantKilled = true := by
  unfold evalFailClosedFault at hPass
  split at hPass
  · simp [Verdict.isPassed] at hPass
  · cases hFind : b.samples.find? (fun s => !s.passes) with
    | some _ => simp [hFind, Verdict.isPassed] at hPass
    | none =>
        simp only [hFind] at hPass
        cases hMut : b.silentFallbackMutantKilled with
        | false => simp [hMut, Verdict.isPassed] at hPass
        | true =>
            refine ⟨?_, rfl⟩
            intro s hMem
            have hFalse := List.find?_eq_none.mp hFind s hMem
            cases hP : s.passes with
            | false => simp [hP] at hFalse
            | true =>
                unfold FailClosedFaultSample.passes at hP
                exact beq_iff_eq.mp hP

/-- Open POO prototype adding an anti-defensive-programming fault-injection stage. -/
def failClosedFault {Target : Type} (stageName : String)
    (bundle : FailClosedFaultBundle) : Mixin Target :=
  addStage
    { name := stageName
      category := "fail-closed-fault"
      sealed := true
      run := fun _ _ => evalFailClosedFault bundle }

/-! ## 6. Syntax-Independent Black-Box Behavioral Contract Challenge -/

/-- One observable fault-frame execution vector produced by running an opaque
candidate implementation (Lean model, FFI call, or real compiled Rust/C/Scheme
binary) on a fault input: requires BOTH `.error` return AND unchanged state. -/
structure BehavioralFaultVector where
  label : String
  returnedError : Bool
  stateUnchanged : Bool
  deriving BEq, Repr

def BehavioralFaultVector.passes (v : BehavioralFaultVector) : Bool :=
  v.returnedError && v.stateUnchanged

/-- One observable nominal execution vector verifying non-degenerate progress,
specification output agreement, and post-state invariant preservation. -/
structure BehavioralNominalVector where
  label : String
  returnedError : Bool
  outputMatchesSpec : Bool
  invariantPreserved : Bool
  deriving BEq, Repr

def BehavioralNominalVector.passes (v : BehavioralNominalVector) : Bool :=
  !v.returnedError && v.outputMatchesSpec && v.invariantPreserved

/-- Complete syntax-independent black-box behavioral contract bundle uniting:
1. Multi-scale parametric sensitivity (`scaleSamples` — catches ANY hardcoding),
2. Stateful fail-closed fault frame (`faultVectors` — catches ANY defensive
   fallback, clamping, or partial mutation regardless of syntax),
3. Nominal progress & spec equivalence (`nominalVectors` — catches degenerate
   reject-all stubs & behavioral drift),
4. 3-class anti-translator mutant kill (`hardcodeMutantKilled`,
   `silentFallbackMutantKilled`, `partialMutationMutantKilled`). -/
structure BehavioralContractBundle where
  contractName : String
  scaleSamples : List ParametricScaleSample
  faultVectors : List BehavioralFaultVector
  nominalVectors : List BehavioralNominalVector
  hardcodeMutantKilled : Bool
  silentFallbackMutantKilled : Bool
  partialMutationMutantKilled : Bool
  deriving BEq, Repr

/-- Fail-closed evaluator for syntax-independent behavioral contracts. -/
def evalBehavioralContract (b : BehavioralContractBundle) : Verdict :=
  if b.scaleSamples.isEmpty || !b.scaleSamples.any (fun s => s.specDistinguishes) then
    .vacuous s!"behavioral contract '{b.contractName}' requires at least one config-distinguishing scale sample"
  else if b.faultVectors.isEmpty || b.nominalVectors.isEmpty then
    .vacuous s!"behavioral contract '{b.contractName}' requires non-empty fault and nominal vectors"
  else
    match b.scaleSamples.find? fun s => !s.passes with
    | some bad =>
        .refuted s!"behavioral-hardcode-or-scale:{b.contractName}"
          (Json.mkObj
            [ ("vector", .str bad.label),
              ("cfgLow", .str bad.cfgLowLabel),
              ("cfgHigh", .str bad.cfgHighLabel),
              ("implVariesWithCfg", .bool bad.implVariesWithCfg) ])
    | none =>
      match b.faultVectors.find? fun v => !v.passes with
      | some bad =>
          .refuted
            (if !bad.returnedError then s!"behavioral-defensive-fallback:{b.contractName}"
             else s!"behavioral-partial-mutation-on-fault:{b.contractName}")
            (Json.mkObj
              [ ("vector", .str bad.label),
                ("returnedError", .bool bad.returnedError),
                ("stateUnchanged", .bool bad.stateUnchanged) ])
      | none =>
        match b.nominalVectors.find? fun v => !v.passes with
        | some bad =>
            .refuted s!"behavioral-nominal-drift:{b.contractName}"
              (Json.mkObj
                [ ("vector", .str bad.label),
                  ("returnedError", .bool bad.returnedError),
                  ("outputMatchesSpec", .bool bad.outputMatchesSpec),
                  ("invariantPreserved", .bool bad.invariantPreserved) ])
        | none =>
          if !b.hardcodeMutantKilled || !b.silentFallbackMutantKilled || !b.partialMutationMutantKilled then
            .translatorTrap
              s!"behavioral contract '{b.contractName}' must kill hardcode, silent-fallback, and partial-mutation mutants"
              [s!"{b.contractName}:incomplete-behavioral-mutant-kill"]
          else
            .passed (Json.mkObj
              [ ("contract", .str b.contractName),
                ("scaleSamples", Lean.toJson b.scaleSamples.length),
                ("faultVectors", Lean.toJson b.faultVectors.length),
                ("nominalVectors", Lean.toJson b.nominalVectors.length),
                ("allThreeMutantClassesKilled", .bool true) ])

/-- **Kernel Soundness Theorem**: passing `evalBehavioralContract` guarantees
non-vacuous multi-scale, fault, and nominal coverage, zero hardcoding, zero
silent fallbacks, zero partial fault mutations, and all 3 anti-translator
mutant classes killed. -/
theorem evalBehavioralContract_sound (b : BehavioralContractBundle)
    (hPass : (evalBehavioralContract b).isPassed = true) :
    (∀ s ∈ b.scaleSamples, s.passes = true) ∧
      (∀ v ∈ b.faultVectors, v.returnedError = true ∧ v.stateUnchanged = true) ∧
      (∀ v ∈ b.nominalVectors, v.returnedError = false ∧ v.outputMatchesSpec = true ∧ v.invariantPreserved = true) ∧
      b.hardcodeMutantKilled = true ∧
      b.silentFallbackMutantKilled = true ∧
      b.partialMutationMutantKilled = true := by
  unfold evalBehavioralContract at hPass
  split at hPass
  · simp [Verdict.isPassed] at hPass
  · split at hPass
    · simp [Verdict.isPassed] at hPass
    · cases hS : b.scaleSamples.find? (fun s => !s.passes) with
      | some _ => simp [hS, Verdict.isPassed] at hPass
      | none =>
        simp only [hS] at hPass
        cases hF : b.faultVectors.find? (fun v => !v.passes) with
        | some _ => simp [hF, Verdict.isPassed] at hPass
        | none =>
          simp only [hF] at hPass
          cases hN : b.nominalVectors.find? (fun v => !v.passes) with
          | some _ => simp [hN, Verdict.isPassed] at hPass
          | none =>
            simp only [hN] at hPass
            cases hM1 : b.hardcodeMutantKilled <;>
              cases hM2 : b.silentFallbackMutantKilled <;>
              cases hM3 : b.partialMutationMutantKilled <;>
              simp [hM1, hM2, hM3, Verdict.isPassed] at hPass ⊢
            refine ⟨?_, ?_, ?_⟩
            · intro s hMem
              have hFalse := List.find?_eq_none.mp hS s hMem
              cases hP : s.passes
              · simp [hP] at hFalse
              · rfl
            · intro v hMem
              have hFalse := List.find?_eq_none.mp hF v hMem
              cases hP : v.passes with
              | false => simp [hP] at hFalse
              | true =>
                unfold BehavioralFaultVector.passes at hP
                exact Bool.and_eq_true_iff.mp hP
            · intro v hMem
              have hFalse := List.find?_eq_none.mp hN v hMem
              cases hP : v.passes with
              | false => simp [hP] at hFalse
              | true =>
                unfold BehavioralNominalVector.passes at hP
                rcases Bool.and_eq_true_iff.mp hP with ⟨hLeft, hInv⟩
                rcases Bool.and_eq_true_iff.mp hLeft with ⟨hNoErr, hMatch⟩
                have hErrFalse : v.returnedError = false := by
                  cases hE : v.returnedError <;> simp [hE] at hNoErr ⊢
                exact ⟨hErrFalse, hMatch, hInv⟩

/-- Open POO prototype adding a syntax-independent black-box behavioral
contract stage. -/
def behavioralContract {Target : Type} (stageName : String)
    (bundle : BehavioralContractBundle) : Mixin Target :=
  addStage
    { name := stageName
      category := "behavioral-contract"
      sealed := true
      run := fun _ _ => evalBehavioralContract bundle }

/-! ## 6. Higher-Dimension `prototypes+` Stages (`interleaving-schedule`, `state-migration`) -/

private theorem findSome?_some_of_mem_quant {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (x : α) (y : β), x ∈ xs → f x = some y → ∃ z, xs.findSome? f = some z
  | [], _, _, hMem, _ => by cases hMem
  | a :: xs, x, y, hMem, hFx => by
      simp only [List.findSome?]
      cases ha : f a with
      | some z => exact ⟨z, rfl⟩
      | none =>
          rcases List.mem_cons.mp hMem with rfl | hTail
          · rw [hFx] at ha; cases ha
          · exact findSome?_some_of_mem_quant f xs x y hTail hFx

/-- `interleaving-schedule` evaluator: detects adversarial action-reordering /
MEV & concurrency order-dependence divergences. -/
def evalInterleavingSchedule (_b : Budget) (target : Target) : Verdict :=
  if target.interleavingProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero interleaving-schedule probes"
  else
    match target.interleavingProbes.findSome? fun p =>
        p.search.map fun witness => (p.label, witness) with
    | some (lbl, witness) => .refuted s!"interleaving-schedule:{lbl}" witness
    | none =>
        .passed (Json.mkObj
          [ ("interleavingProbesChecked", Lean.toJson target.interleavingProbes.length),
            ("orderDivergencesFound", Lean.toJson (0 : Nat)) ])

def interleavingScheduleStage : Stage Target where
  name := "interleaving-schedule"
  category := "higher-dim-interleaving"
  sealed := false
  run := evalInterleavingSchedule

def interleavingSchedule : Mixin Target := addStage interleavingScheduleStage

theorem interleavingScheduleStage_rejects_divergence
    (b : Budget) (target : Target) (p : InterleavingProbe) (w : Json)
    (hMem : p ∈ target.interleavingProbes) (hHit : p.search = some w) :
    (interleavingScheduleStage.run b target).isPassed = false := by
  unfold interleavingScheduleStage evalInterleavingSchedule
  dsimp only
  cases hEmp : target.interleavingProbes.isEmpty with
  | true =>
      have hNil : target.interleavingProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem_quant
        (fun q : InterleavingProbe => q.search.map fun j => (q.label, j))
        target.interleavingProbes p (p.label, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- `state-migration` evaluator: detects cross-version state migration breakages
where valid prior-schema states violate new-schema invariants after migration. -/
def evalStateMigration (_b : Budget) (target : Target) : Verdict :=
  if target.migrationProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero state-migration probes"
  else
    match target.migrationProbes.findSome? fun p =>
        p.search.map fun witness => (p.label, witness) with
    | some (lbl, witness) => .refuted s!"state-migration:{lbl}" witness
    | none =>
        .passed (Json.mkObj
          [ ("migrationProbesChecked", Lean.toJson target.migrationProbes.length),
            ("migrationBreakagesFound", Lean.toJson (0 : Nat)) ])

def stateMigrationStage : Stage Target where
  name := "state-migration"
  category := "higher-dim-migration"
  sealed := false
  run := evalStateMigration

def stateMigration : Mixin Target := addStage stateMigrationStage

theorem stateMigrationStage_rejects_breakage
    (b : Budget) (target : Target) (p : StateMigrationProbe) (w : Json)
    (hMem : p ∈ target.migrationProbes) (hHit : p.search = some w) :
    (stateMigrationStage.run b target).isPassed = false := by
  unfold stateMigrationStage evalStateMigration
  dsimp only
  cases hEmp : target.migrationProbes.isEmpty with
  | true =>
      have hNil : target.migrationProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem_quant
        (fun q : StateMigrationProbe => q.search.map fun j => (q.label, j))
        target.migrationProbes p (p.label, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- Open registry extension exposing `interleaving-schedule` and `state-migration`
for dynamic JSON-POO `"prototypes+"` scheduling. -/
def orderAndMigrationRegistry : List (String × Mixin Target) :=
  [ ("interleaving-schedule", interleavingSchedule),
    ("state-migration", stateMigration) ]

/-- `isomorphic-perturbation` evaluator: detects hardcoding, reward-hacking
shortcuts, representation-dependent spec drift, and silent-fork defensive
fallbacks via kernel-checked semantic equivariance refutation. -/
def evalIsomorphicPerturbation (_b : Budget) (target : Target) : Verdict :=
  if target.isomorphicProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero isomorphic-perturbation probes"
  else
    match target.isomorphicProbes.findSome? fun p =>
        p.search.map fun witness => (p.label, witness) with
    | some (lbl, witness) => .refuted s!"isomorphic-perturbation:{lbl}" witness
    | none =>
        .passed (Json.mkObj
          [ ("isomorphicProbesChecked", Lean.toJson target.isomorphicProbes.length),
            ("equivarianceBreakagesFound", Lean.toJson (0 : Nat)) ])

def isomorphicPerturbationStage : Stage Target where
  name := "isomorphic-perturbation"
  category := "higher-dim-equivariance"
  sealed := false
  run := evalIsomorphicPerturbation

def isomorphicPerturbation : Mixin Target := addStage isomorphicPerturbationStage

theorem isomorphicPerturbationStage_rejects_breakage
    (b : Budget) (target : Target) (p : IsomorphicProbe) (w : Json)
    (hMem : p ∈ target.isomorphicProbes) (hHit : p.search = some w) :
    (isomorphicPerturbationStage.run b target).isPassed = false := by
  unfold isomorphicPerturbationStage evalIsomorphicPerturbation
  dsimp only
  cases hEmp : target.isomorphicProbes.isEmpty with
  | true =>
      have hNil : target.isomorphicProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem_quant
        (fun q : IsomorphicProbe => q.search.map fun j => (q.label, j))
        target.isomorphicProbes p (p.label, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- Open registry extension exposing `isomorphic-perturbation` for dynamic
JSON-POO `"prototypes+"` scheduling. -/
def equivarianceRegistry : List (String × Mixin Target) :=
  [ ("isomorphic-perturbation", isomorphicPerturbation) ]

end LeanPoo.Challenge
