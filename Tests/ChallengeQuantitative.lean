import LeanPoo.Challenge.Quantitative

/-!
  Kernel-checked tests for `LeanPoo.Business.Quantitative` and
  `LeanPoo.Challenge.Quantitative` (`0 sorryAx`, `0 native_decide`).
-/

namespace Tests.ChallengeQuantitative

open LeanPoo.Business
open LeanPoo.Challenge

/-! ## 1. Cross-Pool Isolation (Movable Msections vs C-Malloc Still Objects) -/

structure GcSizingState where
  liveMovableSecs : Int
  occStillWords : Int
  reqStillWords : Int
  usableWordsPerSec : Int
  deriving DecidableEq, Repr

def cleanMovableTarget (s : GcSizingState) : Int :=
  s.liveMovableSecs + s.reqStillWords / s.usableWordsPerSec + 2

def cleanFreeHeadroom (s : GcSizingState) : Int :=
  (cleanMovableTarget s * s.usableWordsPerSec + s.occStillWords) -
    (s.liveMovableSecs * s.usableWordsPerSec + s.occStillWords)

def gcPoolIsolationLaw : PoolIsolationLaw GcSizingState where
  name := "movable-vs-still-isolation"
  poolADemand := cleanMovableTarget
  freeHeadroom := cleanFreeHeadroom
  perturbPoolB := fun s Δ => { s with occStillWords := s.occStillWords + Δ }
  demand_invariant := by
    intro s Δ _
    rfl
  headroom_cancels := by
    intro s Δ _
    unfold cleanFreeHeadroom cleanMovableTarget
    dsimp only
    omega

def cleanSample : PoolIsolationSample :=
  PoolIsolationSample.ofLaw gcPoolIsolationLaw "add-493MB-still"
    { liveMovableSecs := 27, occStillWords := 0, reqStillWords := 2097152, usableWordsPerSec := 130944 }
    64618496

theorem cleanSample_passes :
    (evalPoolIsolationSamples "gc-still-rss" [cleanSample]).isPassed = true := by
  decide

/-- Double-counting bug (billing `occStillWords` into movable msections) is
refuted immediately with a concrete counterexample. -/
def buggyDoubleCountSample : PoolIsolationSample :=
  { label := "buggy-demand-still-double-count"
    delta := 64618496
    poolADemandBase := 45
    poolADemandPerturbed := 538
    freeHeadroomBase := 261888
    freeHeadroomPerturbed := 64880384 }

theorem buggyDoubleCount_refuted :
    (evalPoolIsolationSamples "gc-still-rss" [buggyDoubleCountSample]).statusTag = "refuted" := by
  rfl

/-! ## 2. Dual-Sided Anti-Storm & Anti-Leak Gate -/

structure StillEscInput where
  crowded : Bool
  matStillGrew : Bool
  churnExceeded : Bool
  deriving DecidableEq, Repr

def cleanEscalate (x : StillEscInput) : Bool :=
  x.crowded || x.matStillGrew || x.churnExceeded

def gcDualSidedLaw : DualSidedGateLaw StillEscInput where
  name := "still-alloc-major-escalation"
  escalate := cleanEscalate
  steadyState := fun x => x.crowded = false ∧ x.matStillGrew = false ∧ x.churnExceeded = false
  criticalPressure := fun x => x.crowded = true ∨ x.matStillGrew = true ∨ x.churnExceeded = true
  witnessSteady := ⟨false, false, false⟩
  witnessCritical := ⟨false, true, false⟩
  witnessSteady_ok := ⟨rfl, rfl, rfl⟩
  witnessCritical_ok := Or.inr (Or.inl rfl)
  anti_storm := by
    intro x ⟨h1, h2, h3⟩
    simp [cleanEscalate, h1, h2, h3]
  anti_leak := by
    intro x h
    rcases h with h1 | h2 | h3
    · simp [cleanEscalate, h1]
    · simp [cleanEscalate, h2]
    · simp [cleanEscalate, h3]

def cleanDualBundle : DualSidedGateBundle :=
  { gateName := "still-alloc-major-escalation"
    steadyWitnesses :=
      [ { label := "post-gc-zero-backoff-steady", actualEscalate := cleanEscalate ⟨false, false, false⟩ } ]
    criticalWitnesses :=
      [ { label := "bounded-heap-crowded", actualEscalate := cleanEscalate ⟨true, false, false⟩ },
        { label := "unconfirmed-still-growth", actualEscalate := cleanEscalate ⟨false, true, false⟩ },
        { label := "post-major-churn-exceeded", actualEscalate := cleanEscalate ⟨false, false, true⟩ } ]
    stormMutantKilled := true
    leakMutantKilled := true }

theorem cleanDualBundle_passes :
    (evalDualSidedGate cleanDualBundle).isPassed = true := rfl

theorem oneSidedBundle_caught_as_translatorTrap :
    (evalDualSidedGate { cleanDualBundle with stormMutantKilled := false }).statusTag =
      "translator-trap" := rfl

theorem stormingGate_refuted :
    (evalDualSidedGate
      { cleanDualBundle with
        steadyWitnesses := [{ label := "zero-backoff-storm", actualEscalate := true }] }).statusTag =
      "refuted" := rfl

/-! ## 3. Cartesian `(Operation × Phase)` Barrier Matrix -/

def gcBarrierMatrixClean : PhaseObligationMatrix String String where
  name := "gambit-satb-barrier-matrix"
  ops := ["___GC_STORE_SLOT", "___GC_MOVE_SLOTS", "___set_data_rc", "___GLOBALVARSET"]
  phases := ["IM_SYNC", "CONCURRENT_MARK"]
  requires := fun _ _ => true
  enforces := fun _ _ => true

def gcBarrierMatrixMissingMoveSlots : PhaseObligationMatrix String String :=
  { gcBarrierMatrixClean with
    enforces := fun op ph => !(op == "___GC_MOVE_SLOTS" && ph == "IM_SYNC") }

theorem cleanMatrix_passes :
    (evalPhaseBarrierMatrix { matrixName := "satb", matrix := gcBarrierMatrixClean }).isPassed = true := rfl

theorem missingMoveSlots_caught_as_openGap :
    (evalPhaseBarrierMatrix { matrixName := "satb", matrix := gcBarrierMatrixMissingMoveSlots }).statusTag =
      "open-gap" := rfl

/-! ## 4. Parametric Scale (Anti-Hardcoding) & Fail-Closed Fault (Anti-Defensive) -/

def quotaScaleLaw : ParametricScaleLaw Nat Nat Bool where
  name := "parametric-quota-ceiling"
  admissible := fun cap => cap ≥ 1
  spec := fun cap req => req ≤ cap
  invariantAt := fun cap => cap ≥ 1
  cfgLow := 4
  cfgHigh := 16
  witnessInput := 8
  cfgLow_admissible := by omega
  cfgHigh_admissible := by omega
  invariant_all_scales := fun _ h => h
  spec_responsive := by decide

def cleanScaleBundle : ParametricScaleBundle where
  suiteName := "quota-scale"
  samples :=
    [ { label := "scale-4-vs-16"
        cfgLowLabel := "4"
        cfgHighLabel := "16"
        invariantLowHolds := true
        invariantHighHolds := true
        specDistinguishes := true
        implMatchesLow := true
        implMatchesHigh := true
        implVariesWithCfg := true } ]
  hardcodeMutantKilled := true

def hardcodedScaleBundle : ParametricScaleBundle where
  suiteName := "quota-scale-hardcoded"
  samples :=
    [ { label := "scale-4-vs-16-hardcoded"
        cfgLowLabel := "4"
        cfgHighLabel := "16"
        invariantLowHolds := true
        invariantHighHolds := true
        specDistinguishes := true
        implMatchesLow := true
        implMatchesHigh := true
        implVariesWithCfg := false } ]
  hardcodeMutantKilled := true

theorem cleanScaleBundle_passes :
    (evalParametricScale cleanScaleBundle).isPassed = true := rfl

theorem hardcodedScaleBundle_refuted :
    (evalParametricScale hardcodedScaleBundle).statusTag = "refuted" := rfl

def strictParserFailClosedLaw : FailClosedFaultLaw Int String Nat where
  name := "nonneg-parser-fail-closed"
  eval := fun x => if 0 ≤ x then .ok x.toNat else .error "negative-input"
  nominalDomain := fun x => 0 ≤ x
  faultDomain := fun x => x < 0
  witnessNominal := 5
  witnessFault := -1
  witnessNominal_ok := by omega
  witnessFault_ok := by omega
  nominal_succeeds := fun x h => ⟨x.toNat, by simp [h]⟩
  fault_fails_closed := fun x h => ⟨"negative-input", by
    have hNot : ¬ (0 ≤ x) := by omega
    simp [hNot]⟩

def cleanFaultBundle : FailClosedFaultBundle where
  suiteName := "nonneg-parser"
  samples :=
    [ { label := "nominal-5", isFault := false, returnedError := false },
      { label := "fault-neg1", isFault := true, returnedError := true } ]
  silentFallbackMutantKilled := true

def defensiveFallbackBundle : FailClosedFaultBundle where
  suiteName := "nonneg-parser-defensive"
  samples :=
    [ { label := "nominal-5", isFault := false, returnedError := false },
      { label := "fault-neg1-swallowed", isFault := true, returnedError := false } ]
  silentFallbackMutantKilled := true

theorem cleanFaultBundle_passes :
    (evalFailClosedFault cleanFaultBundle).isPassed = true := rfl

theorem defensiveFallbackBundle_refuted :
    (evalFailClosedFault defensiveFallbackBundle).statusTag = "refuted" := rfl

/-! ## 6. Stateful Fail-Closed Frame Law & Black-Box Behavioral Contract -/

structure QuotaLedger where
  used : Nat
  limit : Nat
  deriving DecidableEq, Repr

def cleanLedgerStep (s : QuotaLedger) (req : Nat) : QuotaLedger × Except String Nat :=
  if req = 0 || s.used + req > s.limit then
    (s, .error "rejected")
  else
    ({ s with used := s.used + req }, .ok (s.used + req))

def ledgerStatefulLaw : StatefulFailClosedLaw QuotaLedger Nat String Nat where
  name := "quota-ledger-atomic-fail-closed"
  inv := fun s => s.used ≤ s.limit
  step := cleanLedgerStep
  nominalDomain := fun s req => 0 < req ∧ s.used + req ≤ s.limit
  faultDomain := fun s req => req = 0 ∨ s.used + req > s.limit
  witnessState := { used := 10, limit := 100 }
  witnessNominal := 25
  witnessFault := 95
  witnessState_inv := by decide
  witnessNominal_ok := by decide
  witnessFault_ok := by decide
  nominal_preserves := by
    intro s req _ hNom
    have hCond : (req = 0 || decide (s.used + req > s.limit)) = false := by
      have h1 : req ≠ 0 := by omega
      have h2 : ¬ (s.used + req > s.limit) := by omega
      simp [h1, h2]
    unfold cleanLedgerStep
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hNom.2, s.used + req, rfl⟩
  fault_frames_and_errors := by
    intro s req _ hFault
    unfold cleanLedgerStep
    have hEq : (if req = 0 || s.used + req > s.limit then
        (s, Except.error "rejected")
      else
        ({ s with used := s.used + req }, Except.ok (s.used + req))) = (s, Except.error "rejected") := by
      split
      · rfl
      · rename_i hNot
        rcases hFault with h0 | hGt
        · exact False.elim (hNot (by simp [h0]))
        · exact False.elim (hNot (by simp [hGt]))
    rw [hEq]
    exact ⟨rfl, "rejected", rfl⟩

def cleanBehavioralBundle : BehavioralContractBundle where
  contractName := "quota-ledger-blackbox"
  scaleSamples :=
    [ { label := "scale-100-vs-1000"
        cfgLowLabel := "limit=100"
        cfgHighLabel := "limit=1000"
        invariantLowHolds := true
        invariantHighHolds := true
        specDistinguishes := true
        implMatchesLow := true
        implMatchesHigh := true
        implVariesWithCfg := true } ]
  faultVectors :=
    [ { label := "fault-overflow-atomic", returnedError := true, stateUnchanged := true },
      { label := "fault-zero-req-atomic", returnedError := true, stateUnchanged := true } ]
  nominalVectors :=
    [ { label := "nominal-req-25", returnedError := false, outputMatchesSpec := true, invariantPreserved := true } ]
  hardcodeMutantKilled := true
  silentFallbackMutantKilled := true
  partialMutationMutantKilled := true

theorem cleanBehavioralBundle_passes :
    (evalBehavioralContract cleanBehavioralBundle).isPassed = true := rfl

theorem partialMutationFault_refuted :
    (evalBehavioralContract
      { cleanBehavioralBundle with
        faultVectors := [{ label := "mutated-before-error", returnedError := true, stateUnchanged := false }] }).statusTag =
      "refuted" := rfl

theorem missingPartialMutant_translatorTrap :
    (evalBehavioralContract
      { cleanBehavioralBundle with partialMutationMutantKilled := false }).statusTag =
      "translator-trap" := rfl

#print axioms gcPoolIsolationLaw
#print axioms gcDualSidedLaw
#print axioms quotaScaleLaw
#print axioms strictParserFailClosedLaw
#print axioms ledgerStatefulLaw
#print axioms PoolIsolationLaw.zero_cross_pool_bloat
#print axioms DualSidedGateLaw.rejects_always_storm
#print axioms PhaseObligationMatrix.missingCells_nil_iff
#print axioms ParametricScaleLaw.rejects_constant_hardcode
#print axioms FailClosedFaultLaw.rejects_silent_fallback
#print axioms FailClosedFaultLaw.rejects_always_error
#print axioms StatefulFailClosedLaw.rejects_silent_fallback
#print axioms StatefulFailClosedLaw.rejects_partial_mutation_on_fault
#print axioms StatefulFailClosedLaw.rejects_always_error
#print axioms evalPoolIsolationSamples_passed_iff
#print axioms evalDualSidedGate_requires_both_mutants
#print axioms evalPhaseBarrierMatrix_enforces_all
#print axioms evalParametricScale_sound
#print axioms evalFailClosedFault_sound
#print axioms evalBehavioralContract_sound

end Tests.ChallengeQuantitative
