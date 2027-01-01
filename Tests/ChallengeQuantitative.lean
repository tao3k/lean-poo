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

#print axioms gcPoolIsolationLaw
#print axioms gcDualSidedLaw
#print axioms PoolIsolationLaw.zero_cross_pool_bloat
#print axioms DualSidedGateLaw.rejects_always_storm
#print axioms PhaseObligationMatrix.missingCells_nil_iff
#print axioms evalPoolIsolationSamples_passed_iff
#print axioms evalDualSidedGate_requires_both_mutants
#print axioms evalPhaseBarrierMatrix_enforces_all

end Tests.ChallengeQuantitative
