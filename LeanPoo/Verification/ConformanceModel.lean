import LeanPoo.Quint.Cache

/-!
  Pure Conformance, Fault-Injection & Cache-Identity Models
  (`LeanPoo.Verification.ConformanceModel`).

  Zero-IO formal core for `LeanPoo.Verification.Conformance` with kernel-proved
  anti-confirmation-bias soundness theorems (`0 sorryAx`, `0 native_decide`):
  - `conformance_sound_rejects_divergence`
  - `applyUniqueFault_rejects_ambiguous_or_missing`
  - `fault_campaign_sound_rejects_surviving_mutant`
  - `conformance_cache_invalidated_by_spec_change`
  - `conformance_cache_invalidated_by_watch_change`
-/

namespace LeanPoo.Verification

/-- Verdict of replaying one generated trace against a real implementation. -/
structure TraceReplayVerdict where
  traceIndex : Nat
  quintGenerated : Bool
  implExitZero : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- A trace replay conforms iff the trace generated cleanly, the real
implementation accepted every state transition, and neither watchdog tripped. -/
def TraceReplayVerdict.conforms (v : TraceReplayVerdict) : Bool :=
  v.quintGenerated && v.implExitZero && !v.timedOut && !v.oomKilled

/-- A differential conformance campaign passes iff it executed at least one
trace and EVERY trace conformed to the real implementation. -/
def conformanceCampaignPassed (verdicts : List TraceReplayVerdict) : Bool :=
  !verdicts.isEmpty && verdicts.all TraceReplayVerdict.conforms

/-- Anti-confirmation-bias theorem 1: any single real-implementation divergence
(or failed trace generation / timeout / OOM) forces the entire conformance
campaign to fail — zero silent passes. -/
theorem conformance_sound_rejects_divergence (verdicts : List TraceReplayVerdict)
    (v : TraceReplayVerdict) (hMem : v ∈ verdicts)
    (hBad : v.implExitZero = false ∨ v.quintGenerated = false ∨
            v.timedOut = true ∨ v.oomKilled = true) :
    conformanceCampaignPassed verdicts = false := by
  unfold conformanceCampaignPassed
  have hNotConf : v.conforms = false := by
    unfold TraceReplayVerdict.conforms
    rcases hBad with h | h | h | h <;> simp [h]
  have hAllFalse : verdicts.all TraceReplayVerdict.conforms = false := by
    rw [List.all_eq_false]
    exact ⟨v, hMem, by simp [hNotConf]⟩
  simp [hAllFalse]

/-- Count non-overlapping occurrences of `needle` in `haystack` (via `splitOn`). -/
def countOccurrences (haystack needle : String) : Nat :=
  if needle.isEmpty then 0
  else (haystack.splitOn needle).length - 1

/-- Apply a fault substitution ONLY when `original` occurs strictly once in
`source` (rejecting stale/missing or ambiguous fault definitions). -/
def applyUniqueFault (source original mutant : String) : Option String :=
  if countOccurrences source original == 1 then
    some (source.replace original mutant)
  else
    none

/-- Soundness of unique fault injection: missing (`0`) or ambiguous (`>= 2`)
fault anchors are deterministically rejected (`none`). -/
theorem applyUniqueFault_rejects_ambiguous_or_missing (source original mutant : String)
    (hNe : countOccurrences source original ≠ 1) :
    applyUniqueFault source original mutant = none := by
  unfold applyUniqueFault
  have hF : (countOccurrences source original == 1) = false := by
    simp [beq_eq_false_iff_ne, hNe]
  simp [hF]

/-- Verdict of one injected fault case against an oracle. -/
structure FaultCaseVerdict where
  caseName : String
  uniqueAnchor : Bool
  oracleRejectedFault : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- A fault case is killed iff the fault anchor matched uniquely, the oracle
actively rejected the mutated model, and neither resource guard tripped. -/
def FaultCaseVerdict.killed (v : FaultCaseVerdict) : Bool :=
  v.uniqueAnchor && v.oracleRejectedFault && !v.timedOut && !v.oomKilled

/-- A red-team fault campaign passes iff the intact baseline passed, at least
one fault was tested, and EVERY injected fault was killed by the oracle. -/
def faultCampaignPassed (baselinePassed : Bool) (verdicts : List FaultCaseVerdict) : Bool :=
  baselinePassed && !verdicts.isEmpty && verdicts.all FaultCaseVerdict.killed

/-- Anti-confirmation-bias theorem 2: any surviving mutant (an injected bug
that the oracle failed to reject) forces the fault campaign to fail, catching
vacuous invariants or weak test suites. -/
theorem fault_campaign_sound_rejects_surviving_mutant (baselinePassed : Bool)
    (verdicts : List FaultCaseVerdict) (v : FaultCaseVerdict) (hMem : v ∈ verdicts)
    (hSurvived : v.oracleRejectedFault = false ∨ v.uniqueAnchor = false) :
    faultCampaignPassed baselinePassed verdicts = false := by
  unfold faultCampaignPassed
  have hNotKilled : v.killed = false := by
    unfold FaultCaseVerdict.killed
    rcases hSurvived with h | h <;> simp [h]
  have hAllFalse : verdicts.all FaultCaseVerdict.killed = false := by
    rw [List.all_eq_false]
    exact ⟨v, hMem, by simp [hNotKilled]⟩
  simp [hAllFalse]

/-- Exact source-, transitive-import-, and watched-implementation-bound cache
identity for a differential conformance campaign. -/
structure ConformanceCacheIdentity where
  specHash : String
  importsHash : String
  watchHash : String
  mainModule? : Option String
  invariant? : Option String
  maxSteps : Nat
  traces : Nat
  seedStart : Nat
  implCmd : String
  implArgs : List String
  deriving DecidableEq, Repr

/-- Serialize a `ConformanceCacheIdentity` into a canonical receipt key string. -/
def ConformanceCacheIdentity.canonicalString (id : ConformanceCacheIdentity) : String :=
  String.intercalate "|"
    [ "conformance-v1",
      id.specHash,
      id.importsHash,
      id.watchHash,
      id.mainModule?.getD "<default>",
      id.invariant?.getD "<none>",
      toString id.maxSteps,
      toString id.traces,
      toString id.seedStart,
      id.implCmd,
      String.intercalate "," id.implArgs ]

/-- Soundness of conformance caching: changing the spec invalidates the
cached conformance identity. -/
theorem conformance_cache_invalidated_by_spec_change (id1 id2 : ConformanceCacheIdentity)
    (hNe : id1.specHash ≠ id2.specHash) : id1 ≠ id2 := by
  intro hEq
  exact hNe (congrArg ConformanceCacheIdentity.specHash hEq)

/-- Soundness of conformance caching: changing any watched production module or
oracle implementation invalidates the cached conformance identity. -/
theorem conformance_cache_invalidated_by_watch_change (id1 id2 : ConformanceCacheIdentity)
    (hNe : id1.watchHash ≠ id2.watchHash) : id1 ≠ id2 := by
  intro hEq
  exact hNe (congrArg ConformanceCacheIdentity.watchHash hEq)

end LeanPoo.Verification
