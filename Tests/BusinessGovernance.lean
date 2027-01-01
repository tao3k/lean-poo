import LeanPoo.Business.Governance

/-!
# Core Library Tests: Governance, Bounded-Skew Leases & Pivot-Split Sagas

Domain-neutral verification and axiom audit for `LeanPoo.Business.Governance`:
1. Weighted threshold quorums (`WeightedQuorumLaw`, duplicate-signer rejection,
   ineligible-principal rejection, constructive majority-quorum intersection).
2. Bounded-skew and strict-uncertainty lease envelopes (`BoundedLeaseLaw`,
   `StrictUncertaintyLeaseLaw`, monotonic trace rejection past expiry window).
3. Three-phase pivot-split sagas (`PivotSagaLaw`: pre-pivot abort restoration
   with monotone history, post-pivot irreversibility, and runtime-monitor
   preservation).

Zero `sorryAx`, zero `native_decide`, zero `Classical.choice`.
-/

namespace Tests.BusinessGovernance

open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Functional.Transformation

/-! ## 1. Domain-Neutral Fixture State & Effects -/

inductive Actor where
  | alpha
  | beta
  | gamma
  | delta
  deriving DecidableEq, Repr

def actorWeight : Actor → Nat
  | .alpha => 2
  | .beta  => 2
  | .gamma => 1
  | .delta => 1

def allActors : List Actor := [.alpha, .beta, .gamma, .delta]

structure GovState where
  localClock : Nat
  authClock : Nat
  revoked : List Actor
  phase : SagaPhase
  heldUnits : Nat
  auditLogLen : Nat
  committedFlag : Bool
  deriving DecidableEq, Repr

inductive GovEffect where
  | tick (dLocal dAuth : Nat)
  | revoke (a : Actor)
  | reserve (units : Nat)
  | pivotCommit (approvers : List Actor) (leaseExp : Nat)
  | finalize
  | abortPrePivot
  deriving DecidableEq, Repr

def skewLimit : Nat := 2
def quorumThreshold : Nat := 4

def govInv (s : GovState) : Prop :=
  s.localClock ≤ s.authClock + skewLimit ∧
  s.authClock ≤ s.localClock + skewLimit ∧
  (s.phase.isPostPivot = true → s.committedFlag = true) ∧
  (s.phase = .aborted → s.heldUnits = 0)

def govAuth (s : GovState) : GovEffect → Prop
  | .tick dLocal dAuth =>
      s.localClock + dLocal ≤ s.authClock + dAuth + skewLimit ∧
      s.authClock + dAuth ≤ s.localClock + dLocal + skewLimit
  | .revoke _ => True
  | .reserve _ => s.phase = .compensable
  | .pivotCommit apps exp =>
      s.phase = .compensable ∧
      apps.Nodup ∧
      (∀ p ∈ apps, p ∉ s.revoked) ∧
      totalWeight actorWeight apps ≥ quorumThreshold ∧
      s.localClock + skewLimit ≤ exp
  | .finalize => s.phase = .pivoted
  | .abortPrePivot => s.phase = .compensable

def govStep (s : GovState) : GovEffect → GovState
  | .tick dLocal dAuth =>
      { s with
        localClock := s.localClock + dLocal
        authClock := s.authClock + dAuth
        auditLogLen := s.auditLogLen + 1 }
  | .revoke a =>
      { s with
        revoked := a :: s.revoked
        auditLogLen := s.auditLogLen + 1 }
  | .reserve units =>
      { s with
        heldUnits := s.heldUnits + units
        auditLogLen := s.auditLogLen + 1 }
  | .pivotCommit _ _ =>
      { s with
        phase := .pivoted
        committedFlag := true
        auditLogLen := s.auditLogLen + 1 }
  | .finalize =>
      { s with
        phase := .completed
        auditLogLen := s.auditLogLen + 1 }
  | .abortPrePivot =>
      { s with
        phase := .aborted
        heldUnits := 0
        auditLogLen := s.auditLogLen + 1 }

def govSpec : BusinessSpec GovState GovEffect where
  name := "gov-core"
  protocol :=
    { inv := govInv
      authorized := govAuth
      transition := fun s e s' => s' = govStep s e
      step_sound := by
        intro s e s' hInv hAuth hTrans
        subst hTrans
        rcases hInv with ⟨hL, hA, hCom, hAb⟩
        cases e with
        | tick dL dA =>
            exact ⟨hAuth.1, hAuth.2, hCom, hAb⟩
        | revoke a =>
            exact ⟨hL, hA, hCom, hAb⟩
        | reserve u =>
            refine ⟨hL, hA, hCom, ?_⟩
            intro hEq
            dsimp only [govStep] at hEq
            rw [hAuth] at hEq
            cases hEq
        | pivotCommit apps exp =>
            refine ⟨hL, hA, fun _ => rfl, ?_⟩
            intro hEq
            cases hEq
        | finalize =>
            refine ⟨hL, hA, fun _ => hCom (by rw [hAuth]; rfl), ?_⟩
            intro hEq
            cases hEq
        | abortPrePivot =>
            refine ⟨hL, hA, ?_, fun _ => rfl⟩
            intro hPost
            cases hPost }

/-! ## 2. Certifying All Three Laws on `govSpec` -/

def needsPivot : GovState → GovEffect → Prop
  | _, .pivotCommit _ _ => True
  | _, _ => False

def effectApprovers : GovState → GovEffect → List Actor
  | _, .pivotCommit apps _ => apps
  | _, _ => []

def effectExpiry : GovState → GovEffect → Nat
  | _, .pivotCommit _ exp => exp
  | _, _ => 0

theorem gov_weightedQuorum :
    WeightedQuorumLaw govSpec actorWeight quorumThreshold needsPivot effectApprovers
      (fun s p => p ∉ s.revoked) where
  distinct_approvers := by
    intro s e _ hAuth hReq
    cases e <;> simp [needsPivot] at hReq
    exact hAuth.2.1
  eligible_approvers := by
    intro s e _ hAuth hReq
    cases e <;> simp [needsPivot] at hReq
    exact hAuth.2.2.1
  meets_threshold := by
    intro s e _ hAuth hReq
    cases e <;> simp [needsPivot] at hReq
    exact hAuth.2.2.2.1

theorem gov_strictLease :
    StrictUncertaintyLeaseLaw govSpec GovState.localClock GovState.authClock skewLimit
      needsPivot effectExpiry where
  clock_skew_bound := fun _ hInv => ⟨hInv.1, hInv.2.1⟩
  local_within_strict_lease := by
    intro s e _ hAuth hReq
    cases e <;> simp [needsPivot] at hReq
    exact hAuth.2.2.2.2

theorem gov_boundedLease :
    BoundedLeaseLaw govSpec GovState.localClock GovState.authClock skewLimit
      needsPivot effectExpiry :=
  gov_strictLease.toBoundedLease

theorem gov_pivotSaga :
    PivotSagaLaw govSpec GovState.phase GovState.heldUnits 0
      (fun s0 s1 => s0.auditLogLen ≤ s1.auditLogLen)
      (fun s => s.committedFlag = true) where
  hist_refl := fun _ => Nat.le_refl _
  hist_trans := Nat.le_trans
  history_monotone := by
    intro s e s' _ _ hTrans
    subst hTrans
    cases e <;> exact Nat.le_succ _
  pivot_irreversible := by
    intro s e s' _ hAuth hTrans hPost
    subst hTrans
    cases e with
    | tick _ _ => exact hPost
    | revoke _ => exact hPost
    | reserve _ => rw [hAuth] at hPost; cases hPost
    | pivotCommit _ _ => rfl
    | finalize => rfl
    | abortPrePivot => rw [hAuth] at hPost; cases hPost
  completed_terminal := by
    intro s e s' _ hAuth hTrans hDone
    subst hTrans
    cases e with
    | tick _ _ => exact hDone
    | revoke _ => exact hDone
    | reserve _ => rw [hAuth] at hDone; cases hDone
    | pivotCommit _ _ => rw [hAuth.1] at hDone; cases hDone
    | finalize => rfl
    | abortPrePivot => rw [hAuth] at hDone; cases hDone
  aborted_terminal := by
    intro s e s' _ hAuth hTrans hAb
    subst hTrans
    cases e with
    | tick _ _ => exact hAb
    | revoke _ => exact hAb
    | reserve _ => rw [hAuth] at hAb; cases hAb
    | pivotCommit _ _ => rw [hAuth.1] at hAb; cases hAb
    | finalize => rw [hAuth] at hAb; cases hAb
    | abortPrePivot => rfl
  postPivot_implies_committed := fun _ hInv hPost => hInv.2.2.1 hPost
  committed_persists := by
    intro s e s' _ _ hTrans hCom
    subst hTrans
    cases e <;> simp [govStep, hCom]
  aborted_restores_baseline := fun _ hInv hAb => hInv.2.2.2 hAb

/-! ## 3. Concrete Attack-Rejection & Quorum-Intersection Theorems -/

/-- Duplicate-signer replay `[.alpha, .alpha]` fails `Nodup` and single-signer
`[.alpha]` (weight 2 < 4) is provably blocked. -/
theorem single_actor_blocked (s : GovState) (exp : Nat) (hInv : govSpec.protocol.inv s) :
    ¬ govSpec.protocol.authorized s (.pivotCommit [.alpha] exp) :=
  gov_weightedQuorum.blocks_single_below_threshold (p := Actor.alpha) hInv trivial
    (fun _ hMem => by
      simp only [effectApprovers, List.mem_cons, List.not_mem_nil, or_false] at hMem
      exact hMem)
    (by decide)

/-- Any quorum including a revoked actor is provably blocked. -/
theorem revoked_actor_blocked (s : GovState) (exp : Nat)
    (hInv : govSpec.protocol.inv s) (hRev : Actor.beta ∈ s.revoked) :
    ¬ govSpec.protocol.authorized s (.pivotCommit [.alpha, .beta] exp) :=
  gov_weightedQuorum.blocks_ineligible hInv trivial
    (List.mem_cons_of_mem Actor.alpha List.mem_cons_self) (fun hNot => hNot hRev)

/-- Under `StrictUncertaintyLeaseLaw`, an expired authoritative clock strictly
rejects `pivotCommit` with zero staleness leakage. -/
theorem expired_auth_clock_blocked (s : GovState) (apps : List Actor) (exp : Nat)
    (hInv : govSpec.protocol.inv s) (hPast : s.authClock > exp) :
    ¬ govSpec.protocol.authorized s (.pivotCommit apps exp) :=
  gov_strictLease.rejects_at_auth_expiry hInv trivial hPast

/-- Constructive quorum intersection on `allActors` (total weight = 6):
any two distinct quorums of weight ≥ 4 must share a common principal. -/
theorem majority_quorums_intersect (q1 q2 : List Actor)
    (hN1 : q1.Nodup) (hN2 : q2.Nodup)
    (hSub1 : ∀ p ∈ q1, p ∈ allActors) (hSub2 : ∀ p ∈ q2, p ∈ allActors)
    (hW1 : totalWeight actorWeight q1 ≥ 4) (hW2 : totalWeight actorWeight q2 ≥ 4) :
    ∃ p, p ∈ q1 ∧ p ∈ q2 :=
  quorum_intersection_of_majority actorWeight q1 q2 allActors hN1 hN2 hSub1 hSub2 (by
    have hTot : totalWeight actorWeight allActors = 6 := rfl
    omega)

/-! ## 4. Executable Runtime Monitor & Adversarial Replay -/

def govAuthCheck (s : GovState) : GovEffect → Bool
  | .tick dLocal dAuth =>
      decide (s.localClock + dLocal ≤ s.authClock + dAuth + skewLimit) &&
      decide (s.authClock + dAuth ≤ s.localClock + dLocal + skewLimit)
  | .revoke _ => true
  | .reserve _ => s.phase == .compensable
  | .pivotCommit apps exp =>
      (s.phase == .compensable) &&
      decide apps.Nodup &&
      apps.all (fun p => !s.revoked.contains p) &&
      decide (totalWeight actorWeight apps ≥ quorumThreshold) &&
      decide (s.localClock + skewLimit ≤ exp)
  | .finalize => s.phase == .pivoted
  | .abortPrePivot => s.phase == .compensable

def govMonitor : RuntimeMonitor govSpec where
  decideAuth := govAuthCheck
  applyStep := fun s e => some (govStep s e)
  sound_auth := by
    intro s e hOk
    cases e with
    | tick dL dA =>
        simp only [govAuthCheck, Bool.and_eq_true, decide_eq_true_eq] at hOk
        exact hOk
    | revoke _ => trivial
    | reserve _ =>
        exact beq_iff_eq.mp hOk
    | pivotCommit apps exp =>
        simp only [govAuthCheck, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hOk
        refine ⟨beq_iff_eq.mp hOk.1.1.1.1, hOk.1.1.1.2, ?_, hOk.1.2, hOk.2⟩
        intro p hMem hInRev
        have hNot := hOk.1.1.2 p hMem
        have hCont : s.revoked.contains p = true := List.contains_iff_mem.mpr hInRev
        rw [hCont] at hNot
        cases hNot
    | finalize =>
        exact beq_iff_eq.mp hOk
    | abortPrePivot =>
        exact beq_iff_eq.mp hOk
  sound_step := fun _ _ _ _ hEq => (Option.some.inj hEq).symm

def initGov : GovState :=
  { localClock := 10
    authClock := 11
    revoked := []
    phase := .compensable
    heldUnits := 0
    auditLogLen := 0
    committedFlag := false }

theorem initGov_inv : govSpec.protocol.inv initGov := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h

/-- Adversarial trace testing:
1. Reserve 50 units (admitted),
2. Duplicate-signer replay `[.alpha, .alpha]` (suppressed!),
3. Expired lease `exp = 11` when `localClock + skewLimit = 12` (suppressed!),
4. Revoke `.beta`, then attempt `[.alpha, .beta]` (suppressed!),
5. Valid distinct eligible quorum `[.alpha, .gamma, .delta]` (weight 2+1+1 = 4)
   with valid lease `exp = 15` (admitted → `.pivoted`),
6. Post-pivot `.abortPrePivot` attack (suppressed!),
7. `.finalize` (admitted → `.completed`). -/
def adversarialTrace : List GovEffect :=
  [ .reserve 50
  , .pivotCommit [.alpha, .alpha] 20
  , .pivotCommit [.alpha, .beta] 11
  , .revoke .beta
  , .pivotCommit [.alpha, .beta] 20
  , .pivotCommit [.alpha, .gamma, .delta] 15
  , .abortPrePivot
  , .finalize
  ]

#guard (govMonitor.enforceTrace initGov adversarialTrace).finalState.phase == .completed
#guard (govMonitor.enforceTrace initGov adversarialTrace).finalState.committedFlag == true
#guard (govMonitor.enforceTrace initGov adversarialTrace).finalState.heldUnits == 50
#guard (govMonitor.enforceTrace initGov adversarialTrace).finalState.auditLogLen == 4
#guard (govMonitor.enforceTrace initGov adversarialTrace).accepted.length == 4
#guard (govMonitor.enforceTrace initGov adversarialTrace).rejected.length == 4

/-- Pre-pivot abort restores `heldUnits = 0` while keeping monotone `auditLogLen = 2`. -/
def prePivotAbortTrace : List GovEffect :=
  [ .reserve 75
  , .abortPrePivot
  , .pivotCommit [.alpha, .beta] 20
  ]

#guard (govMonitor.enforceTrace initGov prePivotAbortTrace).finalState.phase == .aborted
#guard (govMonitor.enforceTrace initGov prePivotAbortTrace).finalState.heldUnits == 0
#guard (govMonitor.enforceTrace initGov prePivotAbortTrace).finalState.auditLogLen == 2
#guard (govMonitor.enforceTrace initGov prePivotAbortTrace).accepted.length == 2
#guard (govMonitor.enforceTrace initGov prePivotAbortTrace).rejected.length == 1

/-! ## 5. Kernel Axiom Audit -/

#print axioms totalWeight_le_of_nodup_subset
#print axioms quorum_intersection_of_majority
#print axioms withSealedGuard_weightedQuorum
#print axioms WeightedQuorumLaw.blocks_single_below_threshold
#print axioms WeightedQuorumLaw.blocks_ineligible
#print axioms BusinessRefines.preserves_weightedQuorum
#print axioms RuntimeMonitor.enforceTrace_preserves_weightedQuorum
#print axioms withSealedGuard_boundedLease
#print axioms BoundedLeaseLaw.auth_within_envelope
#print axioms BoundedLeaseLaw.rejects_past_envelope
#print axioms BoundedLeaseLaw.trace_rejects_after_window
#print axioms BusinessRefines.preserves_boundedLease
#print axioms StrictUncertaintyLeaseLaw.zero_staleness
#print axioms StrictUncertaintyLeaseLaw.rejects_at_auth_expiry
#print axioms StrictUncertaintyLeaseLaw.toBoundedLease
#print axioms BusinessRefines.preserves_strictLease
#print axioms RuntimeMonitor.enforceTrace_preserves_boundedLease
#print axioms PivotSagaLaw.trace_history_monotone
#print axioms PivotSagaLaw.postPivot_persists_trace
#print axioms PivotSagaLaw.pivot_never_aborts_or_reverts
#print axioms PivotSagaLaw.committed_persists_trace
#print axioms PivotSagaLaw.completed_persists_trace
#print axioms PivotSagaLaw.aborted_persists_trace
#print axioms PivotSagaLaw.abort_trace_restores_obs_preserves_history
#print axioms BusinessRefines.preserves_pivotSaga
#print axioms RuntimeMonitor.enforceTrace_preserves_pivotSaga
#print axioms single_actor_blocked
#print axioms revoked_actor_blocked
#print axioms expired_auth_clock_blocked
#print axioms majority_quorums_intersect

end Tests.BusinessGovernance
