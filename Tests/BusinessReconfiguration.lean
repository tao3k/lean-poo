import LeanPoo.Business.Reconfiguration

/-!
Domain-neutral unit tests and constructive axiom audits for
`LeanPoo.Business.Reconfiguration`:
1. Joint-consensus dual-quorum handover and cross-epoch intersection.
2. Multi-asset vector conservation and directional rounding monotonicity.
3. Four-valued policy composition lattice (`denyOverrides`, `infoJoin`,
   `failClosedAdmits`) with `RuntimeMonitor` enforcement.
-/

namespace Tests.BusinessReconfiguration

open LeanPoo.Proof
open LeanPoo.Business
open LeanPoo.Business.Metatheory

private inductive NodeId where
  | n1 | n2 | n3 | n4
  deriving DecidableEq, Repr

private inductive AssetId where
  | unitA | unitB
  deriving DecidableEq, Repr

private structure ReconfigState where
  handoverActive : Bool
  revoked : List NodeId
  poolA : Int
  poolB : Int
  userA : Int
  userB : Int
  surplus : Int
  policyLocked : Bool
  deriving DecidableEq, Repr

private inductive ReconfigEffect where
  | rotateConfig (approvers : List NodeId)
  | exchange (deltaA deltaB roundingFee : Int)
  | adminOp (localPermit : Bool)
  deriving DecidableEq, Repr

private def oldWeight : NodeId → Nat
  | .n1 => 2
  | .n2 => 2
  | .n3 => 1
  | .n4 => 0

private def newWeight : NodeId → Nat
  | .n1 => 0
  | .n2 => 2
  | .n3 => 2
  | .n4 => 1

private def oldPool : List NodeId := [.n1, .n2, .n3]
private def newPool : List NodeId := [.n2, .n3, .n4]

private def totalByAsset (s : ReconfigState) : AssetId → Int
  | .unitA => s.poolA + s.userA
  | .unitB => s.poolB + s.userB

private def boundByAsset (s : ReconfigState) : AssetId → Prop
  | .unitA => s.poolA ≥ 0 ∧ s.userA ≥ 0
  | .unitB => s.poolB ≥ 0 ∧ s.userB ≥ 0

private def policyEvalList : List (ReconfigState → ReconfigEffect → PolicyDecision) :=
  [ fun s _ => if s.policyLocked then .deny else .abstain
  , fun _ e =>
      match e with
      | .adminOp true => .permit
      | .adminOp false => .abstain
      | _ => .permit ]

private def combinedPolicy (s : ReconfigState) (e : ReconfigEffect) : PolicyDecision :=
  evalPolicies denyOverrides policyEvalList s e

private def baseStep (s : ReconfigState) : ReconfigEffect → Option ReconfigState
  | .rotateConfig _ => some { s with handoverActive := false }
  | .exchange dA dB fee =>
      if fee ≥ 0 && s.poolA + dA ≥ 0 && s.userA - dA ≥ 0 &&
         s.poolB - dB ≥ 0 && s.userB + dB ≥ 0 then
        some { s with
          poolA := s.poolA + dA
          userA := s.userA - dA
          poolB := s.poolB - dB
          userB := s.userB + dB
          surplus := s.surplus + fee }
      else none
  | .adminOp _ => some s

private def baseSpec : BusinessSpec ReconfigState ReconfigEffect where
  name := "reconfig-base"
  protocol :=
    { inv := fun s => s.poolA ≥ 0 ∧ s.userA ≥ 0 ∧ s.poolB ≥ 0 ∧ s.userB ≥ 0
      authorized := fun _ _ => True
      transition := fun s e s' => baseStep s e = some s'
      step_sound := fun s e s' hInv _ hTrans => by
        cases e with
        | rotateConfig _ =>
            simp [baseStep] at hTrans
            subst hTrans
            exact hInv
        | exchange dA dB fee =>
            dsimp only [baseStep] at hTrans
            split at hTrans
            · rename_i hCond
              injection hTrans with hEq
              subst hEq
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
              exact ⟨hCond.1.1.1.2, hCond.1.1.2, hCond.1.2, hCond.2⟩
            · cases hTrans
        | adminOp _ =>
            simp [baseStep] at hTrans
            subst hTrans
            exact hInv }

private def inHandover (s : ReconfigState) : ReconfigEffect → Prop
  | .rotateConfig _ => s.handoverActive = true
  | _ => False

private def effApprovers (_ : ReconfigState) : ReconfigEffect → List NodeId
  | .rotateConfig xs => xs
  | _ => []

private def nodeEligible (s : ReconfigState) (n : NodeId) : Prop :=
  n ∉ s.revoked

private def stage1Spec : BusinessSpec ReconfigState ReconfigEffect :=
  withSealedGuard
    (jointQuorumGuard "joint-quorum" oldWeight newWeight 3 3
      inHandover effApprovers nodeEligible)
    baseSpec baseSpec

private def governedSpec : BusinessSpec ReconfigState ReconfigEffect :=
  withSealedGuard
    (policyLatticeGuard "policy-lattice" combinedPolicy)
    stage1Spec stage1Spec

private theorem governed_refines_stage1 : BusinessRefines governedSpec stage1Spec where
  inv_implies := fun _ h => h
  auth_antitone := fun _ _ h => h.1
  trans_antitone := fun _ _ _ h => h
  threat_monotone := fun _ h => h

private theorem governed_refines_base : BusinessRefines governedSpec baseSpec where
  inv_implies := fun _ h => h
  auth_antitone := fun _ _ h => h.1.1
  trans_antitone := fun _ _ _ h => h
  threat_monotone := fun _ h => h

private theorem governed_jointQuorum :
    JointQuorumLaw governedSpec oldWeight newWeight 3 3
      inHandover effApprovers nodeEligible :=
  (withSealedGuard_jointQuorum baseSpec "joint-quorum" oldWeight newWeight 3 3
    inHandover effApprovers nodeEligible).ofRefines governed_refines_stage1

private theorem governed_policyLattice :
    PolicyLatticeLaw governedSpec combinedPolicy :=
  withSealedGuard_policyLattice stage1Spec "policy-lattice" combinedPolicy

private theorem base_multiAssetConservation :
    MultiAssetConservationLaw baseSpec totalByAsset boundByAsset where
  step_conserved := fun s e s' hInv _ hTrans a => by
    change baseStep s e = some s' at hTrans
    cases e with
    | rotateConfig _ =>
        simp [baseStep] at hTrans
        subst hTrans
        cases a <;> simp [totalByAsset, boundByAsset] <;>
          first | exact ⟨hInv.1, hInv.2.1⟩ | exact ⟨hInv.2.2.1, hInv.2.2.2⟩
    | exchange dA dB fee =>
        dsimp only [baseStep] at hTrans
        split at hTrans
        · rename_i hCond
          injection hTrans with hEq
          subst hEq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
          cases a <;> simp [totalByAsset, boundByAsset] <;> omega
        · cases hTrans
    | adminOp _ =>
        simp [baseStep] at hTrans
        subst hTrans
        cases a <;> simp [totalByAsset, boundByAsset] <;>
          first | exact ⟨hInv.1, hInv.2.1⟩ | exact ⟨hInv.2.2.1, hInv.2.2.2⟩

private theorem governed_multiAssetConservation :
    MultiAssetConservationLaw governedSpec totalByAsset boundByAsset :=
  base_multiAssetConservation.ofRefines governed_refines_base

private theorem base_roundingDirection :
    RoundingDirectionLaw baseSpec ReconfigState.surplus where
  step_monotone := fun s e s' _ _ hTrans => by
    change baseStep s e = some s' at hTrans
    cases e with
    | rotateConfig _ =>
        simp [baseStep] at hTrans
        subst hTrans
        dsimp only
        omega
    | exchange dA dB fee =>
        dsimp only [baseStep] at hTrans
        split at hTrans
        · rename_i hCond
          injection hTrans with hEq
          subst hEq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
          dsimp only
          omega
        · cases hTrans
    | adminOp _ =>
        simp [baseStep] at hTrans
        subst hTrans
        omega

private theorem governed_roundingDirection :
    RoundingDirectionLaw governedSpec ReconfigState.surplus :=
  base_roundingDirection.ofRefines governed_refines_base

/-- Adversarial check 1: old-only quorum `[n1, n2]` (oldWeight 4 ≥ 3, newWeight 2 < 3)
is blocked during joint-consensus handover. -/
private theorem old_only_quorum_blocked :
    let s0 : ReconfigState :=
      { handoverActive := true, revoked := [], poolA := 100, poolB := 100,
        userA := 50, userB := 50, surplus := 0, policyLocked := false }
    ¬ governedSpec.protocol.authorized s0 (.rotateConfig [.n1, .n2]) := by
  intro s0
  apply governed_jointQuorum.blocks_below_new
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · rfl
  · decide

/-- Adversarial check 2: locked policy produces `.deny` which dominates `.permit`. -/
private theorem locked_policy_blocked :
    let s0 : ReconfigState :=
      { handoverActive := false, revoked := [], poolA := 100, poolB := 100,
        userA := 50, userB := 50, surplus := 0, policyLocked := true }
    ¬ governedSpec.protocol.authorized s0 (.adminOp true) := by
  intro s0
  apply governed_policyLattice.deny_blocks
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · decide

/-- Positive constructive cross-epoch intersection witness on `[n2, n3]`. -/
private theorem handover_witness_intersects :
    (∃ pOld, pOld ∈ ([.n2, .n3] : List NodeId) ∧ pOld ∈ ([.n1, .n2] : List NodeId)) ∧
    (∃ pNew, pNew ∈ ([.n2, .n3] : List NodeId) ∧ pNew ∈ ([.n3, .n4] : List NodeId)) := by
  let s0 : ReconfigState :=
    { handoverActive := true, revoked := [], poolA := 100, poolB := 100,
      userA := 50, userB := 50, surplus := 0, policyLocked := false }
  have hAuth : governedSpec.protocol.authorized s0 (.rotateConfig [.n2, .n3]) := by
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · intro _
      refine ⟨by decide, ?_, by decide, by decide⟩
      intro p _
      simp [nodeEligible, s0]
    · simp [policyLatticeGuard, combinedPolicy, evalPolicies, policyEvalList,
        denyOverrides, failClosedAdmits, s0]
  exact governed_jointQuorum.intersects_old_and_new
    (s := s0) (e := .rotateConfig [.n2, .n3])
    ⟨by decide, by decide, by decide, by decide⟩ hAuth rfl
    (oldPool := oldPool) (newPool := newPool)
    (qOld := [.n1, .n2]) (qNew := [.n3, .n4])
    (by intro p hp; simp [effApprovers] at hp; rcases hp with rfl | rfl <;> decide)
    (by intro p hp; simp [effApprovers] at hp; rcases hp with rfl | rfl <;> decide)
    (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
    (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
    (by decide) (by decide)

/-! ### Executable Monitor & Algebraic `#guard` Checks -/

private def decideGovAuth (s : ReconfigState) (e : ReconfigEffect) : Bool :=
  let policyOk := combinedPolicy s e == .permit
  let handoverOk :=
    match e with
    | .rotateConfig xs =>
        if s.handoverActive then
          decide xs.Nodup &&
          xs.all (fun p => decide (p ∉ s.revoked)) &&
          decide (totalWeight oldWeight xs ≥ 3) &&
          decide (totalWeight newWeight xs ≥ 3)
        else true
    | _ => true
  policyOk && handoverOk

private def govMonitor : RuntimeMonitor governedSpec where
  decideAuth := decideGovAuth
  applyStep := baseStep
  sound_auth := fun s e hDec => by
    unfold decideGovAuth at hDec
    simp only [Bool.and_eq_true] at hDec
    have hPol : failClosedAdmits (combinedPolicy s e) := by
      have hEq : combinedPolicy s e = .permit := by
        simpa [beq_iff_eq] using hDec.1
      rw [hEq]
      trivial
    refine ⟨⟨trivial, ?_⟩, hPol⟩
    cases e with
    | rotateConfig xs =>
        intro hHand
        have hAct : s.handoverActive = true := hHand
        have hH := hDec.2
        simp only [hAct, ite_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hH
        exact ⟨hH.1.1.1, fun p hp => hH.1.1.2 p hp, hH.1.2, hH.2⟩
    | exchange _ _ _ =>
        intro hHand
        cases hHand
    | adminOp _ =>
        intro hHand
        cases hHand
  sound_step := fun _ _ _ _ h => h

private def initState : ReconfigState :=
  { handoverActive := true, revoked := [.n4], poolA := 100, poolB := 100,
    userA := 50, userB := 50, surplus := 0, policyLocked := false }

private def replayTrace : List ReconfigEffect :=
  [ .rotateConfig [.n1, .n2]          -- rejected: newWeight 2 < 3
  , .rotateConfig [.n2, .n4]          -- rejected: n4 revoked
  , .rotateConfig [.n2, .n3]          -- accepted: oldWeight 3, newWeight 4
  , .exchange 10 5 (-1)               -- rejected: negative rounding fee
  , .exchange 10 5 2                  -- accepted: vector conserved, surplus +2
  , .adminOp false                    -- rejected: abstain fails closed
  , .adminOp true ]                   -- accepted: explicit permit

#guard (govMonitor.enforceTrace initState replayTrace).accepted.length == 3
#guard (govMonitor.enforceTrace initState replayTrace).rejected.length == 4
#guard totalByAsset (govMonitor.enforceTrace initState replayTrace).finalState .unitA == 150
#guard totalByAsset (govMonitor.enforceTrace initState replayTrace).finalState .unitB == 150
#guard (govMonitor.enforceTrace initState replayTrace).finalState.surplus == 2
#guard denyOverrides .permit .deny == .deny
#guard denyOverrides .conflict .permit == .conflict
#guard infoJoin .permit .deny == .conflict
#guard combinedPolicy { initState with policyLocked := true } (.adminOp true) == .deny

/-! ### Constructive Kernel Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 Classical.choice`) -/

#print axioms withSealedGuard_jointQuorum
#print axioms JointQuorumLaw.blocks_below_new
#print axioms JointQuorumLaw.blocks_below_old
#print axioms JointQuorumLaw.intersects_old_and_new
#print axioms JointQuorumLaw.ofRefines
#print axioms RuntimeMonitor.enforceTrace_preserves_jointQuorum
#print axioms MultiAssetConservationLaw.trace_conserved
#print axioms MultiAssetConservationLaw.trace_bound
#print axioms MultiAssetConservationLaw.ofRefines
#print axioms RuntimeMonitor.enforceTrace_preserves_multiAssetConservation
#print axioms RoundingDirectionLaw.trace_surplus_monotone
#print axioms RoundingDirectionLaw.trace_no_rounding_extraction
#print axioms RoundingDirectionLaw.to_nonIncreasingPotential
#print axioms RoundingDirectionLaw.ofRefines
#print axioms RuntimeMonitor.enforceTrace_preserves_roundingDirection
#print axioms denyOverrides_assoc
#print axioms denyOverrides_comm
#print axioms denyOverrides_idem
#print axioms infoJoin_assoc
#print axioms evalPolicies_denyOverrides_mem_deny
#print axioms evalPolicies_denyOverrides_mem_conflict_ne_permit
#print axioms withSealedGuard_policyLattice
#print axioms PolicyLatticeLaw.deny_blocks
#print axioms PolicyLatticeLaw.conflict_blocks
#print axioms PolicyLatticeLaw.abstain_blocks
#print axioms PolicyLatticeLaw.ofRefines
#print axioms RuntimeMonitor.enforceTrace_preserves_policyLattice
#print axioms old_only_quorum_blocked
#print axioms locked_policy_blocked
#print axioms handover_witness_intersects

end Tests.BusinessReconfiguration
