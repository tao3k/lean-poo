import LeanPoo.Business.Modular

/-!
  Core Library Regression & Axiom Audit Suite for `LeanPoo.Business.Modular`.

  Verifies all five domain-neutral modular abstractions strictly inside the
  Lean 4 kernel (`0 sorryAx`, `0 native_decide`, zero SMT):
  1. `LineageOf`, `AncestorRevocationLaw`, `ancestorRevocationGuard`,
     `revocation_cascade_trace`, refinement & monitor preservation.
  2. `HierarchicalBudgetLaw`, `hierarchicalBudgetGuard`,
     `descendant_le_initial_ancestor_cap`, refinement & monitor preservation.
  3. `QuarantineLaw`, `quarantineGuard`, `entry_blocks_later_restricted`,
     refinement & monitor preservation.
  4. `CompensablePairLaw`, `pair_restores_obs_preserves_history`,
     `embedded_compensation_preserves_obs`, refinement & monitor preservation.
  5. `RelyGuaranteeContract`, `RelyGuaranteeDischarge`,
     `BusinessSpec.composeRelyGuarantee`, shared-preorder preservation,
     functorial `BusinessRefines.composeRelyGuarantee`, and executable
     `RuntimeMonitor.composeRelyGuarantee`.
-/

namespace Tests.BusinessModular

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Business
open LeanPoo.Business.Metatheory

/-! ## 1. Domain-Neutral Shared-State Fixture -/

inductive NodeId where
  | root
  | mid
  | leaf
  deriving DecidableEq, Repr

def directParent : NodeId → NodeId → Prop
  | .root, .mid => True
  | .mid, .leaf => True
  | _, _ => False

theorem root_in_leaf_lineage : LineageOf directParent .root .leaf :=
  LineageOf.step (mid := NodeId.mid) trivial
    (LineageOf.step (mid := NodeId.leaf) trivial (LineageOf.self NodeId.leaf))

theorem mid_in_leaf_lineage : LineageOf directParent .mid .leaf :=
  LineageOf.step (mid := NodeId.leaf) trivial (LineageOf.self NodeId.leaf)

structure ModState where
  rootSpent : Int
  midSpent : Int
  leafSpent : Int
  rootCap : Int
  midCap : Int
  leafCap : Int
  rootRevoked : Bool
  midRevoked : Bool
  leafRevoked : Bool
  quarantined : Bool
  reserved : Int
  auditSeq : Nat
  deriving DecidableEq, Repr

def spentOf (s : ModState) : NodeId → Int
  | .root => s.rootSpent
  | .mid => s.midSpent
  | .leaf => s.leafSpent

def capOf (s : ModState) : NodeId → Int
  | .root => s.rootCap
  | .mid => s.midCap
  | .leaf => s.leafCap

def revokedOf (s : ModState) : NodeId → Prop
  | .root => s.rootRevoked = true
  | .mid => s.midRevoked = true
  | .leaf => s.leafRevoked = true

def lineagePred (_ : ModState) (anc target : NodeId) : Prop :=
  LineageOf directParent anc target

def lineageCheck : NodeId → NodeId → Bool
  | .root, _ => true
  | .mid, .mid => true
  | .mid, .leaf => true
  | .leaf, .leaf => true
  | _, _ => false

theorem lineage_iff_check (anc target : NodeId) :
    LineageOf directParent anc target ↔ lineageCheck anc target = true := by
  constructor
  · intro h
    induction h with
    | self a => cases a <;> rfl
    | @step a b c hEdge _ ih =>
        cases a <;> cases b <;> cases c <;> simp_all [directParent, lineageCheck]
  · intro h
    cases anc <;> cases target <;> simp [lineageCheck] at h
    · exact LineageOf.self NodeId.root
    · exact LineageOf.step (mid := NodeId.mid) trivial (LineageOf.self NodeId.mid)
    · exact root_in_leaf_lineage
    · exact LineageOf.self NodeId.mid
    · exact mid_in_leaf_lineage
    · exact LineageOf.self NodeId.leaf

/-! ## 2. Worker Component & Control-Plane Component Sharing `ModState` -/

inductive WorkerEff where
  | chargeLeaf (amt : Int)
  | reserve (amt : Int)
  | release (amt : Int)
  | observe
  deriving DecidableEq, Repr

inductive ControlEff where
  | revokeRoot
  | tightenRootCap (newCap : Int)
  | enterQuarantine
  | reconcile
  deriving DecidableEq, Repr

def workerInv (s : ModState) : Prop :=
  0 ≤ s.leafSpent ∧
  s.leafSpent ≤ s.midSpent ∧
  s.midSpent ≤ s.rootSpent ∧
  s.leafSpent ≤ s.leafCap ∧
  s.midSpent ≤ s.midCap ∧
  s.rootSpent ≤ s.rootCap ∧
  0 ≤ s.reserved

def controlInv (s : ModState) : Prop :=
  s.rootSpent ≤ s.rootCap ∧
  s.midSpent ≤ s.midCap ∧
  s.leafSpent ≤ s.leafCap

def workerInvoked : WorkerEff → Option NodeId
  | .chargeLeaf _ => some .leaf
  | _ => none

def workerCharge : WorkerEff → Int
  | .chargeLeaf amt => amt
  | _ => 0

def workerRestricted : WorkerEff → Prop
  | .chargeLeaf _ => True
  | .reserve _ => True
  | .release _ => False
  | .observe => False

def workerAuth (s : ModState) (e : WorkerEff) : Prop :=
  match e with
  | .chargeLeaf amt =>
      0 < amt ∧
      s.quarantined = false ∧
      s.rootRevoked = false ∧
      s.midRevoked = false ∧
      s.leafRevoked = false ∧
      s.leafSpent + amt ≤ s.leafCap ∧
      s.midSpent + amt ≤ s.midCap ∧
      s.rootSpent + amt ≤ s.rootCap
  | .reserve amt =>
      0 < amt ∧ s.quarantined = false
  | .release amt =>
      0 < amt ∧ amt ≤ s.reserved
  | .observe => True

def workerStep (s : ModState) (e : WorkerEff) : ModState :=
  match e with
  | .chargeLeaf amt =>
      { s with
        rootSpent := s.rootSpent + amt
        midSpent := s.midSpent + amt
        leafSpent := s.leafSpent + amt
        auditSeq := s.auditSeq + 1 }
  | .reserve amt =>
      { s with
        reserved := s.reserved + amt
        auditSeq := s.auditSeq + 1 }
  | .release amt =>
      { s with
        reserved := s.reserved - amt
        auditSeq := s.auditSeq + 1 }
  | .observe =>
      { s with auditSeq := s.auditSeq + 1 }

def workerSpec : BusinessSpec ModState WorkerEff where
  name := "mod-worker"
  protocol :=
    { inv := workerInv
      authorized := workerAuth
      transition := fun s e s' => s' = workerStep s e
      step_sound := fun s e s' hInv hAuth hTrans => by
        subst hTrans
        rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        cases e with
        | chargeLeaf amt =>
            rcases hAuth with ⟨hPos, _, _, _, _, hCL, hCM, hCR⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h7⟩ <;> dsimp [workerStep] <;> omega
        | reserve amt =>
            rcases hAuth with ⟨hPos, _⟩
            refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
            dsimp [workerStep]; omega
        | release amt =>
            rcases hAuth with ⟨hPos, hLe⟩
            refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
            dsimp [workerStep]; omega
        | observe =>
            exact ⟨h1, h2, h3, h4, h5, h6, h7⟩ }

def controlAuth (s : ModState) (e : ControlEff) : Prop :=
  match e with
  | .revokeRoot => True
  | .tightenRootCap newCap => s.rootSpent ≤ newCap ∧ newCap ≤ s.rootCap
  | .enterQuarantine => True
  | .reconcile => True

def controlStep (s : ModState) (e : ControlEff) : ModState :=
  match e with
  | .revokeRoot => { s with rootRevoked := true, auditSeq := s.auditSeq + 1 }
  | .tightenRootCap newCap => { s with rootCap := newCap, auditSeq := s.auditSeq + 1 }
  | .enterQuarantine => { s with quarantined := true, auditSeq := s.auditSeq + 1 }
  | .reconcile => { s with auditSeq := s.auditSeq + 1 }

def controlSpec : BusinessSpec ModState ControlEff where
  name := "mod-control"
  protocol :=
    { inv := controlInv
      authorized := controlAuth
      transition := fun s e s' => s' = controlStep s e
      step_sound := fun s e s' hInv hAuth hTrans => by
        subst hTrans
        rcases hInv with ⟨hR, hM, hL⟩
        cases e with
        | revokeRoot => exact ⟨hR, hM, hL⟩
        | tightenRootCap newCap =>
            rcases hAuth with ⟨hGe, _⟩
            exact ⟨hGe, hM, hL⟩
        | enterQuarantine => exact ⟨hR, hM, hL⟩
        | reconcile => exact ⟨hR, hM, hL⟩ }

/-! ## 3. Core Modular Laws on `workerSpec` -/

theorem worker_ancestorRevocationLaw :
    AncestorRevocationLaw workerSpec workerInvoked lineagePred revokedOf where
  revoked_monotone s e s' a _ _ hTrans hRev := by
    subst hTrans
    cases e <;> cases a <;> exact hRev
  lineage_monotone _ _ _ _ _ _ _ _ hLin := hLin
  blocks_descendant s e anc target _ hAuth hInv hLin hRev := by
    cases e with
    | chargeLeaf amt =>
        have hTarget : target = .leaf := (Option.some.inj hInv).symm
        subst hTarget
        rcases hAuth with ⟨_, _, hRR, hMR, hLR, _, _, _⟩
        cases anc with
        | root => exact Bool.false_ne_true (hRR.symm.trans hRev)
        | mid => exact Bool.false_ne_true (hMR.symm.trans hRev)
        | leaf => exact Bool.false_ne_true (hLR.symm.trans hRev)
    | reserve _ => cases hInv
    | release _ => cases hInv
    | observe => cases hInv

theorem worker_hierarchicalBudgetLaw :
    HierarchicalBudgetLaw workerSpec lineagePred spentOf capOf where
  spent_nonneg s a hInv := by
    rcases hInv with ⟨h1, h2, h3, _, _, _, _⟩
    cases a <;> dsimp [spentOf] <;> omega
  cap_nonincreasing s e s' a _ _ hTrans := by
    subst hTrans
    cases e <;> cases a <;> dsimp [capOf, workerStep] <;> omega
  spent_within_cap s a hInv := by
    rcases hInv with ⟨_, _, _, h4, h5, h6, _⟩
    cases a <;> dsimp [spentOf, capOf] <;> omega
  ancestor_dominates_descendant s anc target hInv hLin := by
    rcases hInv with ⟨h1, h2, h3, _, _, _, _⟩
    have hChk := (lineage_iff_check anc target).mp hLin
    cases anc <;> cases target <;> simp [lineageCheck] at hChk <;> dsimp [spentOf] <;> omega
  lineage_monotone _ _ _ _ _ _ _ _ hLin := hLin

theorem worker_quarantineLaw :
    QuarantineLaw workerSpec (fun s => s.quarantined = true) workerRestricted where
  quarantine_irreversible s e s' _ _ hTrans hQ := by
    subst hTrans
    cases e <;> exact hQ
  blocks_restricted s e _ hAuth hQ hRes := by
    cases e with
    | chargeLeaf _ =>
        rcases hAuth with ⟨_, hQFalse, _⟩
        exact Bool.false_ne_true (hQFalse.symm.trans hQ)
    | reserve _ =>
        rcases hAuth with ⟨_, hQFalse⟩
        exact Bool.false_ne_true (hQFalse.symm.trans hQ)
    | release _ => exact hRes
    | observe => exact hRes

theorem worker_compensablePairLaw (amt : Int) :
    CompensablePairLaw workerSpec
      (fun s => s.reserved)
      (fun s0 s1 => s0.auditSeq ≤ s1.auditSeq)
      (.reserve amt) (.release amt) where
  history_refl _ := Nat.le_refl _
  history_trans _ _ _ h1 h2 := Nat.le_trans h1 h2
  step_history_monotone s e s' _ _ hTrans := by
    subst hTrans
    cases e <;> dsimp [workerStep] <;> omega
  compensates_obs s0 s1 s2 _ _ hT1 _ hT2 := by
    subst hT1
    subst hT2
    dsimp [workerStep]
    omega

/-! ## 4. Guard-Stack Refinement & O(1) Law Transfer -/

def hardenedWorkerSpec : BusinessSpec ModState WorkerEff :=
  applyBusinessMixin
    (withSealedGuards
      [ ancestorRevocationGuard "no-revoked-ancestor" workerInvoked lineagePred revokedOf
      , hierarchicalBudgetGuard "lineage-cap" workerInvoked workerCharge lineagePred spentOf capOf
      , quarantineGuard "quarantine-latch" (fun s => s.quarantined = true) workerRestricted ])
    workerSpec

theorem hardened_refines_worker : BusinessRefines hardenedWorkerSpec workerSpec :=
  withSealedGuards_refines_of_implies workerSpec _ [] (fun _ _ _ _ hMem => nomatch hMem)

theorem hardened_ancestorRevocationLaw :
    AncestorRevocationLaw hardenedWorkerSpec workerInvoked lineagePred revokedOf :=
  hardened_refines_worker.preserves_ancestorRevocation worker_ancestorRevocationLaw

theorem hardened_hierarchicalBudgetLaw :
    HierarchicalBudgetLaw hardenedWorkerSpec lineagePred spentOf capOf :=
  hardened_refines_worker.preserves_hierarchicalBudget worker_hierarchicalBudgetLaw

theorem hardened_quarantineLaw :
    QuarantineLaw hardenedWorkerSpec (fun s => s.quarantined = true) workerRestricted :=
  hardened_refines_worker.preserves_quarantine worker_quarantineLaw

theorem hardened_compensablePairLaw (amt : Int) :
    CompensablePairLaw hardenedWorkerSpec
      (fun s => s.reserved)
      (fun s0 s1 => s0.auditSeq ≤ s1.auditSeq)
      (.reserve amt) (.release amt) :=
  hardened_refines_worker.preserves_compensablePair (worker_compensablePairLaw amt)

/-! ## 5. Semantic Rely-Guarantee Shared-State Composition -/

/-- Interference tolerated by `workerSpec` (caps stay above spent, spent &
reserved untouched, revocations/quarantine/auditSeq monotone). -/
def workerRely (s s' : ModState) : Prop :=
  s'.rootSpent = s.rootSpent ∧
  s'.midSpent = s.midSpent ∧
  s'.leafSpent = s.leafSpent ∧
  s'.reserved = s.reserved ∧
  s'.rootSpent ≤ s'.rootCap ∧
  s'.midCap = s.midCap ∧
  s'.leafCap = s.leafCap ∧
  s'.rootCap ≤ s.rootCap ∧
  (s.rootRevoked = true → s'.rootRevoked = true) ∧
  (s.midRevoked = true → s'.midRevoked = true) ∧
  (s.leafRevoked = true → s'.leafRevoked = true) ∧
  (s.quarantined = true → s'.quarantined = true) ∧
  s.auditSeq ≤ s'.auditSeq

/-- Guarantee offered by `workerSpec` (caps/revocations/quarantine unchanged,
caps still dominate spent, `auditSeq` monotone). -/
def workerGuar (s s' : ModState) : Prop :=
  s'.rootSpent ≤ s'.rootCap ∧
  s'.midSpent ≤ s'.midCap ∧
  s'.leafSpent ≤ s'.leafCap ∧
  s'.rootCap = s.rootCap ∧
  s'.midCap = s.midCap ∧
  s'.leafCap = s.leafCap ∧
  s'.rootRevoked = s.rootRevoked ∧
  s'.midRevoked = s.midRevoked ∧
  s'.leafRevoked = s.leafRevoked ∧
  s'.quarantined = s.quarantined ∧
  s.auditSeq ≤ s'.auditSeq

def controlRely : ModState → ModState → Prop := workerGuar
def controlGuar : ModState → ModState → Prop := workerRely

theorem workerRG : RelyGuaranteeContract workerSpec workerRely workerGuar where
  inv_stable_under_rely s s' hInv hRely := by
    rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases hRely with ⟨hRS, hMS, hLS, hRes, hRC, hMC, hLC, _, _, _, _, _, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  step_satisfies_guar s e s' hInv hAuth hTrans := by
    have hNext := workerSpec.protocol.step_sound s e s' hInv hAuth hTrans
    rcases hNext with ⟨_, _, _, hL, hM, hR, _⟩
    subst hTrans
    cases e <;> refine ⟨hR, hM, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;>
      dsimp [workerStep] <;> omega

theorem controlRG : RelyGuaranteeContract controlSpec controlRely controlGuar where
  inv_stable_under_rely _ _ _ hRely := by
    rcases hRely with ⟨hR, hM, hL, _⟩
    exact ⟨hR, hM, hL⟩
  step_satisfies_guar s e s' hInv hAuth hTrans := by
    rcases hInv with ⟨hR, _, _⟩
    subst hTrans
    cases e with
    | revokeRoot =>
        refine ⟨rfl, rfl, rfl, rfl, hR, rfl, rfl, Int.le_refl _, ?_, id, id, id, ?_⟩
        · intro _; rfl
        · dsimp [controlStep]; omega
    | tightenRootCap newCap =>
        rcases hAuth with ⟨hGe, hLe⟩
        refine ⟨rfl, rfl, rfl, rfl, hGe, rfl, rfl, hLe, id, id, id, id, ?_⟩
        dsimp [controlStep]; omega
    | enterQuarantine =>
        refine ⟨rfl, rfl, rfl, rfl, hR, rfl, rfl, Int.le_refl _, id, id, id, ?_, ?_⟩
        · intro _; rfl
        · dsimp [controlStep]; omega
    | reconcile =>
        refine ⟨rfl, rfl, rfl, rfl, hR, rfl, rfl, Int.le_refl _, id, id, id, id, ?_⟩
        dsimp [controlStep]; omega

theorem rgDischarge : RelyGuaranteeDischarge workerRely workerGuar controlRely controlGuar where
  guar1_implies_rely2 _ _ h := h
  guar2_implies_rely1 _ _ h := h

def composedSpec : BusinessSpec ModState (WorkerEff ⊕ ControlEff) :=
  workerSpec.composeRelyGuarantee controlSpec workerRG controlRG rgDischarge

theorem hardenedWorkerRG : RelyGuaranteeContract hardenedWorkerSpec workerRely workerGuar :=
  workerRG.ofRefines hardened_refines_worker (fun s s' hInv hRely =>
    workerRG.inv_stable_under_rely s s' hInv hRely)

def composedHardenedSpec : BusinessSpec ModState (WorkerEff ⊕ ControlEff) :=
  hardenedWorkerSpec.composeRelyGuarantee controlSpec hardenedWorkerRG controlRG rgDischarge

theorem composed_hardened_refines :
    BusinessRefines composedHardenedSpec composedSpec :=
  BusinessRefines.composeRelyGuarantee
    hardened_refines_worker (BusinessRefines.refl controlSpec)
    hardenedWorkerRG controlRG rgDischarge
    workerRG controlRG rgDischarge

theorem composed_audit_monotone
    {s0 s1 : ModState} {tr : List (WorkerEff ⊕ ControlEff)}
    (hInit : workerInv s0 ∧ controlInv s0)
    (hTr : AuthorizedTrace composedSpec.protocol.toEffectSystem s0 tr s1) :
    s0.auditSeq ≤ s1.auditSeq :=
  workerSpec.composeRelyGuarantee_preserves_shared_preorder controlSpec
    workerRG controlRG rgDischarge
    (fun a b => a.auditSeq ≤ b.auditSeq)
    (fun _ => Nat.le_refl _)
    (fun _ _ _ h1 h2 => Nat.le_trans h1 h2)
    (fun _ _ hG => hG.2.2.2.2.2.2.2.2.2.2)
    (fun _ _ hG => hG.2.2.2.2.2.2.2.2.2.2.2.2)
    hInit hTr

theorem composed_quarantineLaw :
    QuarantineLaw composedSpec
      (fun s => s.quarantined = true)
      (fun e => match e with | .inl w => workerRestricted w | .inr _ => False) where
  quarantine_irreversible s e s' hInv hAuth hTrans hQ := by
    cases e with
    | inl w =>
        exact worker_quarantineLaw.quarantine_irreversible s w s' hInv.1 hAuth hTrans hQ
    | inr c =>
        have hG := controlRG.step_satisfies_guar s c s' hInv.2 hAuth hTrans
        exact hG.2.2.2.2.2.2.2.2.2.2.2.1 hQ
  blocks_restricted s e hInv hAuth hQ hRes := by
    cases e with
    | inl w =>
        exact worker_quarantineLaw.blocks_restricted s w hInv.1 hAuth hQ hRes
    | inr _ => exact hRes

theorem composed_hierarchicalBudgetLaw :
    HierarchicalBudgetLaw composedSpec lineagePred spentOf capOf where
  spent_nonneg s a hInv := worker_hierarchicalBudgetLaw.spent_nonneg s a hInv.1
  cap_nonincreasing s e s' a hInv hAuth hTrans := by
    cases e with
    | inl w =>
        exact worker_hierarchicalBudgetLaw.cap_nonincreasing s w s' a hInv.1 hAuth hTrans
    | inr c =>
        have hG := controlRG.step_satisfies_guar s c s' hInv.2 hAuth hTrans
        rcases hG with ⟨_, _, _, _, _, hMC, hLC, hRC, _⟩
        cases a <;> dsimp [capOf] <;> omega
  spent_within_cap s a hInv := worker_hierarchicalBudgetLaw.spent_within_cap s a hInv.1
  ancestor_dominates_descendant s anc target hInv hLin :=
    worker_hierarchicalBudgetLaw.ancestor_dominates_descendant s anc target hInv.1 hLin
  lineage_monotone _ _ _ _ _ _ _ _ hLin := hLin

theorem composed_ancestorRevocationLaw :
    AncestorRevocationLaw composedSpec
      (fun e => match e with | .inl w => workerInvoked w | .inr _ => none)
      lineagePred revokedOf where
  revoked_monotone s e s' a hInv hAuth hTrans hRev := by
    cases e with
    | inl w =>
        exact worker_ancestorRevocationLaw.revoked_monotone s w s' a hInv.1 hAuth hTrans hRev
    | inr c =>
        have hG := controlRG.step_satisfies_guar s c s' hInv.2 hAuth hTrans
        rcases hG with ⟨_, _, _, _, _, _, _, _, hRR, hMR, hLR, _⟩
        cases a with
        | root => exact hRR hRev
        | mid => exact hMR hRev
        | leaf => exact hLR hRev
  lineage_monotone _ _ _ _ _ _ _ _ hLin := hLin
  blocks_descendant s e anc target hInv hAuth hLeaf hLin hRev := by
    cases e with
    | inl w =>
        exact worker_ancestorRevocationLaw.blocks_descendant s w anc target hInv.1 hAuth hLeaf hLin hRev
    | inr _ => cases hLeaf

/-! ## 6. Certified Executable Shared-State Monitor & Adversarial Replay -/

def workerDecide (s : ModState) (e : WorkerEff) : Bool :=
  match e with
  | .chargeLeaf amt =>
      decide (0 < amt) &&
      !s.quarantined &&
      !s.rootRevoked &&
      !s.midRevoked &&
      !s.leafRevoked &&
      decide (s.leafSpent + amt ≤ s.leafCap) &&
      decide (s.midSpent + amt ≤ s.midCap) &&
      decide (s.rootSpent + amt ≤ s.rootCap)
  | .reserve amt => decide (0 < amt) && !s.quarantined
  | .release amt => decide (0 < amt) && decide (amt ≤ s.reserved)
  | .observe => true

def workerMonitor : RuntimeMonitor workerSpec where
  decideAuth := workerDecide
  applyStep := fun s e => some (workerStep s e)
  sound_auth := fun s e h => by
    cases e with
    | chargeLeaf amt =>
        dsimp [workerDecide] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    | reserve amt =>
        dsimp [workerDecide] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        exact h
    | release amt =>
        dsimp [workerDecide] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h
    | observe => trivial
  sound_step := fun _ _ _ _ h => (Option.some.inj h).symm

def controlDecide (s : ModState) (e : ControlEff) : Bool :=
  match e with
  | .revokeRoot => true
  | .tightenRootCap newCap =>
      decide (s.rootSpent ≤ newCap) && decide (newCap ≤ s.rootCap)
  | .enterQuarantine => true
  | .reconcile => true

def controlMonitor : RuntimeMonitor controlSpec where
  decideAuth := controlDecide
  applyStep := fun s e => some (controlStep s e)
  sound_auth := fun s e h => by
    cases e with
    | revokeRoot => trivial
    | tightenRootCap newCap =>
        dsimp [controlDecide] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h
    | enterQuarantine => trivial
    | reconcile => trivial
  sound_step := fun _ _ _ _ h => (Option.some.inj h).symm

def composedMonitor : RuntimeMonitor composedSpec :=
  RuntimeMonitor.composeRelyGuarantee workerRG controlRG rgDischarge
    workerMonitor controlMonitor

def initModState : ModState :=
  { rootSpent := 0
    midSpent := 0
    leafSpent := 0
    rootCap := 100
    midCap := 80
    leafCap := 60
    rootRevoked := false
    midRevoked := false
    leafRevoked := false
    quarantined := false
    reserved := 0
    auditSeq := 0 }

theorem initModState_valid : workerInv initModState ∧ controlInv initModState := by
  constructor
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩

def adversarialStream : List (WorkerEff ⊕ ControlEff) :=
  [ .inl (.reserve 25)
  , .inl (.release 25)
  , .inl (.chargeLeaf 40)
  , .inr (.tightenRootCap 50)
  , .inl (.chargeLeaf 20)        -- rejected: exceeds tightened rootCap (40 + 20 > 50)
  , .inr .enterQuarantine
  , .inr .reconcile              -- recovery step must NOT clear quarantine
  , .inl (.chargeLeaf 5)         -- rejected: quarantined
  , .inl (.reserve 10)           -- rejected: quarantined
  , .inr .revokeRoot
  , .inl (.chargeLeaf 1)         -- rejected: quarantined + revoked ancestor
  , .inl .observe                -- accepted: observational step allowed
  ]

def replayRes : MonitorTraceResult ModState (WorkerEff ⊕ ControlEff) :=
  composedMonitor.enforceTrace initModState adversarialStream

#guard replayRes.accepted.length == 8
#guard replayRes.rejected.length == 4
#guard replayRes.finalState.rootSpent == 40
#guard replayRes.finalState.leafSpent == 40
#guard replayRes.finalState.rootCap == 50
#guard replayRes.finalState.reserved == 0
#guard replayRes.finalState.quarantined == true
#guard replayRes.finalState.rootRevoked == true
#guard replayRes.finalState.auditSeq == 8

theorem replay_root_cap_bound :
    spentOf replayRes.finalState .leaf ≤ capOf initModState .root :=
  composedMonitor.enforceTrace_preserves_hierarchicalBudget
    composed_hierarchicalBudgetLaw initModState adversarialStream
    .root .leaf initModState_valid root_in_leaf_lineage

theorem replay_quarantine_and_revocation_audit :
    composedSpec.protocol.inv replayRes.finalState ∧
      initModState.auditSeq ≤ replayRes.finalState.auditSeq :=
  ⟨composedMonitor.enforceTrace_preserves_inv initModState adversarialStream initModState_valid,
   composed_audit_monotone initModState_valid
     (composedMonitor.enforceTrace_sound_trace initModState adversarialStream)⟩

/-! ## 7. Kernel Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Business.LineageOf.trans
#print axioms LeanPoo.Business.AncestorRevocationLaw.blocks_descendant_trace
#print axioms LeanPoo.Business.AncestorRevocationLaw.revocation_cascade_trace
#print axioms LeanPoo.Business.Metatheory.BusinessRefines.preserves_ancestorRevocation
#print axioms LeanPoo.Business.RuntimeMonitor.enforceTrace_preserves_ancestorRevocation
#print axioms LeanPoo.Business.HierarchicalBudgetLaw.cap_nonIncreasingPotential
#print axioms LeanPoo.Business.HierarchicalBudgetLaw.descendant_bounded_by_initial_ancestor_cap
#print axioms LeanPoo.Business.HierarchicalBudgetLaw.descendant_le_initial_ancestor_cap
#print axioms LeanPoo.Business.Metatheory.BusinessRefines.preserves_hierarchicalBudget
#print axioms LeanPoo.Business.RuntimeMonitor.enforceTrace_preserves_hierarchicalBudget
#print axioms LeanPoo.Business.QuarantineLaw.persists_trace
#print axioms LeanPoo.Business.QuarantineLaw.blocks_restricted_trace
#print axioms LeanPoo.Business.QuarantineLaw.entry_blocks_later_restricted
#print axioms LeanPoo.Business.Metatheory.BusinessRefines.preserves_quarantine
#print axioms LeanPoo.Business.RuntimeMonitor.enforceTrace_preserves_quarantine
#print axioms LeanPoo.Business.CompensablePairLaw.pair_restores_obs_preserves_history
#print axioms LeanPoo.Business.CompensablePairLaw.embedded_compensation_preserves_obs
#print axioms LeanPoo.Business.Metatheory.BusinessRefines.preserves_compensablePair
#print axioms LeanPoo.Business.RuntimeMonitor.enforceTrace_preserves_history
#print axioms LeanPoo.Business.BusinessSpec.composeRelyGuarantee_trace_sound
#print axioms LeanPoo.Business.BusinessSpec.composeRelyGuarantee_preserves_shared_preorder
#print axioms LeanPoo.Business.Metatheory.BusinessRefines.composeRelyGuarantee
#print axioms replay_root_cap_bound
#print axioms replay_quarantine_and_revocation_audit

end Tests.BusinessModular
