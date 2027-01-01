import LeanPoo.Business.Governance

/-!
# Dynamic Reconfiguration, Multi-Asset Rounding & Policy Lattice Algebra

General-purpose, domain-neutral formal verification abstractions for
live configuration handovers, multi-asset accounting with directional
rounding, and four-valued policy conflict resolution:

1. **Joint-Consensus Quorum Handover (`JointQuorumLaw`, `jointQuorumGuard`,
   `joint_quorum_intersects_old_and_new`)**: enforces simultaneous satisfaction
   of both old-epoch and new-epoch weighted quorums during configuration
   transitions, constructively proving cross-epoch intersection with every old
   and new majority quorum (`0 Classical.choice`).
2. **Multi-Asset Conservation & Directional Rounding Safety
   (`MultiAssetConservationLaw`, `RoundingDirectionLaw`,
   `trace_no_rounding_extraction`)**: lifts balance conservation to indexed
   asset vectors (`Asset → Int`) and proves that protocol-favorable per-step
   rounding prevents net adversarial value extraction across arbitrary traces.
3. **Four-Valued Policy Composition Lattice (`PolicyDecision`, `denyOverrides`,
   `infoJoin`, `PolicyLatticeLaw`, `policyLatticeGuard`)**: formalizes
   four-valued authorization outcomes (`abstain | permit | deny | conflict`)
   with algebraic semilattice laws (`assoc`, `comm`, `idem`, `deny`-absorption)
   and fail-closed lifting into `SealedGuard`, `BusinessRefines`, and
   `RuntimeMonitor`.

All theorems are constructive kernel proofs (`0 sorryAx`, `0 native_decide`,
`0 Classical.choice`).
-/

namespace LeanPoo.Business

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Business.Metatheory

private theorem reconfig_trace_inv {State Effect : Type}
    (spec : BusinessSpec State Effect) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      spec.protocol.inv s1
  | _, _, [], hInv, .nil _ => hInv
  | s0, _, _ :: _, hInv0, .step (middle := next) hAuth hTrans hRest =>
      reconfig_trace_inv spec (spec.protocol.step_sound s0 _ next hInv0 hAuth hTrans) hRest

/-! ## 1. Joint-Consensus Quorum Handover -/

/-- Joint-consensus handover law: whenever a transition executes under an active
reconfiguration (`inHandover s e`), its approvers must be duplicate-free,
dynamically eligible, and simultaneously satisfy both the old-epoch and
new-epoch weighted thresholds (`oldThreshold` and `newThreshold`). -/
structure JointQuorumLaw {State Effect Principal : Type}
    (spec : BusinessSpec State Effect)
    (oldWeight newWeight : Principal → Nat)
    (oldThreshold newThreshold : Nat)
    (inHandover : State → Effect → Prop)
    (approvers : State → Effect → List Principal)
    (eligible : State → Principal → Prop) : Prop where
  distinct_approvers : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → inHandover s e →
    (approvers s e).Nodup
  eligible_approvers : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → inHandover s e →
    ∀ p ∈ approvers s e, eligible s p
  meets_old_threshold : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → inHandover s e →
    totalWeight oldWeight (approvers s e) ≥ oldThreshold
  meets_new_threshold : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → inHandover s e →
    totalWeight newWeight (approvers s e) ≥ newThreshold

/-- Canonical `SealedGuard` enforcing joint-consensus dual-quorum approval
during live configuration handover. -/
def jointQuorumGuard {State Effect Principal : Type}
    (name : String)
    (oldWeight newWeight : Principal → Nat)
    (oldThreshold newThreshold : Nat)
    (inHandover : State → Effect → Prop)
    (approvers : State → Effect → List Principal)
    (eligible : State → Principal → Prop)
    (reason : String := "joint-consensus handover requires both old and new quorums") :
    SealedGuard State Effect :=
  { name := name
    admits := fun s e =>
      inHandover s e →
        (approvers s e).Nodup ∧
        (∀ p ∈ approvers s e, eligible s p) ∧
        totalWeight oldWeight (approvers s e) ≥ oldThreshold ∧
        totalWeight newWeight (approvers s e) ≥ newThreshold
    reason := reason }

/-- Installing `jointQuorumGuard` via `withSealedGuard` yields `JointQuorumLaw`
with zero domain-specific proofs. -/
theorem withSealedGuard_jointQuorum {State Effect Principal : Type}
    (spec : BusinessSpec State Effect)
    (name : String)
    (oldWeight newWeight : Principal → Nat)
    (oldThreshold newThreshold : Nat)
    (inHandover : State → Effect → Prop)
    (approvers : State → Effect → List Principal)
    (eligible : State → Principal → Prop) :
    JointQuorumLaw
      (withSealedGuard
        (jointQuorumGuard name oldWeight newWeight oldThreshold newThreshold
          inHandover approvers eligible) spec spec)
      oldWeight newWeight oldThreshold newThreshold inHandover approvers eligible where
  distinct_approvers := fun _ _ _ hAuth hHand => (hAuth.2 hHand).1
  eligible_approvers := fun _ _ _ hAuth hHand => (hAuth.2 hHand).2.1
  meets_old_threshold := fun _ _ _ hAuth hHand => (hAuth.2 hHand).2.2.1
  meets_new_threshold := fun _ _ _ hAuth hHand => (hAuth.2 hHand).2.2.2

/-- A handover transition cannot be authorized using only an old-epoch subset
whose new-epoch weight falls short of `newThreshold`. -/
theorem JointQuorumLaw.blocks_below_new {State Effect Principal : Type}
    {spec : BusinessSpec State Effect}
    {oldWeight newWeight : Principal → Nat}
    {oldThreshold newThreshold : Nat}
    {inHandover : State → Effect → Prop}
    {approvers : State → Effect → List Principal}
    {eligible : State → Principal → Prop}
    (hLaw : JointQuorumLaw spec oldWeight newWeight oldThreshold newThreshold
      inHandover approvers eligible)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s)
    (hHand : inHandover s e)
    (hSmall : totalWeight newWeight (approvers s e) < newThreshold) :
    ¬ spec.protocol.authorized s e := by
  intro hAuth
  have hGe := hLaw.meets_new_threshold s e hInv hAuth hHand
  omega

/-- A handover transition cannot be authorized using only a new-epoch subset
whose old-epoch weight falls short of `oldThreshold`. -/
theorem JointQuorumLaw.blocks_below_old {State Effect Principal : Type}
    {spec : BusinessSpec State Effect}
    {oldWeight newWeight : Principal → Nat}
    {oldThreshold newThreshold : Nat}
    {inHandover : State → Effect → Prop}
    {approvers : State → Effect → List Principal}
    {eligible : State → Principal → Prop}
    (hLaw : JointQuorumLaw spec oldWeight newWeight oldThreshold newThreshold
      inHandover approvers eligible)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s)
    (hHand : inHandover s e)
    (hSmall : totalWeight oldWeight (approvers s e) < oldThreshold) :
    ¬ spec.protocol.authorized s e := by
  intro hAuth
  have hGe := hLaw.meets_old_threshold s e hInv hAuth hHand
  omega

/-- **Constructive Cross-Epoch Intersection**: during live handover, any
joint-consensus approval set intersects *every* old-epoch majority quorum
`qOld` and *every* new-epoch majority quorum `qNew`, eliminating split-brain
decisions across configuration boundaries. Zero `Classical.choice`. -/
theorem JointQuorumLaw.intersects_old_and_new {State Effect Principal : Type}
    [DecidableEq Principal]
    {spec : BusinessSpec State Effect}
    {oldWeight newWeight : Principal → Nat}
    {oldThreshold newThreshold : Nat}
    {inHandover : State → Effect → Prop}
    {approvers : State → Effect → List Principal}
    {eligible : State → Principal → Prop}
    (hLaw : JointQuorumLaw spec oldWeight newWeight oldThreshold newThreshold
      inHandover approvers eligible)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s)
    (hAuth : spec.protocol.authorized s e)
    (hHand : inHandover s e)
    {oldPool newPool qOld qNew : List Principal}
    (hSubOld : ∀ p ∈ approvers s e, p ∈ oldPool)
    (hSubNew : ∀ p ∈ approvers s e, p ∈ newPool)
    (hNodupOld : qOld.Nodup) (hSubQOld : ∀ p ∈ qOld, p ∈ oldPool)
    (hNodupNew : qNew.Nodup) (hSubQNew : ∀ p ∈ qNew, p ∈ newPool)
    (hMajOld : oldThreshold + totalWeight oldWeight qOld > totalWeight oldWeight oldPool)
    (hMajNew : newThreshold + totalWeight newWeight qNew > totalWeight newWeight newPool) :
    (∃ pOld, pOld ∈ approvers s e ∧ pOld ∈ qOld) ∧
    (∃ pNew, pNew ∈ approvers s e ∧ pNew ∈ qNew) := by
  have hNodup := hLaw.distinct_approvers s e hInv hAuth hHand
  have hOld := hLaw.meets_old_threshold s e hInv hAuth hHand
  have hNew := hLaw.meets_new_threshold s e hInv hAuth hHand
  have hInterOld := quorum_intersection_of_majority oldWeight (approvers s e) qOld oldPool
    hNodup hNodupOld hSubOld hSubQOld (by omega)
  have hInterNew := quorum_intersection_of_majority newWeight (approvers s e) qNew newPool
    hNodup hNodupNew hSubNew hSubQNew (by omega)
  exact ⟨hInterOld, hInterNew⟩

/-- O(1) refinement preservation of `JointQuorumLaw`. -/
theorem JointQuorumLaw.ofRefines {State Effect Principal : Type}
    {child parent : BusinessSpec State Effect}
    {oldWeight newWeight : Principal → Nat}
    {oldThreshold newThreshold : Nat}
    {inHandover : State → Effect → Prop}
    {approvers : State → Effect → List Principal}
    {eligible : State → Principal → Prop}
    (hLaw : JointQuorumLaw parent oldWeight newWeight oldThreshold newThreshold
      inHandover approvers eligible)
    (hRef : BusinessRefines child parent) :
    JointQuorumLaw child oldWeight newWeight oldThreshold newThreshold
      inHandover approvers eligible where
  distinct_approvers := fun s e hInv hAuth hHand =>
    hLaw.distinct_approvers s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth) hHand
  eligible_approvers := fun s e hInv hAuth hHand =>
    hLaw.eligible_approvers s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth) hHand
  meets_old_threshold := fun s e hInv hAuth hHand =>
    hLaw.meets_old_threshold s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth) hHand
  meets_new_threshold := fun s e hInv hAuth hHand =>
    hLaw.meets_new_threshold s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth) hHand

/-- Every effect accepted along a `RuntimeMonitor` trace obeys `JointQuorumLaw`. -/
theorem RuntimeMonitor.enforceTrace_preserves_jointQuorum {State Effect Principal : Type}
    {spec : BusinessSpec State Effect}
    (mon : RuntimeMonitor spec)
    {oldWeight newWeight : Principal → Nat}
    {oldThreshold newThreshold : Nat}
    {inHandover : State → Effect → Prop}
    {approvers : State → Effect → List Principal}
    {eligible : State → Principal → Prop}
    (hLaw : JointQuorumLaw spec oldWeight newWeight oldThreshold newThreshold
      inHandover approvers eligible)
    (s0 : State) (es : List Effect) (hInv0 : spec.protocol.inv s0) :
    ∀ e ∈ (mon.enforceTrace s0 es).accepted,
      ∃ s, spec.protocol.inv s ∧
        (inHandover s e →
          (approvers s e).Nodup ∧
          (∀ p ∈ approvers s e, eligible s p) ∧
          totalWeight oldWeight (approvers s e) ≥ oldThreshold ∧
          totalWeight newWeight (approvers s e) ≥ newThreshold) := by
  induction es generalizing s0 with
  | nil =>
      intro e hMem
      simp [RuntimeMonitor.enforceTrace] at hMem
  | cons e rest ih =>
      simp only [RuntimeMonitor.enforceTrace, RuntimeMonitor.step]
      cases hDec : mon.decideAuth s0 e with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih s0 hInv0
      | true =>
          simp only [↓reduceIte]
          cases hStep : mon.applyStep s0 e with
          | none =>
              exact ih s0 hInv0
          | some next =>
              have hAuth : spec.protocol.authorized s0 e := mon.sound_auth s0 e hDec
              have hTrans : spec.protocol.transition s0 e next := mon.sound_step s0 e next hDec hStep
              have hInvNext : spec.protocol.inv next :=
                spec.protocol.step_sound s0 e next hInv0 hAuth hTrans
              intro x hMem
              cases List.mem_cons.mp hMem with
              | inl hEq =>
                  subst hEq
                  exact ⟨s0, hInv0, fun hHand =>
                    ⟨hLaw.distinct_approvers s0 x hInv0 hAuth hHand,
                     hLaw.eligible_approvers s0 x hInv0 hAuth hHand,
                     hLaw.meets_old_threshold s0 x hInv0 hAuth hHand,
                     hLaw.meets_new_threshold s0 x hInv0 hAuth hHand⟩⟩
              | inr hTail =>
                  exact ih next hInvNext x hTail

/-! ## 2. Multi-Asset Vector Conservation & Directional Rounding Safety -/

/-- Vector conservation law over an arbitrary index type `Asset`: every
authorized step preserves `total s a` and maintains `bound s a` across all
assets simultaneously. -/
structure MultiAssetConservationLaw {State Effect Asset : Type}
    (spec : BusinessSpec State Effect)
    (total : State → Asset → Int)
    (bound : State → Asset → Prop) : Prop where
  step_conserved : ∀ s e s',
    spec.protocol.inv s → spec.protocol.authorized s e → spec.protocol.transition s e s' →
    ∀ a : Asset, total s' a = total s a ∧ bound s' a

/-- Multi-step vector conservation across arbitrary authorized traces. -/
theorem MultiAssetConservationLaw.trace_conserved {State Effect Asset : Type}
    {spec : BusinessSpec State Effect}
    {total : State → Asset → Int}
    {bound : State → Asset → Prop}
    (hLaw : MultiAssetConservationLaw spec total bound) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      ∀ a : Asset, total s1 a = total s0 a
  | _, _, [], _, .nil _, _ => rfl
  | s0, _, e :: _, hInv0, .step (middle := next) hAuth hTrans hRest, a => by
      have hStep := (hLaw.step_conserved s0 e next hInv0 hAuth hTrans a).1
      have hInvNext := spec.protocol.step_sound s0 e next hInv0 hAuth hTrans
      have hTail := hLaw.trace_conserved hInvNext hRest a
      omega

/-- Multi-step asset-bound preservation for every non-empty or initially
bounded authorized trace. -/
theorem MultiAssetConservationLaw.trace_bound {State Effect Asset : Type}
    {spec : BusinessSpec State Effect}
    {total : State → Asset → Int}
    {bound : State → Asset → Prop}
    (hLaw : MultiAssetConservationLaw spec total bound) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      (∀ a, bound s0 a) →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      ∀ a : Asset, bound s1 a
  | _, _, [], _, hB0, .nil _, a => hB0 a
  | s0, _, e :: _, hInv0, _, .step (middle := next) hAuth hTrans hRest, a => by
      have hBNext : ∀ x, bound next x := fun x =>
        (hLaw.step_conserved s0 e next hInv0 hAuth hTrans x).2
      have hInvNext := spec.protocol.step_sound s0 e next hInv0 hAuth hTrans
      exact hLaw.trace_bound hInvNext hBNext hRest a

/-- Projecting a `MultiAssetConservationLaw` onto any single asset yields a
standard scalar `ConservationLaw`. -/
def MultiAssetConservationLaw.projectAsset {State Asset : Type}
    (total : State → Asset → Int)
    (bound : State → Asset → Prop)
    (name : String) (a : Asset) : ConservationLaw State :=
  { name := name
    total := fun s => total s a
    bound := fun s => bound s a }

/-- O(1) refinement preservation of `MultiAssetConservationLaw`. -/
theorem MultiAssetConservationLaw.ofRefines {State Effect Asset : Type}
    {child parent : BusinessSpec State Effect}
    {total : State → Asset → Int}
    {bound : State → Asset → Prop}
    (hLaw : MultiAssetConservationLaw parent total bound)
    (hRef : BusinessRefines child parent) :
    MultiAssetConservationLaw child total bound where
  step_conserved := fun s e s' hInv hAuth hTrans =>
    hLaw.step_conserved s e s'
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      (hRef.trans_antitone s e s' hTrans)

/-- `RuntimeMonitor.enforceTrace` preserves multi-asset vector totals end-to-end. -/
theorem RuntimeMonitor.enforceTrace_preserves_multiAssetConservation
    {State Effect Asset : Type}
    {spec : BusinessSpec State Effect}
    (mon : RuntimeMonitor spec)
    {total : State → Asset → Int}
    {bound : State → Asset → Prop}
    (hLaw : MultiAssetConservationLaw spec total bound)
    (s0 : State) (es : List Effect) (hInv0 : spec.protocol.inv s0) :
    ∀ a : Asset, total (mon.enforceTrace s0 es).finalState a = total s0 a :=
  hLaw.trace_conserved hInv0 (mon.enforceTrace_sound_trace s0 es)

/-- Directional rounding law: every authorized step moves the cumulative
protocol rounding surplus monotonically (`protocolSurplus s' ≥ protocolSurplus s`),
preventing split-and-merge fractional dust extraction. -/
structure RoundingDirectionLaw {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (protocolSurplus : State → Int) : Prop where
  step_monotone : ∀ s e s',
    spec.protocol.inv s → spec.protocol.authorized s e → spec.protocol.transition s e s' →
    protocolSurplus s' ≥ protocolSurplus s

/-- Trace-level monotonicity of protocol rounding surplus. -/
theorem RoundingDirectionLaw.trace_surplus_monotone {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {protocolSurplus : State → Int}
    (hLaw : RoundingDirectionLaw spec protocolSurplus) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      protocolSurplus s1 ≥ protocolSurplus s0
  | _, _, [], _, .nil _ => Int.le_refl _
  | s0, _, e :: _, hInv0, .step (middle := next) hAuth hTrans hRest => by
      have hStep := hLaw.step_monotone s0 e next hInv0 hAuth hTrans
      have hInvNext := spec.protocol.step_sound s0 e next hInv0 hAuth hTrans
      have hTail := hLaw.trace_surplus_monotone hInvNext hRest
      omega

/-- **No Rounding Dust Extraction**: across any authorized trace, net
counterparty gain `protocolSurplus s0 - protocolSurplus s1` is always `≤ 0`. -/
theorem RoundingDirectionLaw.trace_no_rounding_extraction {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {protocolSurplus : State → Int}
    (hLaw : RoundingDirectionLaw spec protocolSurplus)
    {s0 s1 : State} {tr : List Effect}
    (hInv0 : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1) :
    protocolSurplus s0 - protocolSurplus s1 ≤ 0 := by
  have hMono := hLaw.trace_surplus_monotone hInv0 hTr
  omega

/-- Every `RoundingDirectionLaw` directly induces a `NonIncreasingPotential`
over negated protocol surplus (`fun s => - protocolSurplus s`). -/
theorem RoundingDirectionLaw.to_nonIncreasingPotential {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {protocolSurplus : State → Int}
    (hLaw : RoundingDirectionLaw spec protocolSurplus) :
    NonIncreasingPotential spec (fun s => - protocolSurplus s) := by
  intro s0 tr s1 hInv0 hTr
  have hMono := hLaw.trace_surplus_monotone hInv0 hTr
  dsimp only
  omega

/-- O(1) refinement preservation of `RoundingDirectionLaw`. -/
theorem RoundingDirectionLaw.ofRefines {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    {protocolSurplus : State → Int}
    (hLaw : RoundingDirectionLaw parent protocolSurplus)
    (hRef : BusinessRefines child parent) :
    RoundingDirectionLaw child protocolSurplus where
  step_monotone := fun s e s' hInv hAuth hTrans =>
    hLaw.step_monotone s e s'
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      (hRef.trans_antitone s e s' hTrans)

/-- `RuntimeMonitor.enforceTrace` preserves directional rounding safety end-to-end. -/
theorem RuntimeMonitor.enforceTrace_preserves_roundingDirection {State Effect : Type}
    {spec : BusinessSpec State Effect}
    (mon : RuntimeMonitor spec)
    {protocolSurplus : State → Int}
    (hLaw : RoundingDirectionLaw spec protocolSurplus)
    (s0 : State) (es : List Effect) (hInv0 : spec.protocol.inv s0) :
    protocolSurplus (mon.enforceTrace s0 es).finalState ≥ protocolSurplus s0 :=
  hLaw.trace_surplus_monotone hInv0 (mon.enforceTrace_sound_trace s0 es)

/-! ## 3. Four-Valued Policy Composition & Conflict-Resolution Lattice -/

/-- Four-valued policy evaluation outcome distinguishing inapplicability
(`abstain`), explicit authorization (`permit`), explicit prohibition (`deny`),
and unresolved multi-authority contradiction (`conflict`). -/
inductive PolicyDecision where
  | abstain
  | permit
  | deny
  | conflict
  deriving DecidableEq, Repr

/-- Deny-overrides policy combination operator:
- `deny` absorbs every other value,
- `conflict` absorbs `permit`, `abstain`, and `conflict`,
- `permit` dominates `abstain`,
- `abstain` is the two-sided identity. -/
def denyOverrides : PolicyDecision → PolicyDecision → PolicyDecision
  | .deny, _ => .deny
  | _, .deny => .deny
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .permit, _ => .permit
  | _, .permit => .permit
  | .abstain, .abstain => .abstain

/-- Information-order join preserving contradictions explicitly:
combining `permit` with `deny` records `.conflict` instead of collapsing it. -/
def infoJoin : PolicyDecision → PolicyDecision → PolicyDecision
  | .abstain, d => d
  | d, .abstain => d
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .permit, .permit => .permit
  | .deny, .deny => .deny
  | .permit, .deny => .conflict
  | .deny, .permit => .conflict

theorem denyOverrides_assoc (a b c : PolicyDecision) :
    denyOverrides (denyOverrides a b) c = denyOverrides a (denyOverrides b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem denyOverrides_comm (a b : PolicyDecision) :
    denyOverrides a b = denyOverrides b a := by
  cases a <;> cases b <;> rfl

theorem denyOverrides_idem (a : PolicyDecision) :
    denyOverrides a a = a := by
  cases a <;> rfl

theorem denyOverrides_abstain_left (a : PolicyDecision) :
    denyOverrides .abstain a = a := by
  cases a <;> rfl

theorem denyOverrides_abstain_right (a : PolicyDecision) :
    denyOverrides a .abstain = a := by
  cases a <;> rfl

theorem denyOverrides_deny_left (a : PolicyDecision) :
    denyOverrides .deny a = .deny := by
  cases a <;> rfl

theorem denyOverrides_deny_right (a : PolicyDecision) :
    denyOverrides a .deny = .deny := by
  cases a <;> rfl

theorem denyOverrides_conflict_ne_permit (a : PolicyDecision) :
    denyOverrides .conflict a ≠ .permit := by
  cases a <;> decide

theorem infoJoin_assoc (a b c : PolicyDecision) :
    infoJoin (infoJoin a b) c = infoJoin a (infoJoin b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem infoJoin_comm (a b : PolicyDecision) :
    infoJoin a b = infoJoin b a := by
  cases a <;> cases b <;> rfl

theorem infoJoin_idem (a : PolicyDecision) :
    infoJoin a a = a := by
  cases a <;> rfl

theorem infoJoin_permit_deny :
    infoJoin .permit .deny = .conflict := rfl

/-- Fail-closed admissibility interpretation of a four-valued `PolicyDecision`:
only explicit `.permit` admits execution; `.abstain`, `.deny`, and `.conflict`
are all rejected. -/
def failClosedAdmits : PolicyDecision → Prop
  | .permit => True
  | .abstain | .deny | .conflict => False

instance (d : PolicyDecision) : Decidable (failClosedAdmits d) := by
  cases d <;> unfold failClosedAdmits <;> infer_instance

/-- Fold a list of policy evaluators under a chosen combining operator starting
from `.abstain`. -/
def evalPolicies {State Effect : Type}
    (combine : PolicyDecision → PolicyDecision → PolicyDecision)
    (policies : List (State → Effect → PolicyDecision))
    (s : State) (e : Effect) : PolicyDecision :=
  policies.foldl (fun acc p => combine acc (p s e)) .abstain

/-- If any policy in a list returns `.deny`, `evalPolicies denyOverrides`
always returns `.deny`. -/
theorem evalPolicies_denyOverrides_mem_deny {State Effect : Type}
    (policies : List (State → Effect → PolicyDecision))
    (s : State) (e : Effect)
    (hDeny : ∃ p ∈ policies, p s e = .deny) :
    evalPolicies denyOverrides policies s e = .deny := by
  unfold evalPolicies
  suffices hGen : ∀ (ps : List (State → Effect → PolicyDecision)) (acc : PolicyDecision),
      (acc = .deny ∨ ∃ p ∈ ps, p s e = .deny) →
      ps.foldl (fun a p => denyOverrides a (p s e)) acc = .deny from
    hGen policies .abstain (Or.inr hDeny)
  intro ps
  induction ps with
  | nil =>
      intro acc h
      cases h with
      | inl hEq => exact hEq
      | inr hEx =>
          rcases hEx with ⟨_, hMem, _⟩
          cases hMem
  | cons p rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      cases h with
      | inl hEq =>
          subst hEq
          exact Or.inl (denyOverrides_deny_left _)
      | inr hEx =>
          rcases hEx with ⟨q, hMem, hQ⟩
          cases List.mem_cons.mp hMem with
          | inl hEq =>
              subst hEq
              rw [hQ]
              exact Or.inl (denyOverrides_deny_right _)
          | inr hTail =>
              exact Or.inr ⟨q, hTail, hQ⟩

/-- If any policy returns `.conflict` (and none returns `.deny` to override it
further), `evalPolicies denyOverrides` can never return `.permit`. -/
theorem evalPolicies_denyOverrides_mem_conflict_ne_permit {State Effect : Type}
    (policies : List (State → Effect → PolicyDecision))
    (s : State) (e : Effect)
    (hConf : ∃ p ∈ policies, p s e = .conflict) :
    evalPolicies denyOverrides policies s e ≠ .permit := by
  unfold evalPolicies
  suffices hGen : ∀ (ps : List (State → Effect → PolicyDecision)) (acc : PolicyDecision),
      (acc = .deny ∨ acc = .conflict ∨ ∃ p ∈ ps, p s e = .conflict) →
      ps.foldl (fun a p => denyOverrides a (p s e)) acc ≠ .permit from
    hGen policies .abstain (Or.inr (Or.inr hConf))
  intro ps
  induction ps with
  | nil =>
      intro acc h
      simp only [List.foldl_nil]
      cases h with
      | inl hD => rw [hD]; decide
      | inr hRest =>
          cases hRest with
          | inl hC => rw [hC]; decide
          | inr hEx =>
              rcases hEx with ⟨_, hMem, _⟩
              cases hMem
  | cons p rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      cases h with
      | inl hD =>
          subst hD
          exact Or.inl (denyOverrides_deny_left _)
      | inr hRest =>
          cases hRest with
          | inl hC =>
              subst hC
              cases p s e with
              | deny => exact Or.inl rfl
              | conflict => exact Or.inr (Or.inl rfl)
              | permit => exact Or.inr (Or.inl rfl)
              | abstain => exact Or.inr (Or.inl rfl)
          | inr hEx =>
              rcases hEx with ⟨q, hMem, hQ⟩
              cases List.mem_cons.mp hMem with
              | inl hEq =>
                  subst hEq
                  rw [hQ]
                  cases acc with
                  | deny => exact Or.inl rfl
                  | conflict => exact Or.inr (Or.inl rfl)
                  | permit => exact Or.inr (Or.inl rfl)
                  | abstain => exact Or.inr (Or.inl rfl)
              | inr hTail =>
                  exact Or.inr (Or.inr ⟨q, hTail, hQ⟩)

/-- Policy lattice law: every authorized transition evaluates to `.permit`
under the combined four-valued policy evaluator `eval`. -/
structure PolicyLatticeLaw {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (eval : State → Effect → PolicyDecision) : Prop where
  authorized_permits : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → failClosedAdmits (eval s e)

/-- Canonical `SealedGuard` enforcing fail-closed four-valued policy evaluation. -/
def policyLatticeGuard {State Effect : Type}
    (name : String)
    (eval : State → Effect → PolicyDecision)
    (reason : String := "four-valued policy composition must resolve to explicit permit") :
    SealedGuard State Effect :=
  { name := name
    admits := fun s e => failClosedAdmits (eval s e)
    reason := reason }

theorem withSealedGuard_policyLattice {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (name : String)
    (eval : State → Effect → PolicyDecision) :
    PolicyLatticeLaw
      (withSealedGuard (policyLatticeGuard name eval) spec spec) eval where
  authorized_permits := fun _ _ _ hAuth => hAuth.2

theorem PolicyLatticeLaw.deny_blocks {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {eval : State → Effect → PolicyDecision}
    (hLaw : PolicyLatticeLaw spec eval)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s)
    (hDeny : eval s e = .deny) :
    ¬ spec.protocol.authorized s e := by
  intro hAuth
  have hAdm := hLaw.authorized_permits s e hInv hAuth
  rw [hDeny] at hAdm
  exact hAdm

theorem PolicyLatticeLaw.conflict_blocks {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {eval : State → Effect → PolicyDecision}
    (hLaw : PolicyLatticeLaw spec eval)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s)
    (hConf : eval s e = .conflict) :
    ¬ spec.protocol.authorized s e := by
  intro hAuth
  have hAdm := hLaw.authorized_permits s e hInv hAuth
  rw [hConf] at hAdm
  exact hAdm

theorem PolicyLatticeLaw.abstain_blocks {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {eval : State → Effect → PolicyDecision}
    (hLaw : PolicyLatticeLaw spec eval)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s)
    (hAbs : eval s e = .abstain) :
    ¬ spec.protocol.authorized s e := by
  intro hAuth
  have hAdm := hLaw.authorized_permits s e hInv hAuth
  rw [hAbs] at hAdm
  exact hAdm

/-- O(1) refinement preservation of `PolicyLatticeLaw`. -/
theorem PolicyLatticeLaw.ofRefines {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    {eval : State → Effect → PolicyDecision}
    (hLaw : PolicyLatticeLaw parent eval)
    (hRef : BusinessRefines child parent) :
    PolicyLatticeLaw child eval where
  authorized_permits := fun s e hInv hAuth =>
    hLaw.authorized_permits s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth)

/-- Every effect accepted by `RuntimeMonitor.enforceTrace` resolves to `.permit`. -/
theorem RuntimeMonitor.enforceTrace_preserves_policyLattice {State Effect : Type}
    {spec : BusinessSpec State Effect}
    (mon : RuntimeMonitor spec)
    {eval : State → Effect → PolicyDecision}
    (hLaw : PolicyLatticeLaw spec eval)
    (s0 : State) (es : List Effect) (hInv0 : spec.protocol.inv s0) :
    ∀ e ∈ (mon.enforceTrace s0 es).accepted,
      ∃ s, spec.protocol.inv s ∧ eval s e = .permit := by
  induction es generalizing s0 with
  | nil =>
      intro e hMem
      simp [RuntimeMonitor.enforceTrace] at hMem
  | cons e rest ih =>
      simp only [RuntimeMonitor.enforceTrace, RuntimeMonitor.step]
      cases hDec : mon.decideAuth s0 e with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih s0 hInv0
      | true =>
          simp only [↓reduceIte]
          cases hStep : mon.applyStep s0 e with
          | none =>
              exact ih s0 hInv0
          | some next =>
              have hAuth : spec.protocol.authorized s0 e := mon.sound_auth s0 e hDec
              have hTrans : spec.protocol.transition s0 e next := mon.sound_step s0 e next hDec hStep
              have hInvNext : spec.protocol.inv next :=
                spec.protocol.step_sound s0 e next hInv0 hAuth hTrans
              intro x hMem
              cases List.mem_cons.mp hMem with
              | inl hEq =>
                  subst hEq
                  have hAdm := hLaw.authorized_permits s0 x hInv0 hAuth
                  cases hEv : eval s0 x with
                  | permit => exact ⟨s0, hInv0, hEv⟩
                  | abstain => rw [hEv] at hAdm; cases hAdm
                  | deny => rw [hEv] at hAdm; cases hAdm
                  | conflict => rw [hEv] at hAdm; cases hAdm
              | inr hTail =>
                  exact ih next hInvNext x hTail

end LeanPoo.Business
