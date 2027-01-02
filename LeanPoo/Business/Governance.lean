import LeanPoo.Business.Modular

/-!
# Governance, Bounded-Skew Lease & Pivot-Saga Algebra

General-purpose, domain-neutral formal verification abstractions for
multi-principal threshold governance, physical clock-skew lease bounds, and
three-phase compensable–pivot–retriable workflows:

1. **Weighted Threshold Quorums (`WeightedQuorumLaw`, `weightedQuorumGuard`,
   `quorum_intersection_of_majority`)**: enforces distinct (`Nodup`),
   dynamically eligible approval sets reaching a weight threshold—eliminating
   duplicate-signer replay and ineligible-actor inflation—and constructively
   proves majority-weight quorum intersection.
2. **Bounded-Skew & Strict-Uncertainty Lease Envelopes (`BoundedLeaseLaw`,
   `StrictUncertaintyLeaseLaw`, `leaseValidityGuard`, `strictLeaseGuard`)**:
   formalizes symmetric physical clock uncertainty `±skewBound` over natural
   timestamps, proving exact post-expiry staleness envelopes under local checks
   and strict zero-staleness guarantees under uncertainty-adjusted checks.
3. **Three-Phase Pivot-Split Sagas (`SagaPhase`, `PivotSagaLaw`)**: generalizes
   single-pair compensable actions to compensable–pivot–retriable workflows
   where pre-pivot aborts restore baseline observations with monotone durable
   history while post-pivot commitments never revert.

All theorems are constructive kernel proofs (`0 sorryAx`, `0 native_decide`,
`0 Classical.choice`) and lift functorially across `BusinessRefines` and
`RuntimeMonitor`.
-/

namespace LeanPoo.Business

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Business.Metatheory

private theorem trace_inv_preserved {State Effect : Type}
    (spec : BusinessSpec State Effect) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      spec.protocol.inv s1
  | _, _, [], hInv, .nil _ => hInv
  | s0, _, _ :: _, hInv0, .step (middle := next) hAuth hTrans hRest =>
      trace_inv_preserved spec (spec.protocol.step_sound s0 _ next hInv0 hAuth hTrans) hRest

/-! ## 1. Weighted Threshold Quorums & Constructive Intersection -/

/-- Sum of weights over a list of approving principals. -/
def totalWeight {Principal : Type} (weight : Principal → Nat) : List Principal → Nat
  | [] => 0
  | p :: ps => weight p + totalWeight weight ps

@[simp] theorem totalWeight_nil {Principal : Type} (weight : Principal → Nat) :
    totalWeight weight [] = 0 := rfl

@[simp] theorem totalWeight_cons {Principal : Type} (weight : Principal → Nat)
    (p : Principal) (ps : List Principal) :
    totalWeight weight (p :: ps) = weight p + totalWeight weight ps := rfl

theorem totalWeight_singleton {Principal : Type} (weight : Principal → Nat) (p : Principal) :
    totalWeight weight [p] = weight p := by
  simp [totalWeight]

theorem totalWeight_append {Principal : Type} (weight : Principal → Nat)
    (xs ys : List Principal) :
    totalWeight weight (xs ++ ys) = totalWeight weight xs + totalWeight weight ys := by
  induction xs with
  | nil => simp [totalWeight]
  | cons x rest ih =>
      simp [totalWeight, ih, Nat.add_assoc]

/-- Constructive removal of the first occurrence of `p` using `DecidableEq`
(avoids `BEq`/`Classical.choice` overhead). -/
def eraseFirst {Principal : Type} [DecidableEq Principal]
    (p : Principal) : List Principal → List Principal
  | [] => []
  | y :: rest => if y = p then rest else y :: eraseFirst p rest

theorem mem_eraseFirst_of_ne {Principal : Type} [DecidableEq Principal]
    {p q : Principal} {ys : List Principal} (hNe : q ≠ p) (hMem : q ∈ ys) :
    q ∈ eraseFirst p ys := by
  induction ys with
  | nil => cases hMem
  | cons y rest ih =>
      unfold eraseFirst
      split
      · rename_i hEq
        cases hMem with
        | head => exact absurd hEq hNe
        | tail _ h => exact h
      · cases hMem with
        | head => exact List.mem_cons_self
        | tail _ h => exact List.mem_cons_of_mem y (ih h)

theorem totalWeight_erase_add {Principal : Type} [DecidableEq Principal]
    (weight : Principal → Nat) {p : Principal} {ys : List Principal}
    (hMem : p ∈ ys) :
    totalWeight weight ys = weight p + totalWeight weight (eraseFirst p ys) := by
  induction ys with
  | nil => cases hMem
  | cons y rest ih =>
      unfold eraseFirst
      split
      · rename_i hEq
        subst hEq
        rfl
      · rename_i hNe
        have hMem' : p ∈ rest := by
          cases hMem with
          | head => exact absurd rfl hNe
          | tail _ h => exact h
        have hRec := ih hMem'
        simp only [totalWeight]
        omega

/-- A duplicate-free subset of principals cannot exceed the total weight of a
superset list. -/
theorem totalWeight_le_of_nodup_subset {Principal : Type} [DecidableEq Principal]
    (weight : Principal → Nat) :
    ∀ {xs ys : List Principal},
      xs.Nodup →
      (∀ p ∈ xs, p ∈ ys) →
      totalWeight weight xs ≤ totalWeight weight ys
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hNodup, hSub => by
      have hXMem : x ∈ ys := hSub x (List.mem_cons_self)
      have hNodupParts := List.nodup_cons.mp hNodup
      have hRestSub : ∀ p ∈ rest, p ∈ eraseFirst x ys := by
        intro p hPMem
        have hNe : p ≠ x := fun hEq => hNodupParts.1 (hEq ▸ hPMem)
        exact mem_eraseFirst_of_ne hNe (hSub p (List.mem_cons_of_mem x hPMem))
      have hRec := totalWeight_le_of_nodup_subset weight hNodupParts.2 hRestSub
      have hErase := totalWeight_erase_add weight hXMem
      simp only [totalWeight]
      omega

/-- **Constructive Weighted Quorum Intersection**: for any finite principal pool
`pool` and two duplicate-free quorums `q1, q2 ⊆ pool` whose combined weight
strictly exceeds `totalWeight weight pool`, there exists an explicit common
principal `p ∈ q1 ∧ p ∈ q2`. Zero `Classical.choice`. -/
theorem quorum_intersection_of_majority {Principal : Type} [DecidableEq Principal]
    (weight : Principal → Nat) (q1 q2 pool : List Principal)
    (hNodup1 : q1.Nodup) (hNodup2 : q2.Nodup)
    (hSub1 : ∀ p ∈ q1, p ∈ pool) (hSub2 : ∀ p ∈ q2, p ∈ pool)
    (hMaj : totalWeight weight q1 + totalWeight weight q2 > totalWeight weight pool) :
    ∃ p, p ∈ q1 ∧ p ∈ q2 := by
  let pred : Principal → Bool := fun x => decide (x ∈ q2)
  cases hFind : q1.find? pred with
  | some p =>
      have hMem1 : p ∈ q1 := List.mem_of_find?_eq_some hFind
      have hPred : pred p = true := List.find?_some hFind
      exact ⟨p, hMem1, of_decide_eq_true hPred⟩
  | none =>
      exfalso
      have hDisj : ∀ a ∈ q1, ∀ b ∈ q2, a ≠ b := by
        intro a hA b hB hEq
        subst hEq
        exact (List.find?_eq_none.mp hFind a hA) (decide_eq_true hB)
      have hNodupApp : (q1 ++ q2).Nodup :=
        List.nodup_append.mpr ⟨hNodup1, hNodup2, hDisj⟩
      have hSubApp : ∀ p ∈ q1 ++ q2, p ∈ pool := by
        intro p hP
        cases List.mem_append.mp hP with
        | inl h1 => exact hSub1 p h1
        | inr h2 => exact hSub2 p h2
      have hLe := totalWeight_le_of_nodup_subset weight hNodupApp hSubApp
      rw [totalWeight_append] at hLe
      omega

/-- Weighted multi-principal quorum law: every authorized transition requiring
quorum carries a duplicate-free list of dynamically eligible approvers whose
combined weight reaches `threshold`. -/
structure WeightedQuorumLaw {State Effect Principal : Type}
    (spec : BusinessSpec State Effect)
    (weight : Principal → Nat)
    (threshold : Nat)
    (quorumRequired : State → Effect → Prop)
    (approvers : State → Effect → List Principal)
    (eligible : State → Principal → Prop) : Prop where
  distinct_approvers : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → quorumRequired s e →
    (approvers s e).Nodup
  eligible_approvers : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → quorumRequired s e →
    ∀ p ∈ approvers s e, eligible s p
  meets_threshold : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → quorumRequired s e →
    totalWeight weight (approvers s e) ≥ threshold

/-- Canonical `SealedGuard` enforcing distinct, dynamically eligible weighted
quorum approval whenever `quorumRequired s e` holds. -/
def weightedQuorumGuard {State Effect Principal : Type}
    (name : String)
    (weight : Principal → Nat)
    (threshold : Nat)
    (quorumRequired : State → Effect → Prop)
    (approvers : State → Effect → List Principal)
    (eligible : State → Principal → Prop)
    (reason : String := "") : SealedGuard State Effect where
  name := name
  admits := fun s e =>
    quorumRequired s e →
      (approvers s e).Nodup ∧
      (∀ p ∈ approvers s e, eligible s p) ∧
      totalWeight weight (approvers s e) ≥ threshold
  reason := reason

/-- Attaching `weightedQuorumGuard` via `withSealedGuard` immediately certifies
`WeightedQuorumLaw`. -/
theorem withSealedGuard_weightedQuorum {State Effect Principal : Type}
    (spec : BusinessSpec State Effect) (name : String)
    (weight : Principal → Nat) (threshold : Nat)
    (quorumRequired : State → Effect → Prop)
    (approvers : State → Effect → List Principal)
    (eligible : State → Principal → Prop) :
    WeightedQuorumLaw
      (applyBusinessMixin
        (withSealedGuard (weightedQuorumGuard name weight threshold quorumRequired approvers eligible))
        spec)
      weight threshold quorumRequired approvers eligible where
  distinct_approvers := fun _ _ _ hAuth hReq => (hAuth.2 hReq).1
  eligible_approvers := fun _ _ _ hAuth hReq => (hAuth.2 hReq).2.1
  meets_threshold := fun _ _ _ hAuth hReq => (hAuth.2 hReq).2.2

/-- A single principal whose weight is strictly below `threshold` cannot satisfy
a weighted quorum even by repeating itself or submitting an empty approval set. -/
theorem WeightedQuorumLaw.blocks_single_below_threshold {State Effect Principal : Type}
    {spec : BusinessSpec State Effect}
    {weight : Principal → Nat} {threshold : Nat}
    {quorumRequired : State → Effect → Prop}
    {approvers : State → Effect → List Principal}
    {eligible : State → Principal → Prop}
    (law : WeightedQuorumLaw spec weight threshold quorumRequired approvers eligible)
    {s : State} {e : Effect} {p : Principal}
    (hInv : spec.protocol.inv s) (hReq : quorumRequired s e)
    (hOnly : ∀ q ∈ approvers s e, q = p)
    (hBelow : weight p < threshold) :
    ¬ spec.protocol.authorized s e := by
  intro hAuth
  have hNodup := law.distinct_approvers s e hInv hAuth hReq
  have hGe := law.meets_threshold s e hInv hAuth hReq
  cases hList : approvers s e with
  | nil =>
      rw [hList] at hGe
      simp [totalWeight] at hGe
      omega
  | cons a rest =>
      rw [hList] at hNodup hGe
      have hA : a = p := hOnly a (by rw [hList]; exact List.mem_cons_self)
      have hRestNil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons b bs =>
            exfalso
            have hB : b = p := hOnly b (by rw [hList]; exact List.mem_cons_of_mem a List.mem_cons_self)
            have hNotMem := (List.nodup_cons.mp hNodup).1
            apply hNotMem
            rw [hA, ← hB]
            exact List.mem_cons_self
      subst hRestNil
      rw [hA] at hGe
      simp [totalWeight] at hGe
      omega

/-- Any approval list containing an ineligible principal (such as an excluded
proposer or revoked signer) is rejected. -/
theorem WeightedQuorumLaw.blocks_ineligible {State Effect Principal : Type}
    {spec : BusinessSpec State Effect}
    {weight : Principal → Nat} {threshold : Nat}
    {quorumRequired : State → Effect → Prop}
    {approvers : State → Effect → List Principal}
    {eligible : State → Principal → Prop}
    (law : WeightedQuorumLaw spec weight threshold quorumRequired approvers eligible)
    {s : State} {e : Effect} {p : Principal}
    (hInv : spec.protocol.inv s) (hReq : quorumRequired s e)
    (hMem : p ∈ approvers s e) (hInelig : ¬ eligible s p) :
    ¬ spec.protocol.authorized s e := by
  intro hAuth
  exact hInelig (law.eligible_approvers s e hInv hAuth hReq p hMem)

/-- **O(1) Refinement Preservation**: strengthening a `BusinessSpec` preserves
`WeightedQuorumLaw` with zero re-proof. -/
theorem BusinessRefines.preserves_weightedQuorum {State Effect Principal : Type}
    {refined base : BusinessSpec State Effect}
    (hRef : BusinessRefines refined base)
    {weight : Principal → Nat} {threshold : Nat}
    {quorumRequired : State → Effect → Prop}
    {approvers : State → Effect → List Principal}
    {eligible : State → Principal → Prop}
    (law : WeightedQuorumLaw base weight threshold quorumRequired approvers eligible) :
    WeightedQuorumLaw refined weight threshold quorumRequired approvers eligible where
  distinct_approvers := fun s e hInv hAuth hReq =>
    law.distinct_approvers s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth) hReq
  eligible_approvers := fun s e hInv hAuth hReq =>
    law.eligible_approvers s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth) hReq
  meets_threshold := fun s e hInv hAuth hReq =>
    law.meets_threshold s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth) hReq

/-- Any step admitted by a certified `RuntimeMonitor` satisfies the spec's
`WeightedQuorumLaw`. -/
theorem RuntimeMonitor.enforceTrace_preserves_weightedQuorum {State Effect Principal : Type}
    {spec : BusinessSpec State Effect}
    (mon : RuntimeMonitor spec)
    {weight : Principal → Nat} {threshold : Nat}
    {quorumRequired : State → Effect → Prop}
    {approvers : State → Effect → List Principal}
    {eligible : State → Principal → Prop}
    (law : WeightedQuorumLaw spec weight threshold quorumRequired approvers eligible)
    {s0 : State} (hInv0 : spec.protocol.inv s0) (es : List Effect)
    {e : Effect} (hReq : quorumRequired (mon.enforceTrace s0 es).finalState e)
    (hAuth : spec.protocol.authorized (mon.enforceTrace s0 es).finalState e) :
    (approvers (mon.enforceTrace s0 es).finalState e).Nodup ∧
    (∀ p ∈ approvers (mon.enforceTrace s0 es).finalState e,
      eligible (mon.enforceTrace s0 es).finalState p) ∧
    totalWeight weight (approvers (mon.enforceTrace s0 es).finalState e) ≥ threshold := by
  have hInv1 := mon.enforceTrace_preserves_inv s0 es hInv0
  exact ⟨law.distinct_approvers _ e hInv1 hAuth hReq,
         law.eligible_approvers _ e hInv1 hAuth hReq,
         law.meets_threshold _ e hInv1 hAuth hReq⟩

/-! ## 2. Bounded-Skew & Strict-Uncertainty Lease Envelopes -/

/-- Optimistic local-clock lease law under symmetric physical clock uncertainty
`|localTime s - authTime s| ≤ skewBound` (expressed subtraction-free on `Nat`). -/
structure BoundedLeaseLaw {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (localTime : State → Nat)
    (authTime : State → Nat)
    (skewBound : Nat)
    (leaseRequired : State → Effect → Prop)
    (leaseExpiry : State → Effect → Nat) : Prop where
  clock_skew_bound : ∀ s, spec.protocol.inv s →
    localTime s ≤ authTime s + skewBound ∧ authTime s ≤ localTime s + skewBound
  local_within_lease : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → leaseRequired s e →
    localTime s ≤ leaseExpiry s e

/-- Canonical `SealedGuard` enforcing local lease validity `localTime s ≤ leaseExpiry s e`. -/
def leaseValidityGuard {State Effect : Type}
    (name : String)
    (localTime : State → Nat)
    (leaseRequired : State → Effect → Prop)
    (leaseExpiry : State → Effect → Nat)
    (reason : String := "") : SealedGuard State Effect where
  name := name
  admits := fun s e => leaseRequired s e → localTime s ≤ leaseExpiry s e
  reason := reason

/-- Attaching `leaseValidityGuard` certifies `BoundedLeaseLaw` whenever the
spec invariant maintains the symmetric clock-skew bound. -/
theorem withSealedGuard_boundedLease {State Effect : Type}
    (spec : BusinessSpec State Effect) (name : String)
    (localTime authTime : State → Nat) (skewBound : Nat)
    (leaseRequired : State → Effect → Prop) (leaseExpiry : State → Effect → Nat)
    (hSkew : ∀ s, spec.protocol.inv s →
      localTime s ≤ authTime s + skewBound ∧ authTime s ≤ localTime s + skewBound) :
    BoundedLeaseLaw
      (applyBusinessMixin
        (withSealedGuard (leaseValidityGuard name localTime leaseRequired leaseExpiry))
        spec)
      localTime authTime skewBound leaseRequired leaseExpiry where
  clock_skew_bound := hSkew
  local_within_lease := fun _ _ _ hAuth hReq => hAuth.2 hReq

/-- Exact worst-case post-expiry staleness envelope: every authorized
lease-gated effect executes with `authTime s ≤ leaseExpiry s e + skewBound`. -/
theorem BoundedLeaseLaw.auth_within_envelope {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {localTime authTime : State → Nat} {skewBound : Nat}
    {leaseRequired : State → Effect → Prop} {leaseExpiry : State → Effect → Nat}
    (law : BoundedLeaseLaw spec localTime authTime skewBound leaseRequired leaseExpiry)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s) (hAuth : spec.protocol.authorized s e)
    (hReq : leaseRequired s e) :
    authTime s ≤ leaseExpiry s e + skewBound := by
  have hSkew := (law.clock_skew_bound s hInv).2
  have hLoc := law.local_within_lease s e hInv hAuth hReq
  omega

/-- Once authoritative time strictly exceeds `leaseExpiry s e + skewBound`,
no lease-gated effect can be authorized. -/
theorem BoundedLeaseLaw.rejects_past_envelope {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {localTime authTime : State → Nat} {skewBound : Nat}
    {leaseRequired : State → Effect → Prop} {leaseExpiry : State → Effect → Nat}
    (law : BoundedLeaseLaw spec localTime authTime skewBound leaseRequired leaseExpiry)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s) (hReq : leaseRequired s e)
    (hPast : authTime s > leaseExpiry s e + skewBound) :
    ¬ spec.protocol.authorized s e := by
  intro hAuth
  have hBound := law.auth_within_envelope hInv hAuth hReq
  omega

/-- Auxiliary trace monotonicity for natural-number clocks. -/
theorem nat_clock_trace_monotone {State Effect : Type}
    {spec : BusinessSpec State Effect} {clock : State → Nat}
    (hMono : ∀ s e s', spec.protocol.inv s → spec.protocol.authorized s e →
      spec.protocol.transition s e s' → clock s ≤ clock s') :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      clock s0 ≤ clock s1
  | _, _, [], _, .nil _ => Nat.le_refl _
  | s0, _, _ :: _, hInv0, .step (middle := next) hAuth hTrans hRest =>
      have hStep : clock s0 ≤ clock next := hMono s0 _ next hInv0 hAuth hTrans
      have hInvNext : spec.protocol.inv next := spec.protocol.step_sound s0 _ next hInv0 hAuth hTrans
      Nat.le_trans hStep (nat_clock_trace_monotone hMono hInvNext hRest)

/-- Once authoritative time has passed `cap + skewBound`, no future state
reachable along any `AuthorizedTrace` can authorize a lease with expiry `≤ cap`. -/
theorem BoundedLeaseLaw.trace_rejects_after_window {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {localTime authTime : State → Nat} {skewBound : Nat}
    {leaseRequired : State → Effect → Prop} {leaseExpiry : State → Effect → Nat}
    (law : BoundedLeaseLaw spec localTime authTime skewBound leaseRequired leaseExpiry)
    (hAuthMono : ∀ s e s', spec.protocol.inv s → spec.protocol.authorized s e →
      spec.protocol.transition s e s' → authTime s ≤ authTime s')
    {s0 s1 : State} {tr : List Effect} {cap : Nat} {e : Effect}
    (hInv0 : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1)
    (hPast0 : authTime s0 > cap + skewBound)
    (hReq : leaseRequired s1 e) (hCap : leaseExpiry s1 e ≤ cap) :
    ¬ spec.protocol.authorized s1 e := by
  have hInv1 : spec.protocol.inv s1 := trace_inv_preserved spec hInv0 hTr
  have hMono := nat_clock_trace_monotone hAuthMono hInv0 hTr
  exact law.rejects_past_envelope hInv1 hReq (by omega)

/-- **O(1) Refinement Preservation** for `BoundedLeaseLaw`. -/
theorem BusinessRefines.preserves_boundedLease {State Effect : Type}
    {refined base : BusinessSpec State Effect}
    (hRef : BusinessRefines refined base)
    {localTime authTime : State → Nat} {skewBound : Nat}
    {leaseRequired : State → Effect → Prop} {leaseExpiry : State → Effect → Nat}
    (law : BoundedLeaseLaw base localTime authTime skewBound leaseRequired leaseExpiry) :
    BoundedLeaseLaw refined localTime authTime skewBound leaseRequired leaseExpiry where
  clock_skew_bound := fun s hInv => law.clock_skew_bound s (hRef.inv_implies s hInv)
  local_within_lease := fun s e hInv hAuth hReq =>
    law.local_within_lease s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth) hReq

/-- Conservative uncertainty-adjusted lease law (`localTime s + skewBound ≤ leaseExpiry s e`),
eliminating post-expiry staleness completely under symmetric `±skewBound` clock drift. -/
structure StrictUncertaintyLeaseLaw {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (localTime : State → Nat)
    (authTime : State → Nat)
    (skewBound : Nat)
    (leaseRequired : State → Effect → Prop)
    (leaseExpiry : State → Effect → Nat) : Prop where
  clock_skew_bound : ∀ s, spec.protocol.inv s →
    localTime s ≤ authTime s + skewBound ∧ authTime s ≤ localTime s + skewBound
  local_within_strict_lease : ∀ s e,
    spec.protocol.inv s → spec.protocol.authorized s e → leaseRequired s e →
    localTime s + skewBound ≤ leaseExpiry s e

/-- Canonical `SealedGuard` enforcing conservative uncertainty-adjusted lease expiry. -/
def strictLeaseGuard {State Effect : Type}
    (name : String)
    (localTime : State → Nat)
    (skewBound : Nat)
    (leaseRequired : State → Effect → Prop)
    (leaseExpiry : State → Effect → Nat)
    (reason : String := "") : SealedGuard State Effect where
  name := name
  admits := fun s e => leaseRequired s e → localTime s + skewBound ≤ leaseExpiry s e
  reason := reason

/-- **Zero-Staleness Guarantee**: every authorized step under
`StrictUncertaintyLeaseLaw` strictly satisfies `authTime s ≤ leaseExpiry s e`. -/
theorem StrictUncertaintyLeaseLaw.zero_staleness {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {localTime authTime : State → Nat} {skewBound : Nat}
    {leaseRequired : State → Effect → Prop} {leaseExpiry : State → Effect → Nat}
    (law : StrictUncertaintyLeaseLaw spec localTime authTime skewBound leaseRequired leaseExpiry)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s) (hAuth : spec.protocol.authorized s e)
    (hReq : leaseRequired s e) :
    authTime s ≤ leaseExpiry s e := by
  have hSkew := (law.clock_skew_bound s hInv).2
  have hStrict := law.local_within_strict_lease s e hInv hAuth hReq
  omega

/-- Strict lease law rejects any lease-gated effect as soon as
`authTime s > leaseExpiry s e`, with zero post-expiry leakage. -/
theorem StrictUncertaintyLeaseLaw.rejects_at_auth_expiry {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {localTime authTime : State → Nat} {skewBound : Nat}
    {leaseRequired : State → Effect → Prop} {leaseExpiry : State → Effect → Nat}
    (law : StrictUncertaintyLeaseLaw spec localTime authTime skewBound leaseRequired leaseExpiry)
    {s : State} {e : Effect}
    (hInv : spec.protocol.inv s) (hReq : leaseRequired s e)
    (hExpired : authTime s > leaseExpiry s e) :
    ¬ spec.protocol.authorized s e := by
  intro hAuth
  have hZero := law.zero_staleness hInv hAuth hReq
  omega

/-- Every `StrictUncertaintyLeaseLaw` implies the weaker `BoundedLeaseLaw`. -/
theorem StrictUncertaintyLeaseLaw.toBoundedLease {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {localTime authTime : State → Nat} {skewBound : Nat}
    {leaseRequired : State → Effect → Prop} {leaseExpiry : State → Effect → Nat}
    (law : StrictUncertaintyLeaseLaw spec localTime authTime skewBound leaseRequired leaseExpiry) :
    BoundedLeaseLaw spec localTime authTime skewBound leaseRequired leaseExpiry where
  clock_skew_bound := law.clock_skew_bound
  local_within_lease := fun s e hInv hAuth hReq => by
    have hStrict := law.local_within_strict_lease s e hInv hAuth hReq
    omega

/-- **O(1) Refinement Preservation** for `StrictUncertaintyLeaseLaw`. -/
theorem BusinessRefines.preserves_strictLease {State Effect : Type}
    {refined base : BusinessSpec State Effect}
    (hRef : BusinessRefines refined base)
    {localTime authTime : State → Nat} {skewBound : Nat}
    {leaseRequired : State → Effect → Prop} {leaseExpiry : State → Effect → Nat}
    (law : StrictUncertaintyLeaseLaw base localTime authTime skewBound leaseRequired leaseExpiry) :
    StrictUncertaintyLeaseLaw refined localTime authTime skewBound leaseRequired leaseExpiry where
  clock_skew_bound := fun s hInv => law.clock_skew_bound s (hRef.inv_implies s hInv)
  local_within_strict_lease := fun s e hInv hAuth hReq =>
    law.local_within_strict_lease s e (hRef.inv_implies s hInv) (hRef.auth_antitone s e hAuth) hReq

/-- Certified `RuntimeMonitor` preserves the bounded-skew staleness envelope. -/
theorem RuntimeMonitor.enforceTrace_preserves_boundedLease {State Effect : Type}
    {spec : BusinessSpec State Effect}
    (mon : RuntimeMonitor spec)
    {localTime authTime : State → Nat} {skewBound : Nat}
    {leaseRequired : State → Effect → Prop} {leaseExpiry : State → Effect → Nat}
    (law : BoundedLeaseLaw spec localTime authTime skewBound leaseRequired leaseExpiry)
    {s0 : State} (hInv0 : spec.protocol.inv s0) (es : List Effect)
    {e : Effect} (hReq : leaseRequired (mon.enforceTrace s0 es).finalState e)
    (hAuth : spec.protocol.authorized (mon.enforceTrace s0 es).finalState e) :
    authTime (mon.enforceTrace s0 es).finalState ≤
      leaseExpiry (mon.enforceTrace s0 es).finalState e + skewBound :=
  law.auth_within_envelope (mon.enforceTrace_preserves_inv s0 es hInv0) hAuth hReq

/-! ## 3. Three-Phase Pivot-Split Sagas -/

/-- Canonical phases of a three-phase compensable–pivot–retriable workflow. -/
inductive SagaPhase where
  | compensable
  | pivoted
  | completed
  | aborted
  deriving DecidableEq, Repr

/-- Whether a workflow has crossed its irreversible pivot point. -/
def SagaPhase.isPostPivot : SagaPhase → Bool
  | .pivoted | .completed => true
  | .compensable | .aborted => false

/-- Three-phase pivot-split saga law:
- Durable history (`histLE`) advances monotonically across every authorized step.
- Crossing the pivot establishes `committed` and prevents ever reverting to
  `.compensable` or `.aborted`.
- `.completed` and `.aborted` are terminal.
- Entering `.aborted` restores the abstract observable projection `obs` to
  `baselineObs` while keeping monotone history. -/
structure PivotSagaLaw {State Effect Obs : Type}
    (spec : BusinessSpec State Effect)
    (phase : State → SagaPhase)
    (obs : State → Obs)
    (baselineObs : Obs)
    (histLE : State → State → Prop)
    (committed : State → Prop) : Prop where
  hist_refl : ∀ s, histLE s s
  hist_trans : ∀ {s0 s1 s2}, histLE s0 s1 → histLE s1 s2 → histLE s0 s2
  history_monotone : ∀ s e s',
    spec.protocol.inv s → spec.protocol.authorized s e → spec.protocol.transition s e s' →
    histLE s s'
  pivot_irreversible : ∀ s e s',
    spec.protocol.inv s → spec.protocol.authorized s e → spec.protocol.transition s e s' →
    (phase s).isPostPivot = true → (phase s').isPostPivot = true
  completed_terminal : ∀ s e s',
    spec.protocol.inv s → spec.protocol.authorized s e → spec.protocol.transition s e s' →
    phase s = .completed → phase s' = .completed
  aborted_terminal : ∀ s e s',
    spec.protocol.inv s → spec.protocol.authorized s e → spec.protocol.transition s e s' →
    phase s = .aborted → phase s' = .aborted
  postPivot_implies_committed : ∀ s,
    spec.protocol.inv s → (phase s).isPostPivot = true → committed s
  committed_persists : ∀ s e s',
    spec.protocol.inv s → spec.protocol.authorized s e → spec.protocol.transition s e s' →
    committed s → committed s'
  aborted_restores_baseline : ∀ s,
    spec.protocol.inv s → phase s = .aborted → obs s = baselineObs

/-- Arbitrary `AuthorizedTrace`s advance durable history monotonically. -/
theorem PivotSagaLaw.trace_history_monotone {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {phase : State → SagaPhase} {obs : State → Obs} {baselineObs : Obs}
    {histLE : State → State → Prop} {committed : State → Prop}
    (law : PivotSagaLaw spec phase obs baselineObs histLE committed) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      histLE s0 s1
  | s0, _, [], _, .nil _ => law.hist_refl s0
  | s0, _, _ :: _, hInv0, .step (middle := next) hAuth hTrans hRest =>
      have hStep := law.history_monotone s0 _ next hInv0 hAuth hTrans
      have hInvNext := spec.protocol.step_sound s0 _ next hInv0 hAuth hTrans
      law.hist_trans hStep (law.trace_history_monotone hInvNext hRest)

/-- Once past the pivot, no finite `AuthorizedTrace` can ever revert to
`.compensable` or `.aborted`. -/
theorem PivotSagaLaw.postPivot_persists_trace {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {phase : State → SagaPhase} {obs : State → Obs} {baselineObs : Obs}
    {histLE : State → State → Prop} {committed : State → Prop}
    (law : PivotSagaLaw spec phase obs baselineObs histLE committed) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      (phase s0).isPostPivot = true →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      (phase s1).isPostPivot = true
  | _, _, [], _, hPost, .nil _ => hPost
  | s0, _, _ :: _, hInv0, hPost, .step (middle := next) hAuth hTrans hRest =>
      have hPostNext := law.pivot_irreversible s0 _ next hInv0 hAuth hTrans hPost
      have hInvNext := spec.protocol.step_sound s0 _ next hInv0 hAuth hTrans
      law.postPivot_persists_trace hInvNext hPostNext hRest

/-- Corollary: once pivoted or completed, no trace can ever abort or return to
`.compensable`. -/
theorem PivotSagaLaw.pivot_never_aborts_or_reverts {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {phase : State → SagaPhase} {obs : State → Obs} {baselineObs : Obs}
    {histLE : State → State → Prop} {committed : State → Prop}
    (law : PivotSagaLaw spec phase obs baselineObs histLE committed)
    {s0 s1 : State} {tr : List Effect}
    (hInv0 : spec.protocol.inv s0)
    (hPost : (phase s0).isPostPivot = true)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1) :
    phase s1 ≠ .compensable ∧ phase s1 ≠ .aborted := by
  have hPost1 := law.postPivot_persists_trace hInv0 hPost hTr
  constructor
  · intro hComp
    rw [hComp] at hPost1
    cases hPost1
  · intro hAbort
    rw [hAbort] at hPost1
    cases hPost1

/-- Once committed, commitment persists across every subsequent `AuthorizedTrace`. -/
theorem PivotSagaLaw.committed_persists_trace {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {phase : State → SagaPhase} {obs : State → Obs} {baselineObs : Obs}
    {histLE : State → State → Prop} {committed : State → Prop}
    (law : PivotSagaLaw spec phase obs baselineObs histLE committed) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      committed s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      committed s1
  | _, _, [], _, hCom, .nil _ => hCom
  | s0, _, _ :: _, hInv0, hCom, .step (middle := next) hAuth hTrans hRest =>
      have hComNext := law.committed_persists s0 _ next hInv0 hAuth hTrans hCom
      have hInvNext := spec.protocol.step_sound s0 _ next hInv0 hAuth hTrans
      law.committed_persists_trace hInvNext hComNext hRest

/-- Terminal `.completed` phase persists across arbitrary traces. -/
theorem PivotSagaLaw.completed_persists_trace {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {phase : State → SagaPhase} {obs : State → Obs} {baselineObs : Obs}
    {histLE : State → State → Prop} {committed : State → Prop}
    (law : PivotSagaLaw spec phase obs baselineObs histLE committed) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      phase s0 = .completed →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      phase s1 = .completed
  | _, _, [], _, hDone, .nil _ => hDone
  | s0, _, _ :: _, hInv0, hDone, .step (middle := next) hAuth hTrans hRest =>
      have hDoneNext := law.completed_terminal s0 _ next hInv0 hAuth hTrans hDone
      have hInvNext := spec.protocol.step_sound s0 _ next hInv0 hAuth hTrans
      law.completed_persists_trace hInvNext hDoneNext hRest

/-- Terminal `.aborted` phase persists across arbitrary traces. -/
theorem PivotSagaLaw.aborted_persists_trace {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {phase : State → SagaPhase} {obs : State → Obs} {baselineObs : Obs}
    {histLE : State → State → Prop} {committed : State → Prop}
    (law : PivotSagaLaw spec phase obs baselineObs histLE committed) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      phase s0 = .aborted →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      phase s1 = .aborted
  | _, _, [], _, hAb, .nil _ => hAb
  | s0, _, _ :: _, hInv0, hAb, .step (middle := next) hAuth hTrans hRest =>
      have hAbNext := law.aborted_terminal s0 _ next hInv0 hAuth hTrans hAb
      have hInvNext := spec.protocol.step_sound s0 _ next hInv0 hAuth hTrans
      law.aborted_persists_trace hInvNext hAbNext hRest

/-- Any authorized trace ending in `.aborted` restores `baselineObs` while
retaining full monotone history `histLE s0 s1`. -/
theorem PivotSagaLaw.abort_trace_restores_obs_preserves_history {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {phase : State → SagaPhase} {obs : State → Obs} {baselineObs : Obs}
    {histLE : State → State → Prop} {committed : State → Prop}
    (law : PivotSagaLaw spec phase obs baselineObs histLE committed)
    {s0 s1 : State} {tr : List Effect}
    (hInv0 : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1)
    (hAborted : phase s1 = .aborted) :
    obs s1 = baselineObs ∧ histLE s0 s1 :=
  ⟨law.aborted_restores_baseline s1 (trace_inv_preserved spec hInv0 hTr) hAborted,
   law.trace_history_monotone hInv0 hTr⟩

/-- **O(1) Refinement Preservation** for `PivotSagaLaw`. -/
theorem BusinessRefines.preserves_pivotSaga {State Effect Obs : Type}
    {refined base : BusinessSpec State Effect}
    (hRef : BusinessRefines refined base)
    {phase : State → SagaPhase} {obs : State → Obs} {baselineObs : Obs}
    {histLE : State → State → Prop} {committed : State → Prop}
    (law : PivotSagaLaw base phase obs baselineObs histLE committed) :
    PivotSagaLaw refined phase obs baselineObs histLE committed where
  hist_refl := law.hist_refl
  hist_trans := law.hist_trans
  history_monotone := fun s e s' hInv hAuth hTrans =>
    law.history_monotone s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans)
  pivot_irreversible := fun s e s' hInv hAuth hTrans hPost =>
    law.pivot_irreversible s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hPost
  completed_terminal := fun s e s' hInv hAuth hTrans hDone =>
    law.completed_terminal s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hDone
  aborted_terminal := fun s e s' hInv hAuth hTrans hAb =>
    law.aborted_terminal s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hAb
  postPivot_implies_committed := fun s hInv hPost =>
    law.postPivot_implies_committed s (hRef.inv_implies s hInv) hPost
  committed_persists := fun s e s' hInv hAuth hTrans hCom =>
    law.committed_persists s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hCom
  aborted_restores_baseline := fun s hInv hAb =>
    law.aborted_restores_baseline s (hRef.inv_implies s hInv) hAb

/-- Certified `RuntimeMonitor` execution preserves post-pivot irreversibility
and monotone history across arbitrary adversarial effect streams. -/
theorem RuntimeMonitor.enforceTrace_preserves_pivotSaga {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    (mon : RuntimeMonitor spec)
    {phase : State → SagaPhase} {obs : State → Obs} {baselineObs : Obs}
    {histLE : State → State → Prop} {committed : State → Prop}
    (law : PivotSagaLaw spec phase obs baselineObs histLE committed)
    {s0 : State} (hInv0 : spec.protocol.inv s0) (es : List Effect) :
    histLE s0 (mon.enforceTrace s0 es).finalState ∧
    ((phase s0).isPostPivot = true →
      (phase (mon.enforceTrace s0 es).finalState).isPostPivot = true) := by
  have hTr := mon.enforceTrace_sound_trace s0 es
  exact ⟨law.trace_history_monotone hInv0 hTr,
         fun hPost => law.postPivot_persists_trace hInv0 hPost hTr⟩

end LeanPoo.Business
