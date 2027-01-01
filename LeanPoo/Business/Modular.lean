import LeanPoo.Business.Algebra

/-!
  Modular Delegation, Hierarchical Budgets, Fail-Closed Quarantine,
  History-Preserving Compensation & Semantic Rely-Guarantee Composition
  (`LeanPoo.Business.Modular`).

  Provides domain-neutral, orthogonal library interfaces, guard constructors,
  and kernel-checked metatheory over `BusinessSpec State Effect` (`0 sorryAx`,
  `0 native_decide`, zero SMT in the TCB):

  1. **Transitive Lineage & Ancestor Revocation (`LineageOf`,
     `AncestorRevocationLaw`)**:
     Inductive reflexive-transitive lineage closure and monotone revocation law
     certifying that revoking any ancestor permanently blocks every descendant
     across arbitrary traces (`blocks_descendant_trace`,
     `revocation_cascade_trace`), with reusable `ancestorRevocationGuard`,
     O(1) refinement transfer, and runtime monitor preservation.
  2. **Hierarchical Lineage Budgets (`HierarchicalBudgetLaw`)**:
     Monotonically attenuated lineage ceilings (`cap s' a ≤ cap s a`) and
     ancestor spend dominance (`spent s leaf ≤ spent s anc ≤ cap s anc`),
     certifying that no descendant can exceed any ancestor's initial cap across
     arbitrary traces (`descendant_bounded_by_initial_ancestor_cap`), with
     reusable `hierarchicalBudgetGuard`, O(1) refinement transfer, and monitor
     preservation.
  3. **Fail-Closed Quarantine Persistence (`QuarantineLaw`)**:
     Irreversible monotone containment latch blocking restricted effects across
     arbitrary subsequent transitions (`persists_trace`,
     `blocks_restricted_trace`, `entry_blocks_later_restricted`), with reusable
     `quarantineGuard`, O(1) refinement transfer, and monitor preservation.
  4. **History-Preserving Compensable Pairs (`CompensablePairLaw`)**:
     Decouples reversible projected observations (`obs s2 = obs s0`) from a
     reflexive-transitive monotone history relation (`historyLe s0 s2`),
     proving both standalone and embedded compensation laws while guaranteeing
     monotone history across arbitrary traces.
  5. **Semantic Rely-Guarantee Shared-State Composition
     (`RelyGuaranteeContract`, `RelyGuaranteeDischarge`,
     `BusinessSpec.composeRelyGuarantee`)**:
     Upgrades disjoint-state parallel products to shared-state concurrent
     composition (`State`, `E1 ⊕ E2`) by discharging modular local rely/guarantee
     contracts without circularity or whole-system re-proof, lifting both
     `BusinessRefines` and certified `RuntimeMonitor`s functorially.
-/

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Business.Metatheory

/-! ## 1. Transitive Lineage & Ancestor Revocation -/

/-- Reflexive-transitive lineage closure induced by a direct parent relation:
`LineageOf parent anc leaf` holds when `anc` is `leaf` itself or an ancestor
along a finite chain of `parent` edges. -/
inductive LineageOf {AuthId : Type} (parent : AuthId → AuthId → Prop) :
    AuthId → AuthId → Prop where
  | self (a : AuthId) : LineageOf parent a a
  | step {anc mid leaf : AuthId} :
      parent anc mid → LineageOf parent mid leaf → LineageOf parent anc leaf

/-- Transitivity of `LineageOf`. -/
theorem LineageOf.trans {AuthId : Type} {parent : AuthId → AuthId → Prop}
    {a b c : AuthId}
    (hab : LineageOf parent a b) (hbc : LineageOf parent b c) :
    LineageOf parent a c := by
  induction hab with
  | self _ => exact hbc
  | step hEdge _ ih => exact LineageOf.step hEdge (ih hbc)

/-- Reusable sealed guard rejecting any effect whose invoked authority `leaf`
has a revoked ancestor `anc` in its lineage. -/
def ancestorRevocationGuard {State Effect AuthId : Type}
    (name : String)
    (invokedAuth : Effect → Option AuthId)
    (inLineage : State → AuthId → AuthId → Prop)
    (isRevoked : State → AuthId → Prop)
    (reason : String := "") : SealedGuard State Effect where
  name := name
  admits := fun s e =>
    ∀ leaf anc, invokedAuth e = some leaf → inLineage s anc leaf → ¬ isRevoked s anc
  reason := reason

/-- **Transitive Ancestor Revocation Law**:
- `revoked_monotone`: once an authority is revoked, it remains revoked across
  every authorized transition;
- `lineage_monotone`: recorded lineage edges persist across transitions;
- `blocks_descendant`: no authorized effect may invoke a leaf having any
  revoked ancestor in its lineage. -/
structure AncestorRevocationLaw {State Effect AuthId : Type}
    (spec : BusinessSpec State Effect)
    (invokedAuth : Effect → Option AuthId)
    (inLineage : State → AuthId → AuthId → Prop)
    (isRevoked : State → AuthId → Prop) : Prop where
  revoked_monotone :
    ∀ s e s' a,
      spec.protocol.inv s →
      spec.protocol.authorized s e →
      spec.protocol.transition s e s' →
      isRevoked s a → isRevoked s' a
  lineage_monotone :
    ∀ s e s' anc leaf,
      spec.protocol.inv s →
      spec.protocol.authorized s e →
      spec.protocol.transition s e s' →
      inLineage s anc leaf → inLineage s' anc leaf
  blocks_descendant :
    ∀ s e anc leaf,
      spec.protocol.inv s →
      spec.protocol.authorized s e →
      invokedAuth e = some leaf →
      inLineage s anc leaf →
      ¬ isRevoked s anc

/-- Once revoked, an authority stays revoked across every `AuthorizedTrace`. -/
theorem AncestorRevocationLaw.revoked_trace {State Effect AuthId : Type}
    {spec : BusinessSpec State Effect}
    {invokedAuth : Effect → Option AuthId}
    {inLineage : State → AuthId → AuthId → Prop}
    {isRevoked : State → AuthId → Prop}
    (law : AncestorRevocationLaw spec invokedAuth inLineage isRevoked) :
    ∀ {s0 s1 : State} {tr : List Effect} {a : AuthId},
      spec.protocol.inv s0 →
      isRevoked s0 a →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      isRevoked s1 a
  | _, _, [], _, _, hRev, .nil _ => hRev
  | _, _, _ :: _, _, hInit, hRev, .step hAuth hTrans hRest =>
      law.revoked_trace
        (spec.protocol.step_sound _ _ _ hInit hAuth hTrans)
        (law.revoked_monotone _ _ _ _ hInit hAuth hTrans hRev)
        hRest

/-- Recorded lineage membership persists across every `AuthorizedTrace`. -/
theorem AncestorRevocationLaw.lineage_trace {State Effect AuthId : Type}
    {spec : BusinessSpec State Effect}
    {invokedAuth : Effect → Option AuthId}
    {inLineage : State → AuthId → AuthId → Prop}
    {isRevoked : State → AuthId → Prop}
    (law : AncestorRevocationLaw spec invokedAuth inLineage isRevoked) :
    ∀ {s0 s1 : State} {tr : List Effect} {anc leaf : AuthId},
      spec.protocol.inv s0 →
      inLineage s0 anc leaf →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      inLineage s1 anc leaf
  | _, _, [], _, _, _, hLin, .nil _ => hLin
  | _, _, _ :: _, _, _, hInit, hLin, .step hAuth hTrans hRest =>
      law.lineage_trace
        (spec.protocol.step_sound _ _ _ hInit hAuth hTrans)
        (law.lineage_monotone _ _ _ _ _ hInit hAuth hTrans hLin)
        hRest

/-- **Descendant Blocking Across Arbitrary Traces**: once `anc` is revoked and
in `leaf`'s lineage at `s0`, NO effect anywhere in ANY subsequent
`AuthorizedTrace` can invoke `leaf`. -/
theorem AncestorRevocationLaw.blocks_descendant_trace {State Effect AuthId : Type}
    {spec : BusinessSpec State Effect}
    {invokedAuth : Effect → Option AuthId}
    {inLineage : State → AuthId → AuthId → Prop}
    {isRevoked : State → AuthId → Prop}
    (law : AncestorRevocationLaw spec invokedAuth inLineage isRevoked) :
    ∀ {s0 s1 : State} {tr : List Effect} {anc leaf : AuthId},
      spec.protocol.inv s0 →
      isRevoked s0 anc →
      inLineage s0 anc leaf →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      ∀ e, e ∈ tr → invokedAuth e ≠ some leaf
  | _, _, [], _, _, _, _, _, .nil _, _, hMem => nomatch hMem
  | _, _, x :: rest, anc, leaf, hInit, hRev, hLin, .step hAuth hTrans hRest, e, hMem => by
      intro hInv
      cases List.mem_cons.mp hMem with
      | inl hEq =>
          subst hEq
          exact law.blocks_descendant _ _ anc leaf hInit hAuth hInv hLin hRev
      | inr hTail =>
          exact law.blocks_descendant_trace
            (spec.protocol.step_sound _ x _ hInit hAuth hTrans)
            (law.revoked_monotone _ x _ anc hInit hAuth hTrans hRev)
            (law.lineage_monotone _ x _ anc leaf hInit hAuth hTrans hLin)
            hRest e hTail hInv

/-- **Cascade Revocation Across Split Traces**: if an authorized prefix `pre`
reaches an intermediate state `sMid` where `anc` is revoked and in `leaf`'s
lineage, then `anc` remains revoked at `sFinal` and NO effect in `post` can
invoke `leaf`. -/
theorem AncestorRevocationLaw.revocation_cascade_trace {State Effect AuthId : Type}
    {spec : BusinessSpec State Effect}
    {invokedAuth : Effect → Option AuthId}
    {inLineage : State → AuthId → AuthId → Prop}
    {isRevoked : State → AuthId → Prop}
    (law : AncestorRevocationLaw spec invokedAuth inLineage isRevoked)
    {s0 sMid sFinal : State} {pre post : List Effect} {anc leaf : AuthId}
    (hInit : spec.protocol.inv s0)
    (hPre : AuthorizedTrace spec.protocol.toEffectSystem s0 pre sMid)
    (hPost : AuthorizedTrace spec.protocol.toEffectSystem sMid post sFinal)
    (hRevMid : isRevoked sMid anc)
    (hLinMid : inLineage sMid anc leaf) :
    isRevoked sFinal anc ∧ ∀ e, e ∈ post → invokedAuth e ≠ some leaf := by
  have hInvMid : spec.protocol.inv sMid := spec.trace_sound hInit hPre
  exact ⟨law.revoked_trace hInvMid hRevMid hPost,
    law.blocks_descendant_trace hInvMid hRevMid hLinMid hPost⟩

/-- **O(1) Refinement Transfer**: `AncestorRevocationLaw` transfers
automatically from any `parent` specification to any refined `child`. -/
theorem Metatheory.BusinessRefines.preserves_ancestorRevocation
    {State Effect AuthId : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    {invokedAuth : Effect → Option AuthId}
    {inLineage : State → AuthId → AuthId → Prop}
    {isRevoked : State → AuthId → Prop}
    (law : AncestorRevocationLaw parent invokedAuth inLineage isRevoked) :
    AncestorRevocationLaw child invokedAuth inLineage isRevoked where
  revoked_monotone s e s' a hInv hAuth hTrans hRev :=
    law.revoked_monotone s e s' a
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      (hRef.trans_antitone s e s' hTrans)
      hRev
  lineage_monotone s e s' anc leaf hInv hAuth hTrans hLin :=
    law.lineage_monotone s e s' anc leaf
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      (hRef.trans_antitone s e s' hTrans)
      hLin
  blocks_descendant s e anc leaf hInv hAuth hLeaf hLin :=
    law.blocks_descendant s e anc leaf
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      hLeaf hLin

/-- **Runtime Monitor Enforcement of Ancestor Revocation**: executing
`enforceTrace` on any untrusted stream from a state where `anc` is revoked
preserves revocation and never accepts any effect invoking a descendant
`leaf`. -/
theorem RuntimeMonitor.enforceTrace_preserves_ancestorRevocation
    {State Effect AuthId : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    {invokedAuth : Effect → Option AuthId}
    {inLineage : State → AuthId → AuthId → Prop}
    {isRevoked : State → AuthId → Prop}
    (law : AncestorRevocationLaw spec invokedAuth inLineage isRevoked)
    (s0 : State) (stream : List Effect) (anc leaf : AuthId)
    (hInit : spec.protocol.inv s0)
    (hRev : isRevoked s0 anc)
    (hLin : inLineage s0 anc leaf) :
    isRevoked (m.enforceTrace s0 stream).finalState anc ∧
      ∀ e, e ∈ (m.enforceTrace s0 stream).accepted → invokedAuth e ≠ some leaf := by
  have hTr := m.enforceTrace_sound_trace s0 stream
  exact ⟨law.revoked_trace hInit hRev hTr,
    law.blocks_descendant_trace hInit hRev hLin hTr⟩

/-! ## 2. Hierarchical Lineage Budget Envelope -/

/-- Reusable sealed guard ensuring that charging `charge e` to an invoked
authority `leaf` does not push any ancestor `anc` in `leaf`'s lineage above
its cap. -/
def hierarchicalBudgetGuard {State Effect AuthId : Type}
    (name : String)
    (invokedAuth : Effect → Option AuthId)
    (charge : Effect → Int)
    (inLineage : State → AuthId → AuthId → Prop)
    (spent : State → AuthId → Int)
    (cap : State → AuthId → Int)
    (reason : String := "") : SealedGuard State Effect where
  name := name
  admits := fun s e =>
    ∀ leaf anc, invokedAuth e = some leaf → inLineage s anc leaf →
      spent s anc + charge e ≤ cap s anc
  reason := reason

/-- **Hierarchical Lineage Budget Law**:
- `spent_nonneg`: cumulative usage is non-negative at every valid state;
- `cap_nonincreasing`: authority caps attenuate monotonically (never increase);
- `spent_within_cap`: every authority stays within its own cap;
- `ancestor_dominates_descendant`: every ancestor's cumulative usage dominates
  every descendant's usage;
- `lineage_monotone`: lineage membership persists across transitions. -/
structure HierarchicalBudgetLaw {State Effect AuthId : Type}
    (spec : BusinessSpec State Effect)
    (inLineage : State → AuthId → AuthId → Prop)
    (spent : State → AuthId → Int)
    (cap : State → AuthId → Int) : Prop where
  spent_nonneg : ∀ s a, spec.protocol.inv s → 0 ≤ spent s a
  cap_nonincreasing :
    ∀ s e s' a,
      spec.protocol.inv s →
      spec.protocol.authorized s e →
      spec.protocol.transition s e s' →
      cap s' a ≤ cap s a
  spent_within_cap : ∀ s a, spec.protocol.inv s → spent s a ≤ cap s a
  ancestor_dominates_descendant :
    ∀ s anc leaf,
      spec.protocol.inv s →
      inLineage s anc leaf →
      spent s leaf ≤ spent s anc
  lineage_monotone :
    ∀ s e s' anc leaf,
      spec.protocol.inv s →
      spec.protocol.authorized s e →
      spec.protocol.transition s e s' →
      inLineage s anc leaf → inLineage s' anc leaf

/-- Each authority's cap is a `NonIncreasingPotential` of `spec`. -/
theorem HierarchicalBudgetLaw.cap_nonIncreasingPotential
    {State Effect AuthId : Type} {spec : BusinessSpec State Effect}
    {inLineage : State → AuthId → AuthId → Prop}
    {spent cap : State → AuthId → Int}
    (law : HierarchicalBudgetLaw spec inLineage spent cap)
    (a : AuthId) :
    NonIncreasingPotential spec (fun s => cap s a) := by
  have hMono : MonotoneProjection spec (fun s => - cap s a) := by
    intro s e s' hInv hAuth hTrans
    have hStep := law.cap_nonincreasing s e s' a hInv hAuth hTrans
    dsimp only
    omega
  intro s0 tr s1 hInv hTr
  have hLe := monotoneProjection_trace hMono hInv hTr
  dsimp only at hLe ⊢
  omega

/-- Cap attenuation holds across every `AuthorizedTrace`. -/
theorem HierarchicalBudgetLaw.cap_trace_nonincreasing
    {State Effect AuthId : Type} {spec : BusinessSpec State Effect}
    {inLineage : State → AuthId → AuthId → Prop}
    {spent cap : State → AuthId → Int}
    (law : HierarchicalBudgetLaw spec inLineage spent cap)
    {s0 s1 : State} {tr : List Effect} (a : AuthId)
    (hInit : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1) :
    cap s1 a ≤ cap s0 a := by
  have hPot := law.cap_nonIncreasingPotential a s0 tr s1 hInit hTr
  dsimp only at hPot
  omega

/-- Lineage membership persists across every `AuthorizedTrace`. -/
theorem HierarchicalBudgetLaw.lineage_trace
    {State Effect AuthId : Type} {spec : BusinessSpec State Effect}
    {inLineage : State → AuthId → AuthId → Prop}
    {spent cap : State → AuthId → Int}
    (law : HierarchicalBudgetLaw spec inLineage spent cap) :
    ∀ {s0 s1 : State} {tr : List Effect} {anc leaf : AuthId},
      spec.protocol.inv s0 →
      inLineage s0 anc leaf →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      inLineage s1 anc leaf
  | _, _, [], _, _, _, hLin, .nil _ => hLin
  | _, _, _ :: _, _, _, hInit, hLin, .step hAuth hTrans hRest =>
      law.lineage_trace
        (spec.protocol.step_sound _ _ _ hInit hAuth hTrans)
        (law.lineage_monotone _ _ _ _ _ hInit hAuth hTrans hLin)
        hRest

/-- **Lineage Ceiling Conservation**: across ANY `AuthorizedTrace` from `s0` to
`s1`, every descendant's final spend is bounded by its ancestor's final spend,
its ancestor's final cap, and its ancestor's initial cap. -/
theorem HierarchicalBudgetLaw.descendant_bounded_by_initial_ancestor_cap
    {State Effect AuthId : Type} {spec : BusinessSpec State Effect}
    {inLineage : State → AuthId → AuthId → Prop}
    {spent cap : State → AuthId → Int}
    (law : HierarchicalBudgetLaw spec inLineage spent cap)
    {s0 s1 : State} {tr : List Effect} {anc leaf : AuthId}
    (hInit : spec.protocol.inv s0)
    (hLin : inLineage s0 anc leaf)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1) :
    spent s1 leaf ≤ spent s1 anc ∧
      spent s1 anc ≤ cap s1 anc ∧
      cap s1 anc ≤ cap s0 anc := by
  have hInv1 : spec.protocol.inv s1 := spec.trace_sound hInit hTr
  have hLin1 : inLineage s1 anc leaf := law.lineage_trace hInit hLin hTr
  exact ⟨law.ancestor_dominates_descendant s1 anc leaf hInv1 hLin1,
    law.spent_within_cap s1 anc hInv1,
    law.cap_trace_nonincreasing anc hInit hTr⟩

/-- Direct corollary: no descendant's cumulative spend can ever exceed any
ancestor's initial cap across arbitrary traces. -/
theorem HierarchicalBudgetLaw.descendant_le_initial_ancestor_cap
    {State Effect AuthId : Type} {spec : BusinessSpec State Effect}
    {inLineage : State → AuthId → AuthId → Prop}
    {spent cap : State → AuthId → Int}
    (law : HierarchicalBudgetLaw spec inLineage spent cap)
    {s0 s1 : State} {tr : List Effect} {anc leaf : AuthId}
    (hInit : spec.protocol.inv s0)
    (hLin : inLineage s0 anc leaf)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1) :
    spent s1 leaf ≤ cap s0 anc := by
  have ⟨h1, h2, h3⟩ := law.descendant_bounded_by_initial_ancestor_cap hInit hLin hTr
  omega

/-- **O(1) Refinement Transfer**: `HierarchicalBudgetLaw` transfers
automatically from any `parent` specification to any refined `child`. -/
theorem Metatheory.BusinessRefines.preserves_hierarchicalBudget
    {State Effect AuthId : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    {inLineage : State → AuthId → AuthId → Prop}
    {spent cap : State → AuthId → Int}
    (law : HierarchicalBudgetLaw parent inLineage spent cap) :
    HierarchicalBudgetLaw child inLineage spent cap where
  spent_nonneg s a hInv := law.spent_nonneg s a (hRef.inv_implies s hInv)
  cap_nonincreasing s e s' a hInv hAuth hTrans :=
    law.cap_nonincreasing s e s' a
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      (hRef.trans_antitone s e s' hTrans)
  spent_within_cap s a hInv := law.spent_within_cap s a (hRef.inv_implies s hInv)
  ancestor_dominates_descendant s anc leaf hInv hLin :=
    law.ancestor_dominates_descendant s anc leaf (hRef.inv_implies s hInv) hLin
  lineage_monotone s e s' anc leaf hInv hAuth hTrans hLin :=
    law.lineage_monotone s e s' anc leaf
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      (hRef.trans_antitone s e s' hTrans)
      hLin

/-- **Runtime Monitor Enforcement of Hierarchical Budgets**: running
`enforceTrace` on any untrusted stream preserves the ancestor cap bound for
every descendant. -/
theorem RuntimeMonitor.enforceTrace_preserves_hierarchicalBudget
    {State Effect AuthId : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    {inLineage : State → AuthId → AuthId → Prop}
    {spent cap : State → AuthId → Int}
    (law : HierarchicalBudgetLaw spec inLineage spent cap)
    (s0 : State) (stream : List Effect) (anc leaf : AuthId)
    (hInit : spec.protocol.inv s0)
    (hLin : inLineage s0 anc leaf) :
    spent (m.enforceTrace s0 stream).finalState leaf ≤ cap s0 anc :=
  law.descendant_le_initial_ancestor_cap hInit hLin (m.enforceTrace_sound_trace s0 stream)

/-! ## 3. Fail-Closed Quarantine Persistence -/

/-- Reusable forbid-style sealed guard blocking restricted effects whenever the
state is quarantined while allowing non-restricted (e.g., observational)
effects. -/
def quarantineGuard {State Effect : Type}
    (name : String)
    (isQuarantined : State → Prop)
    (isRestricted : Effect → Prop)
    (reason : String := "") : SealedGuard State Effect where
  name := name
  admits := fun s e => ¬ (isQuarantined s ∧ isRestricted e)
  reason := reason

/-- **Fail-Closed Quarantine Law**:
- `quarantine_irreversible`: once entered, quarantine persists across every
  authorized transition (including recovery or reconciliation steps);
- `blocks_restricted`: no restricted effect can be authorized while quarantined. -/
structure QuarantineLaw {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (isQuarantined : State → Prop)
    (isRestricted : Effect → Prop) : Prop where
  quarantine_irreversible :
    ∀ s e s',
      spec.protocol.inv s →
      spec.protocol.authorized s e →
      spec.protocol.transition s e s' →
      isQuarantined s → isQuarantined s'
  blocks_restricted :
    ∀ s e,
      spec.protocol.inv s →
      spec.protocol.authorized s e →
      isQuarantined s → ¬ isRestricted e

/-- Once quarantined, the state remains quarantined across every
`AuthorizedTrace`. -/
theorem QuarantineLaw.persists_trace {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {isQuarantined : State → Prop} {isRestricted : Effect → Prop}
    (law : QuarantineLaw spec isQuarantined isRestricted) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      isQuarantined s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      isQuarantined s1
  | _, _, [], _, hQ, .nil _ => hQ
  | _, _, _ :: _, hInit, hQ, .step hAuth hTrans hRest =>
      law.persists_trace
        (spec.protocol.step_sound _ _ _ hInit hAuth hTrans)
        (law.quarantine_irreversible _ _ _ hInit hAuth hTrans hQ)
        hRest

/-- Once quarantined at `s0`, no restricted effect can appear anywhere in ANY
subsequent `AuthorizedTrace`. -/
theorem QuarantineLaw.blocks_restricted_trace {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {isQuarantined : State → Prop} {isRestricted : Effect → Prop}
    (law : QuarantineLaw spec isQuarantined isRestricted) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      isQuarantined s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      ∀ e, e ∈ tr → ¬ isRestricted e
  | _, _, [], _, _, .nil _, _, hMem => nomatch hMem
  | _, _, x :: rest, hInit, hQ, .step hAuth hTrans hRest, e, hMem => by
      cases List.mem_cons.mp hMem with
      | inl hEq =>
          subst hEq
          exact law.blocks_restricted _ _ hInit hAuth hQ
      | inr hTail =>
          exact law.blocks_restricted_trace
            (spec.protocol.step_sound _ x _ hInit hAuth hTrans)
            (law.quarantine_irreversible _ x _ hInit hAuth hTrans hQ)
            hRest e hTail

/-- **Post-Entry Quarantine Containment**: if an authorized prefix `pre` reaches
a quarantined state `sMid`, then `sFinal` remains quarantined and no effect in
`post` is restricted. -/
theorem QuarantineLaw.entry_blocks_later_restricted {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {isQuarantined : State → Prop} {isRestricted : Effect → Prop}
    (law : QuarantineLaw spec isQuarantined isRestricted)
    {s0 sMid sFinal : State} {pre post : List Effect}
    (hInit : spec.protocol.inv s0)
    (hPre : AuthorizedTrace spec.protocol.toEffectSystem s0 pre sMid)
    (hPost : AuthorizedTrace spec.protocol.toEffectSystem sMid post sFinal)
    (hQMid : isQuarantined sMid) :
    isQuarantined sFinal ∧ ∀ e, e ∈ post → ¬ isRestricted e := by
  have hInvMid : spec.protocol.inv sMid := spec.trace_sound hInit hPre
  exact ⟨law.persists_trace hInvMid hQMid hPost,
    law.blocks_restricted_trace hInvMid hQMid hPost⟩

/-- **O(1) Refinement Transfer**: `QuarantineLaw` transfers automatically from
any `parent` specification to any refined `child`. -/
theorem Metatheory.BusinessRefines.preserves_quarantine
    {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    {isQuarantined : State → Prop} {isRestricted : Effect → Prop}
    (law : QuarantineLaw parent isQuarantined isRestricted) :
    QuarantineLaw child isQuarantined isRestricted where
  quarantine_irreversible s e s' hInv hAuth hTrans hQ :=
    law.quarantine_irreversible s e s'
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      (hRef.trans_antitone s e s' hTrans)
      hQ
  blocks_restricted s e hInv hAuth hQ :=
    law.blocks_restricted s e
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      hQ

/-- **Runtime Monitor Enforcement of Quarantine**: running `enforceTrace` on
any untrusted stream starting from a quarantined state preserves quarantine
and accepts zero restricted effects. -/
theorem RuntimeMonitor.enforceTrace_preserves_quarantine
    {State Effect : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    {isQuarantined : State → Prop} {isRestricted : Effect → Prop}
    (law : QuarantineLaw spec isQuarantined isRestricted)
    (s0 : State) (stream : List Effect)
    (hInit : spec.protocol.inv s0)
    (hQ : isQuarantined s0) :
    isQuarantined (m.enforceTrace s0 stream).finalState ∧
      ∀ e, e ∈ (m.enforceTrace s0 stream).accepted → ¬ isRestricted e := by
  have hTr := m.enforceTrace_sound_trace s0 stream
  exact ⟨law.persists_trace hInit hQ hTr, law.blocks_restricted_trace hInit hQ hTr⟩

/-! ## 4. History-Preserving Compensable Action Pairs -/

/-- **History-Preserving Compensable Pair Law**:
Executing a forward effect `fwd` followed by its compensating effect `comp`
restores an abstract observable projection (`obs s2 = obs s0`) while every
authorized transition monotonically advances durable history (`historyLe`). -/
structure CompensablePairLaw {State Effect Obs : Type}
    (spec : BusinessSpec State Effect)
    (obs : State → Obs)
    (historyLe : State → State → Prop)
    (fwd comp : Effect) : Prop where
  history_refl : ∀ s, historyLe s s
  history_trans : ∀ a b c, historyLe a b → historyLe b c → historyLe a c
  step_history_monotone :
    ∀ s e s',
      spec.protocol.inv s →
      spec.protocol.authorized s e →
      spec.protocol.transition s e s' →
      historyLe s s'
  compensates_obs :
    ∀ s0 s1 s2,
      spec.protocol.inv s0 →
      spec.protocol.authorized s0 fwd →
      spec.protocol.transition s0 fwd s1 →
      spec.protocol.authorized s1 comp →
      spec.protocol.transition s1 comp s2 →
      obs s2 = obs s0

/-- Every `AuthorizedTrace` advances `historyLe` monotonically. -/
theorem CompensablePairLaw.trace_history_monotone {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {obs : State → Obs} {historyLe : State → State → Prop}
    {fwd comp : Effect}
    (law : CompensablePairLaw spec obs historyLe fwd comp) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      historyLe s0 s1
  | s, _, [], _, .nil _ => law.history_refl s
  | cur, final, e :: _, hInit, .step hAuth hTrans hRest =>
      law.history_trans cur _ final
        (law.step_history_monotone cur e _ hInit hAuth hTrans)
        (law.trace_history_monotone
          (spec.protocol.step_sound cur e _ hInit hAuth hTrans) hRest)

private theorem authorizedTrace_nil_state_eq {S : EffectSystem} :
    ∀ {a b : S.State}, AuthorizedTrace S a [] b → b = a
  | _, _, .nil _ => rfl

private theorem authorizedTrace_pair_extract {S : EffectSystem} {a c : S.State}
    {e1 e2 : S.Effect}
    (hTr : AuthorizedTrace S a [e1, e2] c) :
    ∃ b, S.Authorized a e1 ∧ S.Transition a e1 b ∧
         S.Authorized b e2 ∧ S.Transition b e2 c := by
  cases hTr with
  | step hA1 hT1 hTail1 =>
      cases hTail1 with
      | step hA2 hT2 hNil =>
          have hEq := authorizedTrace_nil_state_eq hNil
          subst hEq
          exact ⟨_, hA1, hT1, hA2, hT2⟩

/-- Executing an authorized `[fwd, comp]` pair restores `obs` exactly while
preserving monotone durable history (`historyLe s0 s2`). -/
theorem CompensablePairLaw.pair_restores_obs_preserves_history
    {State Effect Obs : Type} {spec : BusinessSpec State Effect}
    {obs : State → Obs} {historyLe : State → State → Prop}
    {fwd comp : Effect}
    (law : CompensablePairLaw spec obs historyLe fwd comp)
    {s0 s2 : State}
    (hInit : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 [fwd, comp] s2) :
    obs s2 = obs s0 ∧ historyLe s0 s2 := by
  have hHist : historyLe s0 s2 := law.trace_history_monotone hInit hTr
  rcases authorizedTrace_pair_extract hTr with ⟨s1, hA1, hT1, hA2, hT2⟩
  exact ⟨law.compensates_obs s0 s1 s2 hInit hA1 hT1 hA2 hT2, hHist⟩

/-- **Embedded Compensation Invariance**: inside any authorized trace
`pre ++ [fwd, comp] ++ post`, the compensated sub-trace restores `obs` to the
pre-forward state while durable history advances monotonically end-to-end. -/
theorem CompensablePairLaw.embedded_compensation_preserves_obs
    {State Effect Obs : Type} {spec : BusinessSpec State Effect}
    {obs : State → Obs} {historyLe : State → State → Prop}
    {fwd comp : Effect}
    (law : CompensablePairLaw spec obs historyLe fwd comp)
    {s0 sFinal : State} {pre post : List Effect}
    (hInit : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0
      (pre ++ [fwd, comp] ++ post) sFinal) :
    ∃ sPre sPost,
      AuthorizedTrace spec.protocol.toEffectSystem s0 pre sPre ∧
      AuthorizedTrace spec.protocol.toEffectSystem sPre [fwd, comp] sPost ∧
      AuthorizedTrace spec.protocol.toEffectSystem sPost post sFinal ∧
      obs sPost = obs sPre ∧
      historyLe s0 sFinal := by
  have hHist := law.trace_history_monotone hInit hTr
  rw [List.append_assoc] at hTr
  rcases authorized_trace_split hTr with ⟨sPre, hPre, hMidPost⟩
  rcases authorized_trace_split hMidPost with ⟨sPost, hPair, hPost⟩
  have hInvPre : spec.protocol.inv sPre := spec.trace_sound hInit hPre
  have ⟨hObsEq, _⟩ := law.pair_restores_obs_preserves_history hInvPre hPair
  exact ⟨sPre, sPost, hPre, hPair, hPost, hObsEq, hHist⟩

/-- **O(1) Refinement Transfer**: `CompensablePairLaw` transfers automatically
from any `parent` specification to any refined `child`. -/
theorem Metatheory.BusinessRefines.preserves_compensablePair
    {State Effect Obs : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    {obs : State → Obs} {historyLe : State → State → Prop}
    {fwd comp : Effect}
    (law : CompensablePairLaw parent obs historyLe fwd comp) :
    CompensablePairLaw child obs historyLe fwd comp where
  history_refl := law.history_refl
  history_trans := law.history_trans
  step_history_monotone s e s' hInv hAuth hTrans :=
    law.step_history_monotone s e s'
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      (hRef.trans_antitone s e s' hTrans)
  compensates_obs s0 s1 s2 hInv hA1 hT1 hA2 hT2 :=
    law.compensates_obs s0 s1 s2
      (hRef.inv_implies s0 hInv)
      (hRef.auth_antitone s0 fwd hA1)
      (hRef.trans_antitone s0 fwd s1 hT1)
      (hRef.auth_antitone s1 comp hA2)
      (hRef.trans_antitone s1 comp s2 hT2)

/-- **Runtime Monitor History Preservation**: executing `enforceTrace` over any
untrusted stream advances durable history monotonically. -/
theorem RuntimeMonitor.enforceTrace_preserves_history
    {State Effect Obs : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    {obs : State → Obs} {historyLe : State → State → Prop}
    {fwd comp : Effect}
    (law : CompensablePairLaw spec obs historyLe fwd comp)
    (s0 : State) (stream : List Effect)
    (hInit : spec.protocol.inv s0) :
    historyLe s0 (m.enforceTrace s0 stream).finalState :=
  law.trace_history_monotone hInit (m.enforceTrace_sound_trace s0 stream)

/-! ## 5. Semantic Rely-Guarantee Shared-State Composition -/

/-- Local Rely-Guarantee contract verified modularly on a single component
`spec`:
- `inv_stable_under_rely`: `spec`'s invariant survives every environment step
  satisfying `rely`;
- `step_satisfies_guar`: every authorized transition of `spec` from a valid
  state obeys `guar`. -/
structure RelyGuaranteeContract {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (rely guar : State → State → Prop) : Prop where
  inv_stable_under_rely :
    ∀ s s', spec.protocol.inv s → rely s s' → spec.protocol.inv s'
  step_satisfies_guar :
    ∀ s e s',
      spec.protocol.inv s →
      spec.protocol.authorized s e →
      spec.protocol.transition s e s' →
      guar s s'

/-- Non-circular cross-component Rely-Guarantee discharge between two
components operating over a shared `State`. -/
structure RelyGuaranteeDischarge {State : Type}
    (rely1 guar1 rely2 guar2 : State → State → Prop) : Prop where
  guar1_implies_rely2 : ∀ s s', guar1 s s' → rely2 s s'
  guar2_implies_rely1 : ∀ s s', guar2 s s' → rely1 s s'

/-- Local contract lifting across invariant-preserving refinement (e.g.,
guard/observation/forbid refinement stacks). -/
theorem RelyGuaranteeContract.ofRefines {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    {rely guar : State → State → Prop}
    (cParent : RelyGuaranteeContract parent rely guar)
    (hChildStable : ∀ s s', child.protocol.inv s → rely s s' → child.protocol.inv s') :
    RelyGuaranteeContract child rely guar where
  inv_stable_under_rely := hChildStable
  step_satisfies_guar s e s' hInv hAuth hTrans :=
    cParent.step_satisfies_guar s e s'
      (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth)
      (hRef.trans_antitone s e s' hTrans)

/-- **Shared-State Rely-Guarantee Interleaved Composition**:
Composes `spec1 : BusinessSpec State E1` and `spec2 : BusinessSpec State E2`
over a shared `State` with interleaved effects `E1 ⊕ E2` and joint invariant
`inv1 s ∧ inv2 s`, discharging `Protocol.preserved` constructively from the two
local `RelyGuaranteeContract`s and `RelyGuaranteeDischarge` with zero
whole-system re-proof. -/
def BusinessSpec.composeRelyGuarantee {State E1 E2 : Type}
    (spec1 : BusinessSpec State E1) (spec2 : BusinessSpec State E2)
    {rely1 guar1 rely2 guar2 : State → State → Prop}
    (c1 : RelyGuaranteeContract spec1 rely1 guar1)
    (c2 : RelyGuaranteeContract spec2 rely2 guar2)
    (hDisch : RelyGuaranteeDischarge rely1 guar1 rely2 guar2) :
    BusinessSpec State (E1 ⊕ E2) where
  name := s!"{spec1.name}‖{spec2.name}"
  protocol :=
    { inv := fun s => spec1.protocol.inv s ∧ spec2.protocol.inv s
      authorized := fun s e =>
        match e with
        | .inl e1 => spec1.protocol.authorized s e1
        | .inr e2 => spec2.protocol.authorized s e2
      transition := fun s e s' =>
        match e with
        | .inl e1 => spec1.protocol.transition s e1 s'
        | .inr e2 => spec2.protocol.transition s e2 s'
      step_sound := fun s e s' hInv hAuth hTrans => by
        cases e with
        | inl e1 =>
            have h1 := spec1.protocol.step_sound s e1 s' hInv.1 hAuth hTrans
            have hG1 := c1.step_satisfies_guar s e1 s' hInv.1 hAuth hTrans
            have h2 := c2.inv_stable_under_rely s s' hInv.2 (hDisch.guar1_implies_rely2 s s' hG1)
            exact ⟨h1, h2⟩
        | inr e2 =>
            have h2 := spec2.protocol.step_sound s e2 s' hInv.2 hAuth hTrans
            have hG2 := c2.step_satisfies_guar s e2 s' hInv.2 hAuth hTrans
            have h1 := c1.inv_stable_under_rely s s' hInv.1 (hDisch.guar2_implies_rely1 s s' hG2)
            exact ⟨h1, h2⟩ }
  threats := spec1.threats ++ spec2.threats
  assumptions := spec1.assumptions ++ spec2.assumptions
  guarantees := spec1.guarantees ++ spec2.guarantees

/-- Threat evaluation on a shared-state Rely-Guarantee composition decomposes
as the disjunction of component threats. -/
theorem BusinessSpec.composeRelyGuarantee_anyThreatActive {State E1 E2 : Type}
    (spec1 : BusinessSpec State E1) (spec2 : BusinessSpec State E2)
    {rely1 guar1 rely2 guar2 : State → State → Prop}
    (c1 : RelyGuaranteeContract spec1 rely1 guar1)
    (c2 : RelyGuaranteeContract spec2 rely2 guar2)
    (hDisch : RelyGuaranteeDischarge rely1 guar1 rely2 guar2)
    (s : State) :
    (spec1.composeRelyGuarantee spec2 c1 c2 hDisch).anyThreatActive s =
      (spec1.anyThreatActive s || spec2.anyThreatActive s) := by
  unfold BusinessSpec.anyThreatActive BusinessSpec.composeRelyGuarantee
  simp [List.any_append]

/-- **Shared-State Interleaved Trace Soundness**: arbitrary interleaved
`AuthorizedTrace`s over `E1 ⊕ E2` preserve both component invariants
simultaneously. -/
theorem BusinessSpec.composeRelyGuarantee_trace_sound {State E1 E2 : Type}
    (spec1 : BusinessSpec State E1) (spec2 : BusinessSpec State E2)
    {rely1 guar1 rely2 guar2 : State → State → Prop}
    (c1 : RelyGuaranteeContract spec1 rely1 guar1)
    (c2 : RelyGuaranteeContract spec2 rely2 guar2)
    (hDisch : RelyGuaranteeDischarge rely1 guar1 rely2 guar2)
    {s0 s1 : State} {tr : List (E1 ⊕ E2)}
    (hInit : spec1.protocol.inv s0 ∧ spec2.protocol.inv s0)
    (hTr : AuthorizedTrace
      (spec1.composeRelyGuarantee spec2 c1 c2 hDisch).protocol.toEffectSystem
      s0 tr s1) :
    spec1.protocol.inv s1 ∧ spec2.protocol.inv s1 :=
  (spec1.composeRelyGuarantee spec2 c1 c2 hDisch).trace_sound hInit hTr

/-- **Shared Preorder Preservation Under Interleaving**: any reflexive-transitive
relation `R : State → State → Prop` implied by both `guar1` and `guar2` holds
end-to-end across every interleaved `AuthorizedTrace`. -/
theorem BusinessSpec.composeRelyGuarantee_preserves_shared_preorder
    {State E1 E2 : Type}
    (spec1 : BusinessSpec State E1) (spec2 : BusinessSpec State E2)
    {rely1 guar1 rely2 guar2 : State → State → Prop}
    (c1 : RelyGuaranteeContract spec1 rely1 guar1)
    (c2 : RelyGuaranteeContract spec2 rely2 guar2)
    (hDisch : RelyGuaranteeDischarge rely1 guar1 rely2 guar2)
    (R : State → State → Prop)
    (hRefl : ∀ s, R s s)
    (hTransR : ∀ a b c, R a b → R b c → R a c)
    (hG1 : ∀ s s', guar1 s s' → R s s')
    (hG2 : ∀ s s', guar2 s s' → R s s') :
    ∀ {s0 s1 : State} {tr : List (E1 ⊕ E2)},
      spec1.protocol.inv s0 ∧ spec2.protocol.inv s0 →
      AuthorizedTrace
        (spec1.composeRelyGuarantee spec2 c1 c2 hDisch).protocol.toEffectSystem
        s0 tr s1 →
      R s0 s1
  | s, _, [], _, .nil _ => hRefl s
  | cur, final, e :: _, hInit, .step (middle := next) hAuth hTrans hRest => by
      have hNextInv : spec1.protocol.inv next ∧ spec2.protocol.inv next :=
        (spec1.composeRelyGuarantee spec2 c1 c2 hDisch).protocol.step_sound
          cur e next hInit hAuth hTrans
      have hStepR : R cur next := by
        cases e with
        | inl e1 => exact hG1 cur next (c1.step_satisfies_guar cur e1 next hInit.1 hAuth hTrans)
        | inr e2 => exact hG2 cur next (c2.step_satisfies_guar cur e2 next hInit.2 hAuth hTrans)
      exact hTransR cur next final hStepR
        (spec1.composeRelyGuarantee_preserves_shared_preorder spec2 c1 c2 hDisch
          R hRefl hTransR hG1 hG2 hNextInv hRest)

/-- **Functorial Refinement Over Shared-State Rely-Guarantee Composition**:
independent component refinements lift directly to a refinement of their
shared-state composition. -/
theorem Metatheory.BusinessRefines.composeRelyGuarantee {State E1 E2 : Type}
    {child1 parent1 : BusinessSpec State E1}
    {child2 parent2 : BusinessSpec State E2}
    {relyC1 guarC1 relyC2 guarC2 relyP1 guarP1 relyP2 guarP2 : State → State → Prop}
    (h1 : BusinessRefines child1 parent1)
    (h2 : BusinessRefines child2 parent2)
    (cChild1 : RelyGuaranteeContract child1 relyC1 guarC1)
    (cChild2 : RelyGuaranteeContract child2 relyC2 guarC2)
    (hDischC : RelyGuaranteeDischarge relyC1 guarC1 relyC2 guarC2)
    (cParent1 : RelyGuaranteeContract parent1 relyP1 guarP1)
    (cParent2 : RelyGuaranteeContract parent2 relyP2 guarP2)
    (hDischP : RelyGuaranteeDischarge relyP1 guarP1 relyP2 guarP2) :
    BusinessRefines
      (child1.composeRelyGuarantee child2 cChild1 cChild2 hDischC)
      (parent1.composeRelyGuarantee parent2 cParent1 cParent2 hDischP) where
  inv_implies s h := ⟨h1.inv_implies s h.1, h2.inv_implies s h.2⟩
  auth_antitone s e h := by
    cases e with
    | inl e1 => exact h1.auth_antitone s e1 h
    | inr e2 => exact h2.auth_antitone s e2 h
  trans_antitone s e s' h := by
    cases e with
    | inl e1 => exact h1.trans_antitone s e1 s' h
    | inr e2 => exact h2.trans_antitone s e2 s' h
  threat_monotone s h := by
    rw [BusinessSpec.composeRelyGuarantee_anyThreatActive] at h ⊢
    cases Bool.or_eq_true _ _ |>.mp h with
    | inl hL => simp [h1.threat_monotone s hL]
    | inr hR => simp [h2.threat_monotone s hR]

/-- **Shared-State Runtime Monitor Composition**: lifts two certified component
monitors `m1` and `m2` over the same `State` into a certified executable monitor
for `spec1.composeRelyGuarantee spec2 c1 c2 hDisch`. -/
def RuntimeMonitor.composeRelyGuarantee {State E1 E2 : Type}
    {spec1 : BusinessSpec State E1} {spec2 : BusinessSpec State E2}
    {rely1 guar1 rely2 guar2 : State → State → Prop}
    (c1 : RelyGuaranteeContract spec1 rely1 guar1)
    (c2 : RelyGuaranteeContract spec2 rely2 guar2)
    (hDisch : RelyGuaranteeDischarge rely1 guar1 rely2 guar2)
    (m1 : RuntimeMonitor spec1) (m2 : RuntimeMonitor spec2) :
    RuntimeMonitor (spec1.composeRelyGuarantee spec2 c1 c2 hDisch) where
  decideAuth := fun s e =>
    match e with
    | .inl e1 => m1.decideAuth s e1
    | .inr e2 => m2.decideAuth s e2
  applyStep := fun s e =>
    match e with
    | .inl e1 => m1.applyStep s e1
    | .inr e2 => m2.applyStep s e2
  sound_auth := fun s e h => by
    cases e with
    | inl e1 => exact m1.sound_auth s e1 h
    | inr e2 => exact m2.sound_auth s e2 h
  sound_step := fun s e s' hAuth hStep => by
    cases e with
    | inl e1 => exact m1.sound_step s e1 s' hAuth hStep
    | inr e2 => exact m2.sound_step s e2 s' hAuth hStep

end LeanPoo.Business
