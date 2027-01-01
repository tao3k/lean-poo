import LeanPoo.Business.Relational

/-!
  Reusable Behavioral Policy Algebra, Capability Lifecycles, Windowed Budgets,
  History Separation & Fair-Step Convergence (`LeanPoo.Business.Algebra`).

  Provides domain-neutral, orthogonal library interfaces, guard constructors,
  and kernel-checked metatheory over `BusinessSpec State Effect` (`0 sorryAx`,
  `0 native_decide`, zero SMT in the TCB):

  1. **Behavioral Policy Equivalence (`PolicyEquiv`)**:
     Mutual behavioral refinement (`BusinessRefines a b ∧ BusinessRefines b a`)
     forming a congruence over `BusinessSpec.product`, inducing exact trace,
     invariant, and threat bijections, and certifying semantic/set equivalence
     of arbitrary `withSealedGuards` refactorings (reordering, deduplication,
     and logically equivalent predicate rewrites).
  2. **Linear Capability Lifecycle (`CapabilityLifecycleLaw`)**:
     Disjoint active/spent key lifecycle ensuring irreversible consumption
     (`capability_non_resurrection`) and strict single-use semantics across
     arbitrary traces (`capability_no_double_consume`), with reusable
     `capabilityActiveGuard`, O(1) refinement transfer, and monitor preservation.
  3. **Multi-Step History Separation (`HistorySeparationLaw`)**:
     Principal-disjointness law across arbitrary multi-step traces preventing
     any principal who executed a role-A effect from later executing a role-B
     effect (`historySeparation_no_self_pair`), with reusable
     `historySeparationGuard`, O(1) refinement transfer, and monitor soundness.
  4. **Windowed / Epoch-Indexed Budget Envelope (`WindowBudgetLaw`)**:
     Reduces monotonically indexed per-window budgets directly to
     `NonIncreasingPotential` (`to_nonIncreasingPotential`), yielding exact
     same-window, adjacent-window, and multi-window cumulative bounds, plus
     reusable `windowBudgetGuard`, O(1) refinement transfer, and monitor bounds.
  5. **Fair-Step Convergence (`FairStepProgress`)**:
     Constructive scheduling-aware progress law proving that ANY authorized
     trace with arbitrary competing neutral steps converges to `isGoal` once
     the scheduled helpful-step count reaches `rank s0`, transferring in O(1)
     across `BusinessRefines` and `RuntimeMonitor.enforceTrace`.
-/

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Business.Metatheory

/-! ## 1. Behavioral Policy Equivalence & Guard-Stack Refactoring -/

/-- Behavioral policy equivalence between two specifications over the same
`(State, Effect)` carrier: mutual `BusinessRefines`. -/
def PolicyEquiv {State Effect : Type}
    (specA specB : BusinessSpec State Effect) : Prop :=
  BusinessRefines specA specB ∧ BusinessRefines specB specA

theorem PolicyEquiv.refl {State Effect : Type}
    (spec : BusinessSpec State Effect) :
    PolicyEquiv spec spec :=
  ⟨BusinessRefines.refl spec, BusinessRefines.refl spec⟩

theorem PolicyEquiv.symm {State Effect : Type}
    {specA specB : BusinessSpec State Effect}
    (h : PolicyEquiv specA specB) :
    PolicyEquiv specB specA :=
  ⟨h.2, h.1⟩

theorem PolicyEquiv.trans {State Effect : Type}
    {specA specB specC : BusinessSpec State Effect}
    (hab : PolicyEquiv specA specB) (hbc : PolicyEquiv specB specC) :
    PolicyEquiv specA specC :=
  ⟨BusinessRefines.trans hab.1 hbc.1, BusinessRefines.trans hbc.2 hab.2⟩

/-- Equivalent specifications have identical state invariants. -/
theorem PolicyEquiv.inv_iff {State Effect : Type}
    {specA specB : BusinessSpec State Effect}
    (h : PolicyEquiv specA specB) (s : State) :
    specA.protocol.inv s ↔ specB.protocol.inv s :=
  ⟨h.1.inv_implies s, h.2.inv_implies s⟩

/-- Equivalent specifications admit the exact same `AuthorizedTrace`s. -/
theorem PolicyEquiv.trace_iff {State Effect : Type}
    {specA specB : BusinessSpec State Effect}
    (h : PolicyEquiv specA specB) {s0 s1 : State} {tr : List Effect} :
    AuthorizedTrace specA.protocol.toEffectSystem s0 tr s1 ↔
    AuthorizedTrace specB.protocol.toEffectSystem s0 tr s1 :=
  ⟨h.1.trace_inclusion, h.2.trace_inclusion⟩

/-- Equivalent specifications preserve identical active threat sets. -/
theorem PolicyEquiv.threat_iff {State Effect : Type}
    {specA specB : BusinessSpec State Effect}
    (h : PolicyEquiv specA specB) (s : State) :
    specA.anyThreatActive s = true ↔ specB.anyThreatActive s = true :=
  ⟨h.2.threat_monotone s, h.1.threat_monotone s⟩

/-- Congruence of `PolicyEquiv` with respect to parallel `BusinessSpec.product`. -/
theorem PolicyEquiv.product {S1 E1 S2 E2 : Type}
    {specA1 specB1 : BusinessSpec S1 E1}
    {specA2 specB2 : BusinessSpec S2 E2}
    (h1 : PolicyEquiv specA1 specB1) (h2 : PolicyEquiv specA2 specB2) :
    PolicyEquiv (BusinessSpec.product specA1 specA2)
                (BusinessSpec.product specB1 specB2) :=
  ⟨BusinessRefines.product h1.1 h2.1, BusinessRefines.product h1.2 h2.2⟩

private theorem withSealedGuards_preserves_trans_field {State Effect : Type}
    (guards : List (SealedGuard State Effect)) (base : BusinessSpec State Effect) :
    (applyBusinessMixin (withSealedGuards guards) base).protocol.transition =
      base.protocol.transition := by
  induction guards with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem withSealedGuards_preserves_threats_field {State Effect : Type}
    (guards : List (SealedGuard State Effect)) (base : BusinessSpec State Effect) :
    (applyBusinessMixin (withSealedGuards guards) base).threats = base.threats := by
  induction guards with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Exact authorization characterization of `withSealedGuards`: an effect is
authorized iff it is authorized by `base` and admitted by every guard in the
list. -/
theorem withSealedGuards_authorized_iff {State Effect : Type}
    (guards : List (SealedGuard State Effect)) (base : BusinessSpec State Effect)
    (s : State) (e : Effect) :
    (applyBusinessMixin (withSealedGuards guards) base).protocol.authorized s e ↔
      (base.protocol.authorized s e ∧ ∀ g ∈ guards, g.admits s e) := by
  induction guards with
  | nil =>
      constructor
      · intro hAuth
        exact ⟨hAuth, fun _ hMem => nomatch hMem⟩
      · intro ⟨hAuth, _⟩
        exact hAuth
  | cons g gs ih =>
      constructor
      · intro hAuth
        have hRest := ih.mp hAuth.1
        refine ⟨hRest.1, fun x hMem => ?_⟩
        cases List.mem_cons.mp hMem with
        | inl hEq => exact hEq ▸ hAuth.2
        | inr hTail => exact hRest.2 x hTail
      · intro ⟨hBase, hAll⟩
        refine ⟨ih.mpr ⟨hBase, fun x hx => hAll x (List.mem_cons_of_mem g hx)⟩,
          hAll g (List.mem_cons_self ..)⟩

/-- Semantic guard-stack subsumption: if every guard in `gs2` is implied by the
conjunction of `gs1`, then applying `gs1` refines applying `gs2`. -/
theorem withSealedGuards_refines_of_implies {State Effect : Type}
    (base : BusinessSpec State Effect)
    (gs1 gs2 : List (SealedGuard State Effect))
    (hImp : ∀ s e, (∀ g ∈ gs1, g.admits s e) → (∀ g ∈ gs2, g.admits s e)) :
    BusinessRefines
      (applyBusinessMixin (withSealedGuards gs1) base)
      (applyBusinessMixin (withSealedGuards gs2) base) where
  inv_implies s hInv := by
    rw [withSealedGuards_preserves_inv_field] at hInv ⊢
    exact hInv
  auth_antitone s e hAuth := by
    have ⟨hBase, h1⟩ := (withSealedGuards_authorized_iff gs1 base s e).mp hAuth
    exact (withSealedGuards_authorized_iff gs2 base s e).mpr ⟨hBase, hImp s e h1⟩
  trans_antitone s e s' hTrans := by
    rw [withSealedGuards_preserves_trans_field] at hTrans ⊢
    exact hTrans
  threat_monotone s hThreat := by
    unfold BusinessSpec.anyThreatActive at hThreat ⊢
    rw [withSealedGuards_preserves_threats_field] at hThreat ⊢
    exact hThreat

/-- **Zero-Regression Semantic Guard Refactoring**: two guard stacks with
pointwise logically equivalent conjunctions yield `PolicyEquiv` specifications
(covering predicate fusion, splitting, reordering, and deduplication). -/
theorem withSealedGuards_semantic_equiv {State Effect : Type}
    (base : BusinessSpec State Effect)
    (gs1 gs2 : List (SealedGuard State Effect))
    (hEquiv : ∀ s e, (∀ g ∈ gs1, g.admits s e) ↔ (∀ g ∈ gs2, g.admits s e)) :
    PolicyEquiv
      (applyBusinessMixin (withSealedGuards gs1) base)
      (applyBusinessMixin (withSealedGuards gs2) base) :=
  ⟨withSealedGuards_refines_of_implies base gs1 gs2 (fun s e h => (hEquiv s e).mp h),
   withSealedGuards_refines_of_implies base gs2 gs1 (fun s e h => (hEquiv s e).mpr h)⟩

/-- **Order- and Multiplicity-Independence of Guard Stacks**: any two guard
lists with the same set of members (arbitrary permutations or duplicate
removal) yield `PolicyEquiv` specifications. -/
theorem withSealedGuards_mem_equiv {State Effect : Type}
    (base : BusinessSpec State Effect)
    (gs1 gs2 : List (SealedGuard State Effect))
    (hMem : ∀ g, g ∈ gs1 ↔ g ∈ gs2) :
    PolicyEquiv
      (applyBusinessMixin (withSealedGuards gs1) base)
      (applyBusinessMixin (withSealedGuards gs2) base) :=
  withSealedGuards_semantic_equiv base gs1 gs2 fun _ _ =>
    ⟨fun h g hg => h g ((hMem g).mpr hg), fun h g hg => h g ((hMem g).mp hg)⟩

/-! ## 2. Linear Capability / Resource Lifecycle Law -/

/-- Reusable `SealedGuard` builder enforcing that any effect consuming a key
`k` is admitted only when `active s k ∧ ¬ spent s k`. -/
def capabilityActiveGuard {State Effect Key : Type}
    (name : String)
    (active spent : State → Key → Prop)
    (consumeKey : Effect → Option Key)
    (reason : String := "") : SealedGuard State Effect where
  name := name
  admits := fun s e =>
    match consumeKey e with
    | none => True
    | some k => active s k ∧ ¬ spent s k
  reason := reason

/-- Linear capability lifecycle law over arbitrary key carrier `Key`:
- `disjoint`: no valid state has a key simultaneously `active` and `spent`;
- `spent_monotone`: once `spent`, a key stays `spent` across every step;
- `consume_requires_active`: consuming `k` requires `active s k`;
- `consume_marks_spent`: consuming `k` marks `spent s' k`. -/
structure CapabilityLifecycleLaw {State Effect Key : Type}
    (spec : BusinessSpec State Effect)
    (active spent : State → Key → Prop)
    (consumeKey : Effect → Option Key) : Prop where
  disjoint : ∀ s k, spec.protocol.inv s → ¬ (active s k ∧ spent s k)
  spent_monotone : ∀ s e s' k,
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    spent s k → spent s' k
  consume_requires_active : ∀ s e k,
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    consumeKey e = some k →
    active s k
  consume_marks_spent : ∀ s e s' k,
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    consumeKey e = some k →
    spent s' k

/-- Once `spent s0 k`, `k` remains `spent` at the end of every authorized trace. -/
theorem CapabilityLifecycleLaw.spent_trace {State Effect Key : Type}
    {spec : BusinessSpec State Effect}
    {active spent : State → Key → Prop}
    {consumeKey : Effect → Option Key}
    (hLaw : CapabilityLifecycleLaw spec active spent consumeKey) :
    ∀ {s0 s1 : State} {tr : List Effect} {k : Key},
      spec.protocol.inv s0 →
      spent s0 k →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      spent s1 k
  | _, _, [], _, _, hSpent, .nil _ => hSpent
  | _, _, _ :: _, _, hInv, hSpent, .step hAuth hTrans hRest =>
      hLaw.spent_trace
        (spec.protocol.step_sound _ _ _ hInv hAuth hTrans)
        (hLaw.spent_monotone _ _ _ _ hInv hAuth hTrans hSpent)
        hRest

/-- **Capability Non-Resurrection**: once `spent s0 k`, no reachable state
along any authorized trace can have `active s1 k`. -/
theorem CapabilityLifecycleLaw.non_resurrection {State Effect Key : Type}
    {spec : BusinessSpec State Effect}
    {active spent : State → Key → Prop}
    {consumeKey : Effect → Option Key}
    (hLaw : CapabilityLifecycleLaw spec active spent consumeKey)
    {s0 s1 : State} {tr : List Effect} {k : Key}
    (hInv : spec.protocol.inv s0) (hSpent : spent s0 k)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1) :
    spent s1 k ∧ ¬ active s1 k := by
  have hInv1 := spec.trace_sound hInv hTr
  have hSpent1 := hLaw.spent_trace hInv hSpent hTr
  exact ⟨hSpent1, fun hAct => hLaw.disjoint s1 k hInv1 ⟨hAct, hSpent1⟩⟩

/-- Once `spent s0 k`, no effect anywhere in any authorized trace from `s0`
can consume `k`. -/
theorem CapabilityLifecycleLaw.no_consume_while_spent {State Effect Key : Type}
    {spec : BusinessSpec State Effect}
    {active spent : State → Key → Prop}
    {consumeKey : Effect → Option Key}
    (hLaw : CapabilityLifecycleLaw spec active spent consumeKey) :
    ∀ {s0 s1 : State} {tr : List Effect} {k : Key},
      spec.protocol.inv s0 →
      spent s0 k →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      ∀ e ∈ tr, consumeKey e ≠ some k
  | _, _, [], _, _, _, .nil _, _, hMem => nomatch hMem
  | _, _, x :: rest, k, hInv, hSpent, .step hAuth hTrans hRest, e, hMem => by
      cases List.mem_cons.mp hMem with
      | inl hEq =>
          subst hEq
          intro hCons
          have hAct := hLaw.consume_requires_active _ _ k hInv hAuth hCons
          exact hLaw.disjoint _ k hInv ⟨hAct, hSpent⟩
      | inr hTail =>
          exact hLaw.no_consume_while_spent
            (spec.protocol.step_sound _ _ _ hInv hAuth hTrans)
            (hLaw.spent_monotone _ _ _ k hInv hAuth hTrans hSpent)
            hRest e hTail

/-- **Single-Use / No Double-Consumption Theorem**: if the leading step of any
authorized trace consumes `k`, no effect anywhere in the remaining trace can
ever consume `k` again. -/
theorem CapabilityLifecycleLaw.no_double_consume {State Effect Key : Type}
    {spec : BusinessSpec State Effect}
    {active spent : State → Key → Prop}
    {consumeKey : Effect → Option Key}
    (hLaw : CapabilityLifecycleLaw spec active spent consumeKey)
    {s0 sMid s1 : State} {e0 : Effect} {rest : List Effect} {k : Key}
    (hInv : spec.protocol.inv s0)
    (hAuth : spec.protocol.authorized s0 e0)
    (hTrans : spec.protocol.transition s0 e0 sMid)
    (hCons : consumeKey e0 = some k)
    (hRest : AuthorizedTrace spec.protocol.toEffectSystem sMid rest s1) :
    ∀ e ∈ rest, consumeKey e ≠ some k :=
  hLaw.no_consume_while_spent
    (spec.protocol.step_sound _ _ _ hInv hAuth hTrans)
    (hLaw.consume_marks_spent _ _ _ k hInv hAuth hTrans hCons)
    hRest

/-- O(1) refinement transfer for `CapabilityLifecycleLaw`. -/
theorem Metatheory.BusinessRefines.preserves_capabilityLifecycle
    {State Effect Key : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    {active spent : State → Key → Prop}
    {consumeKey : Effect → Option Key}
    (hParent : CapabilityLifecycleLaw parent active spent consumeKey) :
    CapabilityLifecycleLaw child active spent consumeKey where
  disjoint s k hInv := hParent.disjoint s k (hRef.inv_implies s hInv)
  spent_monotone s e s' k hInv hAuth hTrans hSp :=
    hParent.spent_monotone s e s' k (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hSp
  consume_requires_active s e k hInv hAuth hCons :=
    hParent.consume_requires_active s e k (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) hCons
  consume_marks_spent s e s' k hInv hAuth hTrans hCons :=
    hParent.consume_marks_spent s e s' k (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hCons

/-- Certified runtime monitor preservation of capability non-resurrection. -/
theorem RuntimeMonitor.enforceTrace_preserves_capability_spent
    {State Effect Key : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    {active spent : State → Key → Prop}
    {consumeKey : Effect → Option Key}
    (hLaw : CapabilityLifecycleLaw spec active spent consumeKey)
    (s0 : State) (stream : List Effect) (k : Key)
    (hInv : spec.protocol.inv s0) (hSpent : spent s0 k) :
    spent (m.enforceTrace s0 stream).finalState k ∧
    ¬ active (m.enforceTrace s0 stream).finalState k :=
  hLaw.non_resurrection hInv hSpent (m.enforceTrace_sound_trace s0 stream)

/-! ## 3. Multi-Step History Separation Law -/

/-- Reusable `SealedGuard` builder rejecting any effect with `roleB e = some p`
whenever `recordedA s p` already holds. -/
def historySeparationGuard {State Effect Principal : Type}
    (name : String)
    (roleB : Effect → Option Principal)
    (recordedA : State → Principal → Prop)
    (reason : String := "") : SealedGuard State Effect where
  name := name
  admits := fun s e =>
    match roleB e with
    | none => True
    | some p => ¬ recordedA s p
  reason := reason

/-- Multi-step history separation law over arbitrary `Principal`:
- `recordedA_monotone`: once `p` is recorded in `recordedA`, every authorized
  step preserves `recordedA s' p`;
- `roleA_records`: executing `roleA e = some p` records `recordedA s' p`;
- `roleB_disjoint`: executing `roleB e = some p` requires `¬ recordedA s p`. -/
structure HistorySeparationLaw {State Effect Principal : Type}
    (spec : BusinessSpec State Effect)
    (roleA roleB : Effect → Option Principal)
    (recordedA : State → Principal → Prop) : Prop where
  recordedA_monotone : ∀ s e s' p,
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    recordedA s p → recordedA s' p
  roleA_records : ∀ s e s' p,
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    roleA e = some p → recordedA s' p
  roleB_disjoint : ∀ s e p,
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    roleB e = some p → ¬ recordedA s p

theorem HistorySeparationLaw.recordedA_trace {State Effect Principal : Type}
    {spec : BusinessSpec State Effect}
    {roleA roleB : Effect → Option Principal}
    {recordedA : State → Principal → Prop}
    (hLaw : HistorySeparationLaw spec roleA roleB recordedA) :
    ∀ {s0 s1 : State} {tr : List Effect} {p : Principal},
      spec.protocol.inv s0 →
      recordedA s0 p →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      recordedA s1 p
  | _, _, [], _, _, hRec, .nil _ => hRec
  | _, _, _ :: _, _, hInv, hRec, .step hAuth hTrans hRest =>
      hLaw.recordedA_trace
        (spec.protocol.step_sound _ _ _ hInv hAuth hTrans)
        (hLaw.recordedA_monotone _ _ _ _ hInv hAuth hTrans hRec)
        hRest

/-- Once `recordedA s0 p` holds, no effect anywhere in any subsequent
authorized trace can execute `roleB e = some p`. -/
theorem HistorySeparationLaw.blocks_roleB {State Effect Principal : Type}
    {spec : BusinessSpec State Effect}
    {roleA roleB : Effect → Option Principal}
    {recordedA : State → Principal → Prop}
    (hLaw : HistorySeparationLaw spec roleA roleB recordedA) :
    ∀ {s0 s1 : State} {tr : List Effect} {p : Principal},
      spec.protocol.inv s0 →
      recordedA s0 p →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      ∀ e ∈ tr, roleB e ≠ some p
  | _, _, [], _, _, _, .nil _, _, hMem => nomatch hMem
  | _, _, x :: rest, p, hInv, hRec, .step hAuth hTrans hRest, e, hMem => by
      cases List.mem_cons.mp hMem with
      | inl hEq =>
          subst hEq
          intro hRoleB
          exact hLaw.roleB_disjoint _ _ p hInv hAuth hRoleB hRec
      | inr hTail =>
          exact hLaw.blocks_roleB
            (spec.protocol.step_sound _ _ _ hInv hAuth hTrans)
            (hLaw.recordedA_monotone _ _ _ p hInv hAuth hTrans hRec)
            hRest e hTail

/-- **Multi-Step Separation Theorem**: if an authorized step executes
`roleA e0 = some p`, no later step anywhere in the remaining trace can execute
`roleB e = some p`. -/
theorem HistorySeparationLaw.no_self_pair {State Effect Principal : Type}
    {spec : BusinessSpec State Effect}
    {roleA roleB : Effect → Option Principal}
    {recordedA : State → Principal → Prop}
    (hLaw : HistorySeparationLaw spec roleA roleB recordedA)
    {s0 sMid s1 : State} {e0 : Effect} {rest : List Effect} {p : Principal}
    (hInv : spec.protocol.inv s0)
    (hAuth : spec.protocol.authorized s0 e0)
    (hTrans : spec.protocol.transition s0 e0 sMid)
    (hRoleA : roleA e0 = some p)
    (hRest : AuthorizedTrace spec.protocol.toEffectSystem sMid rest s1) :
    ∀ e ∈ rest, roleB e ≠ some p :=
  hLaw.blocks_roleB
    (spec.protocol.step_sound _ _ _ hInv hAuth hTrans)
    (hLaw.roleA_records _ _ _ p hInv hAuth hTrans hRoleA)
    hRest

/-- O(1) refinement transfer for `HistorySeparationLaw`. -/
theorem Metatheory.BusinessRefines.preserves_historySeparation
    {State Effect Principal : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    {roleA roleB : Effect → Option Principal}
    {recordedA : State → Principal → Prop}
    (hParent : HistorySeparationLaw parent roleA roleB recordedA) :
    HistorySeparationLaw child roleA roleB recordedA where
  recordedA_monotone s e s' p hInv hAuth hTrans hRec :=
    hParent.recordedA_monotone s e s' p (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hRec
  roleA_records s e s' p hInv hAuth hTrans hRoleA :=
    hParent.roleA_records s e s' p (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hRoleA
  roleB_disjoint s e p hInv hAuth hRoleB :=
    hParent.roleB_disjoint s e p (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) hRoleB

/-- Certified runtime monitor preservation of history separation: once
`recordedA s0 p` holds, no accepted event in `enforceTrace` can carry
`roleB e = some p`. -/
theorem RuntimeMonitor.enforceTrace_preserves_historySeparation
    {State Effect Principal : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    {roleA roleB : Effect → Option Principal}
    {recordedA : State → Principal → Prop}
    (hLaw : HistorySeparationLaw spec roleA roleB recordedA)
    (s0 : State) (stream : List Effect) (p : Principal)
    (hInv : spec.protocol.inv s0) (hRec : recordedA s0 p) :
    ∀ e ∈ (m.enforceTrace s0 stream).accepted, roleB e ≠ some p :=
  hLaw.blocks_roleB hInv hRec (m.enforceTrace_sound_trace s0 stream)

/-! ## 4. Windowed / Epoch-Indexed Budget Envelope -/

/-- Reusable `SealedGuard` builder enforcing that any spending effect with
`spendAmount e = some amt` stays within the current window budget
`usedInWindow s + amt ≤ limit` (and `0 ≤ amt`). -/
def windowBudgetGuard {State Effect : Type}
    (name : String)
    (usedInWindow : State → Int)
    (spendAmount : Effect → Option Int)
    (limit : Int)
    (reason : String := "") : SealedGuard State Effect where
  name := name
  admits := fun s e =>
    match spendAmount e with
    | none => True
    | some amt => 0 ≤ amt ∧ usedInWindow s + amt ≤ limit
  reason := reason

/-- Windowed / epoch-indexed budget law:
- `limit_nonneg`: per-window budget ceiling is non-negative;
- `window_monotone`: window index never regresses;
- `used_bounds`: per-window usage stays in `[0, limit]` on every valid state;
- `same_window_delta`: steps within the same window increment `cumulativeUsed`
  by at most the increment in `usedInWindow`;
- `advance_window_delta`: steps advancing to a strictly newer window increment
  `cumulativeUsed` by at most `usedInWindow s'`. -/
structure WindowBudgetLaw {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (window : State → Nat)
    (usedInWindow : State → Int)
    (cumulativeUsed : State → Int)
    (limit : Int) : Prop where
  limit_nonneg : 0 ≤ limit
  window_monotone : ∀ s e s',
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    window s ≤ window s'
  used_bounds : ∀ s,
    spec.protocol.inv s →
    0 ≤ usedInWindow s ∧ usedInWindow s ≤ limit
  same_window_delta : ∀ s e s',
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    window s' = window s →
    cumulativeUsed s' - cumulativeUsed s ≤ usedInWindow s' - usedInWindow s
  advance_window_delta : ∀ s e s',
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    window s < window s' →
    cumulativeUsed s' - cumulativeUsed s ≤ usedInWindow s'

/-- Window index monotonicity lifts immediately to `MonotoneProjection`. -/
theorem WindowBudgetLaw.to_monotoneProjection {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {window : State → Nat} {usedInWindow cumulativeUsed : State → Int} {limit : Int}
    (hLaw : WindowBudgetLaw spec window usedInWindow cumulativeUsed limit) :
    MonotoneProjection spec (fun s => (window s : Int)) := by
  intro s e s' hInv hAuth hTrans
  exact Int.ofNat_le.mpr (hLaw.window_monotone s e s' hInv hAuth hTrans)

private theorem windowBudget_step_potential {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {window : State → Nat} {usedInWindow cumulativeUsed : State → Int} {limit : Int}
    (hLaw : WindowBudgetLaw spec window usedInWindow cumulativeUsed limit)
    (s : State) (e : Effect) (s' : State)
    (hInv : spec.protocol.inv s)
    (hAuth : spec.protocol.authorized s e)
    (hTrans : spec.protocol.transition s e s') :
    cumulativeUsed s' - ((window s' : Int) * limit + usedInWindow s') ≤
      cumulativeUsed s - ((window s : Int) * limit + usedInWindow s) := by
  have hWinLe := hLaw.window_monotone s e s' hInv hAuth hTrans
  have hBounds := hLaw.used_bounds s hInv
  have hLim := hLaw.limit_nonneg
  by_cases hEq : window s' = window s
  · have hSame := hLaw.same_window_delta s e s' hInv hAuth hTrans hEq
    rw [hEq]
    omega
  · have hLt : window s < window s' := Nat.lt_of_le_of_ne hWinLe (Ne.symm hEq)
    have hAdv := hLaw.advance_window_delta s e s' hInv hAuth hTrans hLt
    have hDiffNat : 1 ≤ window s' - window s := by omega
    have hDiffInt : (1 : Int) ≤ (window s' : Int) - (window s : Int) := by omega
    have hMul : limit ≤ ((window s' : Int) - (window s : Int)) * limit := by
      have h1 : 1 * limit ≤ ((window s' : Int) - (window s : Int)) * limit :=
        Int.mul_le_mul_of_nonneg_right hDiffInt hLim
      simpa [Int.one_mul] using h1
    have hExpand :
        ((window s' : Int) - (window s : Int)) * limit =
          (window s' : Int) * limit - (window s : Int) * limit :=
      Int.sub_mul (window s' : Int) (window s : Int) limit
    rw [hExpand] at hMul
    omega

/-- **Potential-Function Unification**: `cumulativeUsed - (window * limit + usedInWindow)`
is a `NonIncreasingPotential` across arbitrary authorized traces. -/
theorem WindowBudgetLaw.to_nonIncreasingPotential {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {window : State → Nat} {usedInWindow cumulativeUsed : State → Int} {limit : Int}
    (hLaw : WindowBudgetLaw spec window usedInWindow cumulativeUsed limit) :
    NonIncreasingPotential spec
      (fun s => cumulativeUsed s - ((window s : Int) * limit + usedInWindow s)) := by
  have hMono : MonotoneProjection spec
      (fun s => - (cumulativeUsed s - ((window s : Int) * limit + usedInWindow s))) := by
    intro s e s' hInv hAuth hTrans
    have hStep := windowBudget_step_potential hLaw s e s' hInv hAuth hTrans
    dsimp only
    omega
  intro s0 tr s1 hInv hTr
  have hLe := monotoneProjection_trace hMono hInv hTr
  dsimp only at hLe ⊢
  omega

/-- **Exact Multi-Window Cumulative Span Bound**: over any authorized trace
from valid `s0` to `s1`, cumulative usage is bounded by
`(window s1 - window s0) * limit + (limit - usedInWindow s0)`. -/
theorem WindowBudgetLaw.span_bound {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {window : State → Nat} {usedInWindow cumulativeUsed : State → Int} {limit : Int}
    (hLaw : WindowBudgetLaw spec window usedInWindow cumulativeUsed limit)
    {s0 s1 : State} {tr : List Effect}
    (hInv : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1) :
    cumulativeUsed s1 - cumulativeUsed s0 ≤
      ((window s1 : Int) - (window s0 : Int)) * limit + (limit - usedInWindow s0) := by
  have hPot := hLaw.to_nonIncreasingPotential s0 tr s1 hInv hTr
  dsimp only at hPot
  have hInv1 := spec.trace_sound hInv hTr
  have hBounds1 := hLaw.used_bounds s1 hInv1
  have hExpand :
      ((window s1 : Int) - (window s0 : Int)) * limit =
        (window s1 : Int) * limit - (window s0 : Int) * limit :=
    Int.sub_mul (window s1 : Int) (window s0 : Int) limit
  rw [hExpand]
  omega

/-- **Single-Window Strict Bound**: any authorized trace remaining within a
single window (`window s1 = window s0`) consumes at most `limit - usedInWindow s0`. -/
theorem WindowBudgetLaw.same_window_bound {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {window : State → Nat} {usedInWindow cumulativeUsed : State → Int} {limit : Int}
    (hLaw : WindowBudgetLaw spec window usedInWindow cumulativeUsed limit)
    {s0 s1 : State} {tr : List Effect}
    (hInv : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1)
    (hSame : window s1 = window s0) :
    cumulativeUsed s1 - cumulativeUsed s0 ≤ limit - usedInWindow s0 := by
  have hSpan := hLaw.span_bound hInv hTr
  rw [hSame] at hSpan
  simpa using hSpan

/-- **Adjacent-Window Rollover Bound**: any authorized trace spanning at most
one window rollover (`window s1 ≤ window s0 + 1`) consumes at most
`2 * limit - usedInWindow s0`. -/
theorem WindowBudgetLaw.adjacent_window_bound {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {window : State → Nat} {usedInWindow cumulativeUsed : State → Int} {limit : Int}
    (hLaw : WindowBudgetLaw spec window usedInWindow cumulativeUsed limit)
    {s0 s1 : State} {tr : List Effect}
    (hInv : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1)
    (hAdj : window s1 ≤ window s0 + 1) :
    cumulativeUsed s1 - cumulativeUsed s0 ≤ 2 * limit - usedInWindow s0 := by
  have hSpan := hLaw.span_bound hInv hTr
  have hLim := hLaw.limit_nonneg
  have hDiff : (window s1 : Int) - (window s0 : Int) ≤ 1 := by omega
  have hMul : ((window s1 : Int) - (window s0 : Int)) * limit ≤ 1 * limit :=
    Int.mul_le_mul_of_nonneg_right hDiff hLim
  rw [Int.one_mul] at hMul
  omega

/-- O(1) refinement transfer for `WindowBudgetLaw`. -/
theorem Metatheory.BusinessRefines.preserves_windowBudget
    {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    {window : State → Nat} {usedInWindow cumulativeUsed : State → Int} {limit : Int}
    (hParent : WindowBudgetLaw parent window usedInWindow cumulativeUsed limit) :
    WindowBudgetLaw child window usedInWindow cumulativeUsed limit where
  limit_nonneg := hParent.limit_nonneg
  window_monotone s e s' hInv hAuth hTrans :=
    hParent.window_monotone s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans)
  used_bounds s hInv := hParent.used_bounds s (hRef.inv_implies s hInv)
  same_window_delta s e s' hInv hAuth hTrans hEq :=
    hParent.same_window_delta s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hEq
  advance_window_delta s e s' hInv hAuth hTrans hLt :=
    hParent.advance_window_delta s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hLt

/-- Certified runtime monitor preservation of the multi-window budget bound. -/
theorem RuntimeMonitor.enforceTrace_preserves_windowBudget
    {State Effect : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    {window : State → Nat} {usedInWindow cumulativeUsed : State → Int} {limit : Int}
    (hLaw : WindowBudgetLaw spec window usedInWindow cumulativeUsed limit)
    (s0 : State) (stream : List Effect)
    (hInv : spec.protocol.inv s0) :
    let s1 := (m.enforceTrace s0 stream).finalState
    cumulativeUsed s1 - cumulativeUsed s0 ≤
      ((window s1 : Int) - (window s0 : Int)) * limit + (limit - usedInWindow s0) :=
  hLaw.span_bound hInv (m.enforceTrace_sound_trace s0 stream)

/-! ## 5. Fair-Step Convergence Under Arbitrary Interleaving -/

/-- Scheduling-aware progress witness over arbitrary interleavings of helpful
(`isHelpful e = true`) and competing neutral (`isHelpful e = false`) steps:
- `goal_stable`: once `isGoal` holds, every authorized step preserves it;
- `neutral_nonincreasing`: neutral steps never increase `rank`;
- `helpful_decreases`: while `¬ isGoal`, every helpful step strictly lowers
  `rank`;
- `zero_implies_goal`: reaching `rank s = 0` implies `isGoal s`. -/
structure FairStepProgress {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (isGoal : State → Prop)
    (isHelpful : Effect → Bool)
    (rank : State → Nat) : Prop where
  goal_stable : ∀ s e s',
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    isGoal s → isGoal s'
  neutral_nonincreasing : ∀ s e s',
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    isHelpful e = false →
    rank s' ≤ rank s
  helpful_decreases : ∀ s e s',
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    ¬ isGoal s →
    isHelpful e = true →
    rank s' < rank s
  zero_implies_goal : ∀ s,
    spec.protocol.inv s → rank s = 0 → isGoal s

theorem FairStepProgress.goal_stable_trace {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {isGoal : State → Prop} {isHelpful : Effect → Bool} {rank : State → Nat}
    (hFair : FairStepProgress spec isGoal isHelpful rank) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      isGoal s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      isGoal s1
  | _, _, [], _, hGoal, .nil _ => hGoal
  | _, _, _ :: _, hInv, hGoal, .step hAuth hTrans hRest =>
      hFair.goal_stable_trace
        (spec.protocol.step_sound _ _ _ hInv hAuth hTrans)
        (hFair.goal_stable _ _ _ hInv hAuth hTrans hGoal)
        hRest

/-- **Constructive Fair-Scheduling Convergence Theorem**: along ANY authorized
trace (with arbitrarily many interleaved neutral steps), once at least `rank s0`
helpful steps have been scheduled, the final state satisfies `isGoal`. -/
theorem FairStepProgress.converges_under_helpful_budget {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {isGoal : State → Prop} [DecidablePred isGoal]
    {isHelpful : Effect → Bool} {rank : State → Nat}
    (hFair : FairStepProgress spec isGoal isHelpful rank) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      rank s0 ≤ (tr.filter isHelpful).length →
      isGoal s1
  | s0, _, [], hInv, .nil _, hBudget =>
      hFair.zero_implies_goal s0 hInv (by simp at hBudget; omega)
  | s0, s1, e :: rest, hInv, .step hAuth hTrans hRest, hBudget =>
      if hGoal0 : isGoal s0 then
        hFair.goal_stable_trace hInv hGoal0
          (AuthorizedTrace.step (S := spec.protocol.toEffectSystem) hAuth hTrans hRest)
      else
        let hInvMid := spec.protocol.step_sound _ _ _ hInv hAuth hTrans
        match hHelp : isHelpful e with
        | true =>
            have hLt := hFair.helpful_decreases _ _ _ hInv hAuth hTrans hGoal0 hHelp
            have hFilt : (List.filter isHelpful (e :: rest)).length =
                (List.filter isHelpful rest).length + 1 := by
              simp only [List.filter_cons, hHelp, ↓reduceIte, List.length_cons]
            have hRem : rank _ ≤ (List.filter isHelpful rest).length := by omega
            hFair.converges_under_helpful_budget hInvMid hRest hRem
        | false =>
            have hLe := hFair.neutral_nonincreasing _ _ _ hInv hAuth hTrans hHelp
            have hFilt : (List.filter isHelpful (e :: rest)).length =
                (List.filter isHelpful rest).length := by
              simp only [List.filter_cons, hHelp, Bool.false_eq_true, ↓reduceIte]
            have hRem : rank _ ≤ (List.filter isHelpful rest).length := by omega
            hFair.converges_under_helpful_budget hInvMid hRest hRem

/-- O(1) refinement transfer for `FairStepProgress`: tightening authorization
never breaks universal fair-step convergence. -/
theorem Metatheory.BusinessRefines.preserves_fairStepProgress
    {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    {isGoal : State → Prop} {isHelpful : Effect → Bool} {rank : State → Nat}
    (hParent : FairStepProgress parent isGoal isHelpful rank) :
    FairStepProgress child isGoal isHelpful rank where
  goal_stable s e s' hInv hAuth hTrans hGoal :=
    hParent.goal_stable s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hGoal
  neutral_nonincreasing s e s' hInv hAuth hTrans hNeutral :=
    hParent.neutral_nonincreasing s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hNeutral
  helpful_decreases s e s' hInv hAuth hTrans hNotGoal hHelp :=
    hParent.helpful_decreases s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans) hNotGoal hHelp
  zero_implies_goal s hInv hZero :=
    hParent.zero_implies_goal s (hRef.inv_implies s hInv) hZero

/-- Certified runtime monitor preservation of fair-step convergence: on any
untrusted stream whose accepted events include at least `rank s0` helpful
steps, `enforceTrace` reaches `isGoal`. -/
theorem RuntimeMonitor.enforceTrace_preserves_fairStepProgress
    {State Effect : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    {isGoal : State → Prop} [DecidablePred isGoal]
    {isHelpful : Effect → Bool} {rank : State → Nat}
    (hFair : FairStepProgress spec isGoal isHelpful rank)
    (s0 : State) (stream : List Effect)
    (hInv : spec.protocol.inv s0)
    (hBudget : rank s0 ≤ ((m.enforceTrace s0 stream).accepted.filter isHelpful).length) :
    isGoal (m.enforceTrace s0 stream).finalState :=
  hFair.converges_under_helpful_budget hInv (m.enforceTrace_sound_trace s0 stream) hBudget

end LeanPoo.Business
