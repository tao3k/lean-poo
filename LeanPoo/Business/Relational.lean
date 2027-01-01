import LeanPoo.Business.Monitor

/-!
  Heterogeneous Stuttering Simulation, 2-Trace Relational Non-Interference,
  Monotone Progression & Constructive Well-Founded Progress
  (`LeanPoo.Business.Relational`).

  Provides four orthogonal, domain-general algebraic layers over
  `BusinessSpec State Effect` strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, zero SMT in the TCB):

  1. **Heterogeneous Stuttering Simulation (`SimulationRefines`)**:
     Relates concrete and abstract specifications over distinct `(Sc, Ec)` and
     `(Sa, Ea)` types via an abstraction map `absState : Sc → Sa` and partial
     effect projection `absEffect : Ec → Option Ea` (`none` = silent internal
     stuttering step). Forms a composable category (`refl`, `trans`,
     `ofBusinessRefines`) that lifts concrete traces (`trace_simulation`) and
     transfers abstract invariants, `TracePotentialBound`s, and arbitrary
     `TwoTraceProperty` hyperproperties down to concrete implementations.
  2. **2-Trace Relational Non-Interference & Local Unwinding
     (`StepNonInterference`, `RelationalNonInterference`,
     `AuthIndistinguishable`)**:
     Proves that local per-step unwinding conditions imply global 2-trace
     observational equivalence across arbitrary interleaved traces
     (`step_to_trace_nonInterference`), transfers in O(1) across
     `BusinessRefines`, and holds under certified `RuntimeMonitor.enforceTrace`.
  3. **Monotone Temporal Progression (`MonotoneProjection`)**:
     Certifies non-regressing state projections along arbitrary traces,
     transferring across `BusinessRefines` and `RuntimeMonitor.enforceTrace`.
  4. **Constructive Well-Founded Progress (`WellFoundedProgress`)**:
     Certifies bounded-step reachability of a goal predicate from every valid
     state via a decreasing `Nat` ranking measure (`terminates`), constructively
     ruling out deadlocks and unrecoverable states.
-/

namespace LeanPoo.Business

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Business.Metatheory

/-! ## 1. Heterogeneous Stuttering Simulation Refinement -/

/-- Forward stuttering simulation from a concrete specification `specConc` over
`(Sc, Ec)` to an abstract specification `specAbs` over `(Sa, Ea)`:
- `inv_maps`: concrete valid states project to abstract valid states;
- `step_simulates`: every authorized concrete step from a valid state either
  stutters silently (`absEffect e = none`, preserving `absState`) or simulates
  an authorized abstract step (`absEffect e = some ea`). -/
structure SimulationRefines {Sc Ec Sa Ea : Type}
    (specConc : BusinessSpec Sc Ec) (specAbs : BusinessSpec Sa Ea)
    (absState : Sc → Sa) (absEffect : Ec → Option Ea) : Prop where
  inv_maps : ∀ s, specConc.protocol.inv s → specAbs.protocol.inv (absState s)
  step_simulates : ∀ s e s',
    specConc.protocol.inv s →
    specConc.protocol.authorized s e →
    specConc.protocol.transition s e s' →
    match absEffect e with
    | none => absState s' = absState s
    | some ea =>
        specAbs.protocol.authorized (absState s) ea ∧
        specAbs.protocol.transition (absState s) ea (absState s')

theorem SimulationRefines.refl {S E : Type} (spec : BusinessSpec S E) :
    SimulationRefines spec spec id some where
  inv_maps _ h := h
  step_simulates _ _ _ _ hAuth hTrans := ⟨hAuth, hTrans⟩

theorem SimulationRefines.trans {S1 E1 S2 E2 S3 E3 : Type}
    {spec1 : BusinessSpec S1 E1} {spec2 : BusinessSpec S2 E2} {spec3 : BusinessSpec S3 E3}
    {f1 : S1 → S2} {g1 : E1 → Option E2}
    {f2 : S2 → S3} {g2 : E2 → Option E3}
    (h12 : SimulationRefines spec1 spec2 f1 g1)
    (h23 : SimulationRefines spec2 spec3 f2 g2) :
    SimulationRefines spec1 spec3 (fun s => f2 (f1 s)) (fun e => (g1 e).bind g2) where
  inv_maps s hInv := h23.inv_maps (f1 s) (h12.inv_maps s hInv)
  step_simulates s e s' hInv hAuth hTrans := by
    have hStep1 := h12.step_simulates s e s' hInv hAuth hTrans
    cases hG1 : g1 e with
    | none =>
        simp only [Option.bind_none]
        rw [hG1] at hStep1
        exact congrArg f2 hStep1
    | some e2 =>
        simp only [Option.bind_some]
        rw [hG1] at hStep1
        have hInv2 := h12.inv_maps s hInv
        exact h23.step_simulates (f1 s) e2 (f1 s') hInv2 hStep1.1 hStep1.2

/-- Homogeneous `BusinessRefines` embeds directly into `SimulationRefines`
with identity state map and `some` effect map. -/
theorem SimulationRefines.ofBusinessRefines {S E : Type}
    {child parent : BusinessSpec S E}
    (hRef : BusinessRefines child parent) :
    SimulationRefines child parent id some where
  inv_maps s hInv := hRef.inv_implies s hInv
  step_simulates s e s' _ hAuth hTrans :=
    ⟨hRef.auth_antitone s e hAuth, hRef.trans_antitone s e s' hTrans⟩

/-- **Stuttering Trace Simulation Theorem**: every concrete `AuthorizedTrace`
starting from a valid concrete state projects via `absState` and
`List.filterMap absEffect` to a valid abstract `AuthorizedTrace`. -/
theorem SimulationRefines.trace_simulation {Sc Ec Sa Ea : Type}
    {specConc : BusinessSpec Sc Ec} {specAbs : BusinessSpec Sa Ea}
    {absState : Sc → Sa} {absEffect : Ec → Option Ea}
    (hSim : SimulationRefines specConc specAbs absState absEffect) :
    ∀ {s0 s1 : Sc} {tr : List Ec},
      specConc.protocol.inv s0 →
      AuthorizedTrace specConc.protocol.toEffectSystem s0 tr s1 →
      AuthorizedTrace specAbs.protocol.toEffectSystem
        (absState s0) (tr.filterMap absEffect) (absState s1)
  | s0, _, [], _, .nil _ =>
      AuthorizedTrace.nil (S := specAbs.protocol.toEffectSystem) (absState s0)
  | s0, s1, e :: tail, hInv, .step hAuth hTrans hRest => by
      have hMidInv := specConc.protocol.step_sound _ _ _ hInv hAuth hTrans
      have hStep := hSim.step_simulates _ _ _ hInv hAuth hTrans
      have hTail := hSim.trace_simulation hMidInv hRest
      cases hEff : absEffect e with
      | none =>
          have hList : List.filterMap absEffect (e :: tail) = List.filterMap absEffect tail := by
            rw [List.filterMap_cons, hEff]
          rw [hEff] at hStep
          rw [hStep] at hTail
          exact Eq.mpr
            (congrArg (fun l => AuthorizedTrace specAbs.protocol.toEffectSystem
              (absState s0) l (absState s1)) hList)
            hTail
      | some ea =>
          have hList : List.filterMap absEffect (e :: tail) = ea :: List.filterMap absEffect tail := by
            rw [List.filterMap_cons, hEff]
          rw [hEff] at hStep
          exact Eq.mpr
            (congrArg (fun l => AuthorizedTrace specAbs.protocol.toEffectSystem
              (absState s0) l (absState s1)) hList)
            (AuthorizedTrace.step (S := specAbs.protocol.toEffectSystem) hStep.1 hStep.2 hTail)

/-- Abstract invariants hold on the projected state after every concrete trace
starting from a valid concrete state. -/
theorem SimulationRefines.transfers_inv {Sc Ec Sa Ea : Type}
    {specConc : BusinessSpec Sc Ec} {specAbs : BusinessSpec Sa Ea}
    {absState : Sc → Sa} {absEffect : Ec → Option Ea}
    (hSim : SimulationRefines specConc specAbs absState absEffect)
    {s0 s1 : Sc} {tr : List Ec}
    (hInit : specConc.protocol.inv s0)
    (hTr : AuthorizedTrace specConc.protocol.toEffectSystem s0 tr s1) :
    specAbs.protocol.inv (absState s1) :=
  specAbs.trace_sound (hSim.inv_maps s0 hInit) (hSim.trace_simulation hInit hTr)

/-- **Heterogeneous Potential-Bound Transfer**: any `TracePotentialBound` proved
on `specAbs` transfers directly to `potential ∘ absState` over `specConc`. -/
theorem SimulationRefines.transfers_tracePotentialBound {Sc Ec Sa Ea : Type}
    {specConc : BusinessSpec Sc Ec} {specAbs : BusinessSpec Sa Ea}
    {absState : Sc → Sa} {absEffect : Ec → Option Ea}
    (hSim : SimulationRefines specConc specAbs absState absEffect)
    (potential : Sa → Int) (maxGain : Int)
    (hBound : TracePotentialBound specAbs potential maxGain) :
    TracePotentialBound specConc (fun s => potential (absState s)) maxGain := by
  intro s0 tr s1 hInv hTr
  exact hBound (absState s0) (tr.filterMap absEffect) (absState s1)
    (hSim.inv_maps s0 hInv) (hSim.trace_simulation hInv hTr)

/-- **Heterogeneous 2-Trace Hyperproperty Transfer**: any relational 2-trace
property proved on `specAbs` transfers directly to concrete traces of `specConc`
under `(absState, List.filterMap absEffect)`. -/
theorem SimulationRefines.transfers_twoTrace_property {Sc Ec Sa Ea : Type}
    {specConc : BusinessSpec Sc Ec} {specAbs : BusinessSpec Sa Ea}
    {absState : Sc → Sa} {absEffect : Ec → Option Ea}
    (hSim : SimulationRefines specConc specAbs absState absEffect)
    (R : TwoTraceProperty Sa Ea)
    (hAbs : ∀ a0 trA a1 b0 trB b1,
      AuthorizedTrace specAbs.protocol.toEffectSystem a0 trA a1 →
      AuthorizedTrace specAbs.protocol.toEffectSystem b0 trB b1 →
      R a0 trA a1 b0 trB b1)
    {a0 a1 b0 b1 : Sc} {trA trB : List Ec}
    (hInvA : specConc.protocol.inv a0)
    (hInvB : specConc.protocol.inv b0)
    (hA : AuthorizedTrace specConc.protocol.toEffectSystem a0 trA a1)
    (hB : AuthorizedTrace specConc.protocol.toEffectSystem b0 trB b1) :
    R (absState a0) (trA.filterMap absEffect) (absState a1)
      (absState b0) (trB.filterMap absEffect) (absState b1) :=
  hAbs _ _ _ _ _ _ (hSim.trace_simulation hInvA hA) (hSim.trace_simulation hInvB hB)

/-! ## 2. 2-Trace Relational Non-Interference & Local Unwinding -/

/-- Local per-step unwinding conditions for observational non-interference
relative to an observation projection `obs : State → Obs` and effect visibility
classifier `isPublic : Effect → Bool`:
- `private_preserves_obs`: non-public authorized steps leave `obs` unchanged;
- `public_step_respects_obs`: public authorized steps map `obs`-equivalent valid
  states to `obs`-equivalent post-states. -/
structure StepNonInterference {State Effect Obs : Type}
    (spec : BusinessSpec State Effect)
    (obs : State → Obs) (isPublic : Effect → Bool) : Prop where
  private_preserves_obs : ∀ s e s',
    spec.protocol.inv s →
    isPublic e = false →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    obs s' = obs s
  public_step_respects_obs : ∀ s1 s2 e s1' s2',
    spec.protocol.inv s1 →
    spec.protocol.inv s2 →
    obs s1 = obs s2 →
    isPublic e = true →
    spec.protocol.authorized s1 e →
    spec.protocol.transition s1 e s1' →
    spec.protocol.authorized s2 e →
    spec.protocol.transition s2 e s2' →
    obs s1' = obs s2'

/-- Global 2-trace relational non-interference: any two authorized traces
starting from valid `obs`-equivalent states whose public effect subsequences
coincide terminate in `obs`-equivalent final states. -/
def RelationalNonInterference {State Effect Obs : Type}
    (spec : BusinessSpec State Effect)
    (obs : State → Obs) (isPublic : Effect → Bool) : Prop :=
  ∀ a0 trA a1 b0 trB b1,
    spec.protocol.inv a0 →
    spec.protocol.inv b0 →
    obs a0 = obs b0 →
    trA.filter isPublic = trB.filter isPublic →
    AuthorizedTrace spec.protocol.toEffectSystem a0 trA a1 →
    AuthorizedTrace spec.protocol.toEffectSystem b0 trB b1 →
    obs a1 = obs b1

/-- Authorization-oracle indistinguishability: public effects receive identical
authorization decisions across `obs`-equivalent valid states, preventing
covert leakage via differential rejection responses. -/
def AuthIndistinguishable {State Effect Obs : Type}
    (spec : BusinessSpec State Effect)
    (obs : State → Obs) (isPublic : Effect → Bool) : Prop :=
  ∀ s1 s2 e,
    spec.protocol.inv s1 →
    spec.protocol.inv s2 →
    obs s1 = obs s2 →
    isPublic e = true →
    (spec.protocol.authorized s1 e ↔ spec.protocol.authorized s2 e)

private theorem step_to_trace_nonInterference_aux {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {obs : State → Obs} {isPublic : Effect → Bool}
    (hStep : StepNonInterference spec obs isPublic) :
    ∀ (trA trB : List Effect) {a0 a1 b0 b1 : State},
      spec.protocol.inv a0 →
      spec.protocol.inv b0 →
      obs a0 = obs b0 →
      trA.filter isPublic = trB.filter isPublic →
      AuthorizedTrace spec.protocol.toEffectSystem a0 trA a1 →
      AuthorizedTrace spec.protocol.toEffectSystem b0 trB b1 →
      obs a1 = obs b1
  | [], [], _, _, _, _, _, _, hObs, _, .nil _, .nil _ => hObs
  | [], eB :: restB, _, _, _, _, hInvA, hInvB, hObs, hFilt, hTrA,
      .step hAuthB hTransB hRestB => by
      cases hPubB : isPublic eB with
      | true =>
          simp only [List.filter_cons, hPubB, ↓reduceIte, List.filter_nil] at hFilt
          cases hFilt
      | false =>
          simp only [List.filter_cons, hPubB, Bool.false_eq_true, ↓reduceIte] at hFilt
          have hObsMid := hStep.private_preserves_obs _ _ _ hInvB hPubB hAuthB hTransB
          have hInvMid := spec.protocol.step_sound _ _ _ hInvB hAuthB hTransB
          exact step_to_trace_nonInterference_aux hStep [] restB
            hInvA hInvMid (hObs.trans hObsMid.symm) hFilt hTrA hRestB
  | eA :: restA, [], _, _, _, _, hInvA, hInvB, hObs, hFilt,
      .step hAuthA hTransA hRestA, hTrB => by
      cases hPubA : isPublic eA with
      | true =>
          simp only [List.filter_cons, hPubA, ↓reduceIte, List.filter_nil] at hFilt
          cases hFilt
      | false =>
          simp only [List.filter_cons, hPubA, Bool.false_eq_true, ↓reduceIte] at hFilt
          have hObsMid := hStep.private_preserves_obs _ _ _ hInvA hPubA hAuthA hTransA
          have hInvMid := spec.protocol.step_sound _ _ _ hInvA hAuthA hTransA
          exact step_to_trace_nonInterference_aux hStep restA []
            hInvMid hInvB (hObsMid.trans hObs) hFilt hRestA hTrB
  | eA :: restA, eB :: restB, _, _, _, _, hInvA, hInvB, hObs, hFilt,
      .step hAuthA hTransA hRestA, .step hAuthB hTransB hRestB => by
      cases hPubA : isPublic eA with
      | false =>
          simp [hPubA] at hFilt
          have hObsMid := hStep.private_preserves_obs _ _ _ hInvA hPubA hAuthA hTransA
          have hInvMid := spec.protocol.step_sound _ _ _ hInvA hAuthA hTransA
          exact step_to_trace_nonInterference_aux hStep restA (eB :: restB)
            hInvMid hInvB (hObsMid.trans hObs) hFilt hRestA
            (AuthorizedTrace.step (S := spec.protocol.toEffectSystem) hAuthB hTransB hRestB)
      | true =>
          cases hPubB : isPublic eB with
          | false =>
              simp [hPubA, hPubB] at hFilt
              have hObsMidB := hStep.private_preserves_obs _ _ _ hInvB hPubB hAuthB hTransB
              have hInvMidB := spec.protocol.step_sound _ _ _ hInvB hAuthB hTransB
              have hFilt' : (eA :: restA).filter isPublic = restB.filter isPublic := by
                simp [hPubA, hFilt]
              exact step_to_trace_nonInterference_aux hStep (eA :: restA) restB
                hInvA hInvMidB (hObs.trans hObsMidB.symm) hFilt'
                (AuthorizedTrace.step (S := spec.protocol.toEffectSystem) hAuthA hTransA hRestA)
                hRestB
          | true =>
              simp [hPubA, hPubB] at hFilt
              rcases hFilt with ⟨hEqEff, hFiltRest⟩
              subst hEqEff
              have hObsMid := hStep.public_step_respects_obs _ _ _ _ _
                hInvA hInvB hObs hPubA hAuthA hTransA hAuthB hTransB
              have hInvMidA := spec.protocol.step_sound _ _ _ hInvA hAuthA hTransA
              have hInvMidB := spec.protocol.step_sound _ _ _ hInvB hAuthB hTransB
              exact step_to_trace_nonInterference_aux hStep restA restB
                hInvMidA hInvMidB hObsMid hFiltRest hRestA hRestB
termination_by trA trB => trA.length + trB.length

/-- **Kernel Unwinding Theorem**: local `StepNonInterference` implies global
2-trace `RelationalNonInterference` across arbitrary trace lengths and private
step interleavings. -/
theorem step_to_trace_nonInterference {State Effect Obs : Type}
    {spec : BusinessSpec State Effect}
    {obs : State → Obs} {isPublic : Effect → Bool}
    (hStep : StepNonInterference spec obs isPublic) :
    RelationalNonInterference spec obs isPublic :=
  fun _ trA _ _ trB _ hInvA hInvB hObs hFilt hTrA hTrB =>
    step_to_trace_nonInterference_aux hStep trA trB hInvA hInvB hObs hFilt hTrA hTrB

/-- **O(1) Refinement Transfer of Relational Non-Interference**: any 2-trace
non-interference guarantee proved on `parent` transfers automatically to every
refined `child` without re-proving base transitions. -/
theorem Metatheory.BusinessRefines.preserves_relationalNonInterference
    {State Effect Obs : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    (obs : State → Obs) (isPublic : Effect → Bool)
    (hParent : RelationalNonInterference parent obs isPublic) :
    RelationalNonInterference child obs isPublic := by
  intro a0 trA a1 b0 trB b1 hInvA hInvB hObs hFilt hTrA hTrB
  exact hParent a0 trA a1 b0 trB b1
    (hRef.inv_implies a0 hInvA) (hRef.inv_implies b0 hInvB) hObs hFilt
    (hRef.trace_inclusion hTrA) (hRef.trace_inclusion hTrB)

/-- **Monitored Runtime Relational Non-Interference**: if `spec` satisfies
`RelationalNonInterference`, then executing `m.enforceTrace` from two valid
`obs`-equivalent initial states on any two untrusted streams whose accepted
public subsequences agree yields `obs`-equivalent final states. -/
theorem RuntimeMonitor.enforceTrace_preserves_relationalNonInterference
    {State Effect Obs : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    (obs : State → Obs) (isPublic : Effect → Bool)
    (hNI : RelationalNonInterference spec obs isPublic)
    (a0 b0 : State) (streamA streamB : List Effect)
    (hInvA : spec.protocol.inv a0) (hInvB : spec.protocol.inv b0)
    (hObs : obs a0 = obs b0)
    (hPub : (m.enforceTrace a0 streamA).accepted.filter isPublic =
            (m.enforceTrace b0 streamB).accepted.filter isPublic) :
    obs (m.enforceTrace a0 streamA).finalState =
      obs (m.enforceTrace b0 streamB).finalState :=
  hNI a0 _ _ b0 _ _ hInvA hInvB hObs hPub
    (m.enforceTrace_sound_trace a0 streamA)
    (m.enforceTrace_sound_trace b0 streamB)

/-! ## 3. Monotone Temporal Progression & Constructive Well-Founded Progress -/

/-- Monotone state projection: every authorized step from a valid state
satisfies `proj s ≤ proj s'`. Captures non-regressing epochs, logical clocks,
sequence numbers, and cumulative resource counters. -/
def MonotoneProjection {State Effect : Type}
    (spec : BusinessSpec State Effect) (proj : State → Int) : Prop :=
  ∀ s e s',
    spec.protocol.inv s →
    spec.protocol.authorized s e →
    spec.protocol.transition s e s' →
    proj s ≤ proj s'

/-- Trace lifting of `MonotoneProjection`: along any `AuthorizedTrace` starting
from a valid state, `proj` never regresses (`proj s0 ≤ proj s1`). -/
theorem monotoneProjection_trace {State Effect : Type}
    {spec : BusinessSpec State Effect} {proj : State → Int}
    (hMono : MonotoneProjection spec proj) :
    ∀ {s0 s1 : State} {tr : List Effect},
      spec.protocol.inv s0 →
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
      proj s0 ≤ proj s1
  | _, _, _, _, .nil _ => Int.le_refl _
  | _, _, _, hInv, .step hAuth hTrans hRest =>
      Int.le_trans (hMono _ _ _ hInv hAuth hTrans)
        (monotoneProjection_trace hMono (spec.protocol.step_sound _ _ _ hInv hAuth hTrans) hRest)

/-- O(1) refinement transfer of `MonotoneProjection`. -/
theorem Metatheory.BusinessRefines.preserves_monotoneProjection
    {State Effect : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    (proj : State → Int)
    (hParent : MonotoneProjection parent proj) :
    MonotoneProjection child proj :=
  fun s e s' hInv hAuth hTrans =>
    hParent s e s' (hRef.inv_implies s hInv)
      (hRef.auth_antitone s e hAuth) (hRef.trans_antitone s e s' hTrans)

/-- Monitored runtime execution preserves every `MonotoneProjection`. -/
theorem RuntimeMonitor.enforceTrace_preserves_monotoneProjection
    {State Effect : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec) (proj : State → Int)
    (hMono : MonotoneProjection spec proj)
    (s0 : State) (stream : List Effect)
    (hInit : spec.protocol.inv s0) :
    proj s0 ≤ proj (m.enforceTrace s0 stream).finalState :=
  monotoneProjection_trace hMono hInit (m.enforceTrace_sound_trace s0 stream)

/-- Well-founded progress witness: every valid state that has not yet reached
`isGoal` admits at least one authorized step strictly decreasing `rank`. -/
structure WellFoundedProgress {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (isGoal : State → Prop) (rank : State → Nat) : Prop where
  progress : ∀ s,
    spec.protocol.inv s →
    ¬ isGoal s →
    ∃ e s',
      spec.protocol.authorized s e ∧
      spec.protocol.transition s e s' ∧
      rank s' < rank s

private theorem wellFoundedProgress_terminates_aux {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {isGoal : State → Prop} [DecidablePred isGoal] {rank : State → Nat}
    (hProg : WellFoundedProgress spec isGoal rank) :
    ∀ (bound : Nat) (s : State),
      spec.protocol.inv s →
      rank s ≤ bound →
      ∃ tr sGoal,
        tr.length ≤ rank s ∧
        AuthorizedTrace spec.protocol.toEffectSystem s tr sGoal ∧
        isGoal sGoal
  | 0, s, hInv, hLe =>
      if hGoal : isGoal s then
        ⟨[], s, Nat.zero_le _, AuthorizedTrace.nil (S := spec.protocol.toEffectSystem) s, hGoal⟩
      else by
        rcases hProg.progress s hInv hGoal with ⟨_, _, _, _, hLt⟩
        omega
  | n + 1, s, hInv, hLe =>
      if hGoal : isGoal s then
        ⟨[], s, Nat.zero_le _, AuthorizedTrace.nil (S := spec.protocol.toEffectSystem) s, hGoal⟩
      else by
        rcases hProg.progress s hInv hGoal with ⟨e, s', hAuth, hTrans, hLt⟩
        have hInv' := spec.protocol.step_sound _ _ _ hInv hAuth hTrans
        have hLe' : rank s' ≤ n := by omega
        rcases wellFoundedProgress_terminates_aux hProg n s' hInv' hLe' with
          ⟨tr', sGoal, hLen', hTr', hGoal'⟩
        refine ⟨e :: tr', sGoal, ?_,
          AuthorizedTrace.step (S := spec.protocol.toEffectSystem) hAuth hTrans hTr', hGoal'⟩
        change tr'.length + 1 ≤ rank s
        omega

/-- **Constructive Bounded-Step Liveness / Deadlock-Freedom Theorem**: under a
`WellFoundedProgress` witness, every valid initial state `s0` reaches a goal
state satisfying `isGoal` in at most `rank s0` authorized steps. -/
theorem WellFoundedProgress.terminates {State Effect : Type}
    {spec : BusinessSpec State Effect}
    {isGoal : State → Prop} [DecidablePred isGoal] {rank : State → Nat}
    (hProg : WellFoundedProgress spec isGoal rank)
    (s0 : State) (hInit : spec.protocol.inv s0) :
    ∃ tr sGoal,
      tr.length ≤ rank s0 ∧
      AuthorizedTrace spec.protocol.toEffectSystem s0 tr sGoal ∧
      isGoal sGoal :=
  wellFoundedProgress_terminates_aux hProg (rank s0) s0 hInit (Nat.le_refl _)

end LeanPoo.Business
