import LeanPoo.Business.Composition

/-!
  Certified Executable Enforcement Monitors & Trace Validation
  (`LeanPoo.Business.Monitor`).

  Bridges declarative `Prop`-level `BusinessSpec State Effect` specifications
  to executable `Bool`/`Option State` runtime enforcement and concrete trace
  validation inside the Lean 4 kernel (`0 sorryAx`, `0 native_decide`, zero
  SMT in the TCB):

  - `RuntimeMonitor`: executable authorization decision procedure (`decideAuth`)
    and step evaluator (`applyStep`) accompanied by kernel soundness proofs
    into `spec.protocol.authorized` and `spec.protocol.transition`.
  - `enforceTrace`: suppression-style runtime monitor filtering arbitrary
    untrusted input streams `List Effect`, guaranteed by the kernel to preserve
    `spec.protocol.inv`, every `TracePotentialBound`, and every
    `SliceNonInterference` law.
  - `validateTrace`: executable validator checking concrete logged execution
    traces `List (Effect × State)` against `RuntimeMonitor`, proved sound into
    `AuthorizedTrace` and `spec.protocol.inv`.
  - Algebraic lifting combinators (`refineGuard`, `refineObservation`,
    `refineForbid`, `product`) composing executable monitors monotonically
    alongside `business_refine` and `BusinessSpec.product`.
-/

namespace LeanPoo.Business

open LeanPoo.Proof
open LeanPoo.Functional.Transformation

/-! ## 1. Certified Executable Monitor Record -/

/-- Certified executable runtime monitor for a `BusinessSpec`:
- `decideAuth s e = true` implies `spec.protocol.authorized s e`;
- when authorized, `applyStep s e = some s'` implies
  `spec.protocol.transition s e s'`. -/
structure RuntimeMonitor {State Effect : Type} (spec : BusinessSpec State Effect) where
  decideAuth : State → Effect → Bool
  applyStep : State → Effect → Option State
  sound_auth : ∀ s e, decideAuth s e = true → spec.protocol.authorized s e
  sound_step : ∀ s e s',
    decideAuth s e = true → applyStep s e = some s' → spec.protocol.transition s e s'

/-- Single monitored transition: evaluates `decideAuth` before invoking
`applyStep`. Returns `none` whenever the effect is unauthorized or rejected. -/
def RuntimeMonitor.step {State Effect : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec) (s : State) (e : Effect) : Option State :=
  if m.decideAuth s e then m.applyStep s e else none

theorem RuntimeMonitor.step_sound {State Effect : Type}
    {spec : BusinessSpec State Effect} (m : RuntimeMonitor spec)
    {s s' : State} {e : Effect}
    (hStep : m.step s e = some s') :
    spec.protocol.authorized s e ∧ spec.protocol.transition s e s' := by
  unfold RuntimeMonitor.step at hStep
  cases hAuth : m.decideAuth s e with
  | false =>
      rw [hAuth] at hStep
      cases hStep
  | true =>
      rw [hAuth] at hStep
      exact ⟨m.sound_auth s e hAuth, m.sound_step s e s' hAuth hStep⟩

/-! ## 2. Suppression Enforcement Over Untrusted Event Streams -/

/-- Result of running a suppression monitor over an untrusted `List Effect`. -/
structure MonitorTraceResult (State Effect : Type) where
  finalState : State
  accepted : List Effect
  rejected : List Effect
  deriving DecidableEq, Repr

/-- Execute a suppression monitor over an arbitrary untrusted event stream:
every authorized executable step updates the state and is recorded in
`accepted`; every unauthorized or failed step leaves state unchanged and is
recorded in `rejected`. -/
def RuntimeMonitor.enforceTrace {State Effect : Type}
    {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec) (s0 : State) :
    List Effect → MonitorTraceResult State Effect
  | [] => { finalState := s0, accepted := [], rejected := [] }
  | e :: rest =>
      match m.step s0 e with
      | some s1 =>
          let r := m.enforceTrace s1 rest
          { finalState := r.finalState
            accepted := e :: r.accepted
            rejected := r.rejected }
      | none =>
          let r := m.enforceTrace s0 rest
          { finalState := r.finalState
            accepted := r.accepted
            rejected := e :: r.rejected }

/-- **Enforcement Trace Soundness**: the accepted subsequence produced by
`enforceTrace` on ANY untrusted stream forms a kernel-valid `AuthorizedTrace`
from `s0` to `finalState`. -/
theorem RuntimeMonitor.enforceTrace_sound_trace {State Effect : Type}
    {spec : BusinessSpec State Effect} (m : RuntimeMonitor spec) :
    ∀ (s0 : State) (stream : List Effect),
      let r := m.enforceTrace s0 stream
      AuthorizedTrace spec.protocol.toEffectSystem s0 r.accepted r.finalState
  | s0, [] => AuthorizedTrace.nil (S := spec.protocol.toEffectSystem) s0
  | s0, e :: rest => by
      dsimp only [RuntimeMonitor.enforceTrace]
      cases hStep : m.step s0 e with
      | none =>
          exact m.enforceTrace_sound_trace s0 rest
      | some s1 =>
          have ⟨hAuth, hTrans⟩ := m.step_sound hStep
          exact AuthorizedTrace.step (S := spec.protocol.toEffectSystem)
            hAuth hTrans (m.enforceTrace_sound_trace s1 rest)

/-- Every event accepted by `enforceTrace` comes from the input stream. -/
theorem RuntimeMonitor.enforceTrace_accepted_mem {State Effect : Type}
    {spec : BusinessSpec State Effect} (m : RuntimeMonitor spec) :
    ∀ (s0 : State) (stream : List Effect) (e : Effect),
      e ∈ (m.enforceTrace s0 stream).accepted → e ∈ stream
  | _, [], _, hMem => nomatch hMem
  | s0, x :: rest, e, hMem => by
      dsimp only [RuntimeMonitor.enforceTrace] at hMem
      cases hStep : m.step s0 x with
      | none =>
          rw [hStep] at hMem
          exact List.mem_cons_of_mem x (m.enforceTrace_accepted_mem s0 rest e hMem)
      | some s1 =>
          rw [hStep] at hMem
          cases List.mem_cons.mp hMem with
          | inl hEq => exact hEq ▸ List.mem_cons_self ..
          | inr hTail =>
              exact List.mem_cons_of_mem x (m.enforceTrace_accepted_mem s1 rest e hTail)

/-- **Runtime Safety Preservation**: starting from any valid state `s0`,
running `enforceTrace` on ANY untrusted adversarial stream preserves
`spec.protocol.inv`. -/
theorem RuntimeMonitor.enforceTrace_preserves_inv {State Effect : Type}
    {spec : BusinessSpec State Effect} (m : RuntimeMonitor spec)
    (s0 : State) (stream : List Effect)
    (hInit : spec.protocol.inv s0) :
    spec.protocol.inv (m.enforceTrace s0 stream).finalState :=
  spec.trace_sound hInit (m.enforceTrace_sound_trace s0 stream)

/-- **Runtime Potential Bound Preservation**: every `TracePotentialBound`
proved on `spec` holds unconditionally on the state produced by `enforceTrace`
over ANY untrusted stream. -/
theorem RuntimeMonitor.enforceTrace_preserves_tracePotentialBound
    {State Effect : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    (potential : State → Int) (maxGain : Int)
    (hBound : TracePotentialBound spec potential maxGain)
    (s0 : State) (stream : List Effect)
    (hInit : spec.protocol.inv s0) :
    potential (m.enforceTrace s0 stream).finalState ≤ potential s0 + maxGain :=
  hBound s0 _ _ hInit (m.enforceTrace_sound_trace s0 stream)

/-- **Runtime Non-Interference Preservation**: if `spec` satisfies
`SliceNonInterference` for `project` and `disjoint`, then any untrusted stream
of `disjoint` events leaves `project` invariant after `enforceTrace`. -/
theorem RuntimeMonitor.enforceTrace_preserves_nonInterference
    {State Effect Slice : Type} {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    (project : State → Slice) (disjoint : Effect → Prop)
    (hNI : SliceNonInterference spec project disjoint)
    (s0 : State) (stream : List Effect)
    (hDisj : ∀ e, e ∈ stream → disjoint e) :
    project (m.enforceTrace s0 stream).finalState = project s0 :=
  hNI s0 _ _ (m.enforceTrace_sound_trace s0 stream)
    fun e hMem => hDisj e (m.enforceTrace_accepted_mem s0 stream e hMem)

/-! ## 3. Concrete Execution-Log Trace Validation -/

/-- Validate a concrete logged execution trace `List (Effect × State)` against
a certified `RuntimeMonitor`. Returns `true` iff every logged step matches
`m.step cur e = some nextState`. -/
def RuntimeMonitor.validateTrace {State Effect : Type} [DecidableEq State]
    {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec) (s0 : State) :
    List (Effect × State) → Bool
  | [] => true
  | (e, s1) :: rest =>
      (m.step s0 e == some s1) && m.validateTrace s1 rest

/-- **Trace Validation Soundness**: whenever `validateTrace s0 steps = true`,
the logged transitions form a kernel-valid `AuthorizedTrace` of `spec` ending
at `steps.foldl (fun _ p => p.2) s0`. -/
theorem RuntimeMonitor.validateTrace_sound {State Effect : Type} [DecidableEq State]
    {spec : BusinessSpec State Effect} (m : RuntimeMonitor spec) :
    ∀ (s0 : State) (steps : List (Effect × State)),
      m.validateTrace s0 steps = true →
      AuthorizedTrace spec.protocol.toEffectSystem s0
        (steps.map Prod.fst) (steps.foldl (fun _ p => p.2) s0)
  | s0, [], _ => AuthorizedTrace.nil (S := spec.protocol.toEffectSystem) s0
  | s0, (e, s1) :: rest, hVal => by
      dsimp only [RuntimeMonitor.validateTrace] at hVal
      have ⟨hStepEq, hRest⟩ := Bool.and_eq_true _ _ |>.mp hVal
      have hStep : m.step s0 e = some s1 := beq_iff_eq.mp hStepEq
      have ⟨hAuth, hTrans⟩ := m.step_sound hStep
      exact AuthorizedTrace.step (S := spec.protocol.toEffectSystem)
        hAuth hTrans (m.validateTrace_sound s1 rest hRest)

/-- Corollary: validating a concrete trace starting from a valid initial state
certifies `spec.protocol.inv` on the final logged state. -/
theorem RuntimeMonitor.validateTrace_preserves_inv {State Effect : Type} [DecidableEq State]
    {spec : BusinessSpec State Effect} (m : RuntimeMonitor spec)
    (s0 : State) (steps : List (Effect × State))
    (hInit : spec.protocol.inv s0)
    (hVal : m.validateTrace s0 steps = true) :
    spec.protocol.inv (steps.foldl (fun _ p => p.2) s0) :=
  spec.trace_sound hInit (m.validateTrace_sound s0 steps hVal)

private theorem authorizedTrace_nil_eq {S : EffectSystem} :
    ∀ {s0 s1 : S.State}, AuthorizedTrace S s0 [] s1 → s1 = s0
  | _, _, .nil _ => rfl

/-- Validate a partial-observation execution log `List (Effect × Obs)` against
a certified `RuntimeMonitor`: each step executes `m.step cur e` and checks only
that the observable projection `obs nextState` matches the logged observation,
without requiring full internal state snapshots in production logs. -/
def RuntimeMonitor.validateObservedTrace {State Effect Obs : Type} [DecidableEq Obs]
    {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec) (obs : State → Obs) (s0 : State) :
    List (Effect × Obs) → Bool
  | [] => true
  | (e, expectedObs) :: rest =>
      match m.step s0 e with
      | none => false
      | some s1 => (obs s1 == expectedObs) && m.validateObservedTrace obs s1 rest

/-- **Partial-Observation Trace Validation Soundness**: whenever
`validateObservedTrace obs s0 steps = true`, there exists a full kernel
`AuthorizedTrace` of `spec` matching the logged effect sequence whose final
state matches the final logged observation. -/
theorem RuntimeMonitor.validateObservedTrace_sound {State Effect Obs : Type} [DecidableEq Obs]
    {spec : BusinessSpec State Effect} (m : RuntimeMonitor spec) (obs : State → Obs) :
    ∀ (s0 : State) (steps : List (Effect × Obs)),
      m.validateObservedTrace obs s0 steps = true →
      ∃ sFinal,
        AuthorizedTrace spec.protocol.toEffectSystem s0 (steps.map Prod.fst) sFinal ∧
        (∀ last, steps.getLast? = some last → obs sFinal = last.2)
  | s0, [], _ =>
      ⟨s0, AuthorizedTrace.nil (S := spec.protocol.toEffectSystem) s0, fun _ h => nomatch h⟩
  | s0, (e, expectedObs) :: rest, hVal => by
      dsimp only [RuntimeMonitor.validateObservedTrace] at hVal
      cases hStep : m.step s0 e with
      | none =>
          rw [hStep] at hVal
          cases hVal
      | some s1 =>
          rw [hStep] at hVal
          have ⟨hObsEq, hRest⟩ := Bool.and_eq_true _ _ |>.mp hVal
          have hObs : obs s1 = expectedObs := beq_iff_eq.mp hObsEq
          have ⟨hAuth, hTrans⟩ := m.step_sound hStep
          rcases m.validateObservedTrace_sound obs s1 rest hRest with ⟨sFinal, hRestTr, hLast⟩
          refine ⟨sFinal,
            AuthorizedTrace.step (S := spec.protocol.toEffectSystem) hAuth hTrans hRestTr, ?_⟩
          intro last hGetLast
          cases rest with
          | nil =>
              have hEqFinal : sFinal = s1 := authorizedTrace_nil_eq hRestTr
              have hEqLast : (e, expectedObs) = last := Option.some.inj hGetLast
              subst hEqLast
              rw [hEqFinal]
              exact hObs
          | cons hd tl =>
              have hTailLast : (hd :: tl).getLast? = some last := hGetLast
              exact hLast last hTailLast

/-- Corollary: validating a partial-observation log from a valid initial state
witnesses a full kernel `AuthorizedTrace` ending in a valid state matching the
final logged observation. -/
theorem RuntimeMonitor.validateObservedTrace_preserves_inv
    {State Effect Obs : Type} [DecidableEq Obs]
    {spec : BusinessSpec State Effect} (m : RuntimeMonitor spec) (obs : State → Obs)
    (s0 : State) (steps : List (Effect × Obs))
    (hInit : spec.protocol.inv s0)
    (hVal : m.validateObservedTrace obs s0 steps = true) :
    ∃ sFinal,
      AuthorizedTrace spec.protocol.toEffectSystem s0 (steps.map Prod.fst) sFinal ∧
      spec.protocol.inv sFinal ∧
      (∀ last, steps.getLast? = some last → obs sFinal = last.2) := by
  rcases m.validateObservedTrace_sound obs s0 steps hVal with ⟨sFinal, hTr, hLast⟩
  exact ⟨sFinal, hTr, spec.trace_sound hInit hTr, hLast⟩

/-! ## 4. Monotonic & Functorial Monitor Combinators -/

/-- Lift a certified `RuntimeMonitor spec` through `withSealedGuard g` by
conjoining a sound executable check `check : State → Effect → Bool`. -/
def RuntimeMonitor.refineGuard {State Effect : Type}
    {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    (g : SealedGuard State Effect)
    (check : State → Effect → Bool)
    (hSound : ∀ s e, check s e = true → g.admits s e) :
    RuntimeMonitor (applyBusinessMixin (withSealedGuard g) spec) where
  decideAuth := fun s e => m.decideAuth s e && check s e
  applyStep := m.applyStep
  sound_auth := fun s e h => by
    have ⟨hM, hC⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨m.sound_auth s e hM, hSound s e hC⟩
  sound_step := fun s e s' h hStep => by
    have ⟨hM, _⟩ := Bool.and_eq_true _ _ |>.mp h
    exact m.sound_step s e s' hM hStep

/-- Lift a certified `RuntimeMonitor spec` through `withObservation law` using
a sound executable relation checker `checkObs : Obs → Ref → Bool`. -/
def RuntimeMonitor.refineObservation {State Effect Obs Ref : Type}
    {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    (law : ObservationLaw State Effect Obs Ref)
    (checkObs : Obs → Ref → Bool)
    (hSound : ∀ obs ref, checkObs obs ref = true → law.admissible obs ref) :
    RuntimeMonitor (applyBusinessMixin (withObservation law) spec) :=
  m.refineGuard _
    (fun s e =>
      match law.observe e with
      | none => true
      | some obs => checkObs obs (law.reference s))
    (fun s e h => by
      dsimp only [ObservationLaw.admits]
      cases hObs : law.observe e with
      | none => trivial
      | some obs =>
          rw [hObs] at h
          exact hSound obs (law.reference s) h)

/-- Lift a certified `RuntimeMonitor spec` through `withForbid` using a sound
executable predicate `isForbidden : State → Effect → Bool`. -/
def RuntimeMonitor.refineForbid {State Effect : Type}
    {spec : BusinessSpec State Effect}
    (m : RuntimeMonitor spec)
    (name : String) (forbid : State → Effect → Prop) (reason : String := "")
    (isForbidden : State → Effect → Bool)
    (hSound : ∀ s e, isForbidden s e = false → ¬ forbid s e) :
    RuntimeMonitor (applyBusinessMixin (withForbid name forbid reason) spec) :=
  m.refineGuard _ (fun s e => !isForbidden s e)
    (fun s e h => by
      have hFalse : isForbidden s e = false := by
        cases hF : isForbidden s e with
        | false => rfl
        | true => rw [hF] at h; cases h
      exact hSound s e hFalse)

/-- **Product Monitor Composition**: lift two certified component monitors into
a certified monitor for `spec1.product spec2`. -/
def RuntimeMonitor.product {S1 E1 S2 E2 : Type}
    {spec1 : BusinessSpec S1 E1} {spec2 : BusinessSpec S2 E2}
    (m1 : RuntimeMonitor spec1) (m2 : RuntimeMonitor spec2) :
    RuntimeMonitor (spec1.product spec2) where
  decideAuth := fun s e =>
    match e with
    | .inl e1 => m1.decideAuth s.1 e1
    | .inr e2 => m2.decideAuth s.2 e2
  applyStep := fun s e =>
    match e with
    | .inl e1 => (m1.applyStep s.1 e1).map fun s1' => (s1', s.2)
    | .inr e2 => (m2.applyStep s.2 e2).map fun s2' => (s.1, s2')
  sound_auth := fun s e h => by
    cases e with
    | inl e1 => exact m1.sound_auth s.1 e1 h
    | inr e2 => exact m2.sound_auth s.2 e2 h
  sound_step := fun s e s' hAuth hStep => by
    cases e with
    | inl e1 =>
        cases h1 : m1.applyStep s.1 e1 with
        | none => simp [h1] at hStep
        | some a' =>
            simp [h1] at hStep
            subst hStep
            exact ⟨m1.sound_step s.1 e1 a' hAuth h1, rfl⟩
    | inr e2 =>
        cases h2 : m2.applyStep s.2 e2 with
        | none => simp [h2] at hStep
        | some b' =>
            simp [h2] at hStep
            subst hStep
            exact ⟨m2.sound_step s.2 e2 b' hAuth h2, rfl⟩

end LeanPoo.Business
