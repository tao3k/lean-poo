import Lean.Data.Json
import LeanPoo.Functional.EmpiricalRefutation

/-!
  Kernel-Verified Backward State-Space Search & Counterexample Refutation
  (`LeanPoo.Verification.BackwardSearch`).

  Counters confirmation-bias ("mental-model translation") verification by
  searching **backwards** from dangerous, boundary, or invariant-violating
  target states (`badStates`) through reverse transitions (`predecessors`)
  until an initial state (`isInit`) is reached:

  1. **Safety Refutation**: start from `¬ Inv` states; any trace reaching
     `isInit` yields a constructive Lean proof `¬ (∀ s, Reachable s → Inv s)`
     (`backwardSearch_refutes_invariant`).
  2. **Adversarial Corner-State Attack Synthesis**: start from hard-to-reach
     legal danger corners (e.g., breaker-open + max-pressure + full-queue);
     any trace reaching `isInit` yields a concrete shortest-depth forward
     `AttackTrace` ready to replay against real production code.
  3. **Automatic Bounded Inversion (`forwardPredecessors`)**: inverts any
     forward transition function over a finite universe into a verified
     `BackwardSystem` (`forwardPredecessors_sound`).

  Every soundness theorem is proved strictly inside the Lean kernel
  (`0 sorryAx`, `0 native_decide`).
-/

namespace LeanPoo.Verification

open LeanPoo.Functional.EmpiricalRefutation

/-! ## 1. Forward Reachability & Concrete Attack Traces -/

/-- Forward transition validity along a step sequence starting from `cur`. -/
def traceStepsValid {S A : Type} (stepRel : S → A → S → Prop) :
    S → List (A × S) → Prop
  | _, [] => True
  | cur, (a, next) :: rest => stepRel cur a next ∧ traceStepsValid stepRel next rest

/-- Final state reached by executing `steps` starting from `cur`. -/
def traceFinalState {S A : Type} : S → List (A × S) → S
  | cur, [] => cur
  | _, (_, next) :: rest => traceFinalState next rest

/-- Concrete forward counterexample / adversarial attack trace from `initial`. -/
structure AttackTrace (S A : Type) where
  initial : S
  steps : List (A × S)
  deriving DecidableEq, Repr

/-- Final state reached by `tr`. -/
def AttackTrace.finalState {S A : Type} (tr : AttackTrace S A) : S :=
  traceFinalState tr.initial tr.steps

/-- Number of transitions in `tr`. -/
def AttackTrace.length {S A : Type} (tr : AttackTrace S A) : Nat :=
  tr.steps.length

/-- Every transition in `tr` conforms to `stepRel`. -/
def AttackTrace.valid {S A : Type} (stepRel : S → A → S → Prop) (tr : AttackTrace S A) : Prop :=
  traceStepsValid stepRel tr.initial tr.steps

/-- Standard inductive forward reachability from `isInit` under `stepRel`. -/
inductive Reachable {S A : Type} (isInit : S → Bool) (stepRel : S → A → S → Prop) : S → Prop where
  | init {s : S} (hInit : isInit s = true) : Reachable isInit stepRel s
  | step {s s' : S} {a : A} (hReach : Reachable isInit stepRel s) (hStep : stepRel s a s') :
      Reachable isInit stepRel s'

private theorem traceStepsValid_reachable {S A : Type}
    (isInit : S → Bool) (stepRel : S → A → S → Prop) :
    ∀ (steps : List (A × S)) (cur : S),
      Reachable isInit stepRel cur →
      traceStepsValid stepRel cur steps →
      Reachable isInit stepRel (traceFinalState cur steps)
  | [], _, hReach, _ => hReach
  | (_, next) :: rest, _, hReach, ⟨hStep, hRest⟩ =>
      traceStepsValid_reachable isInit stepRel rest next (.step hReach hStep) hRest

/-- Any valid `AttackTrace` starting at an initial state witnesses forward
`Reachable` of its `finalState`. -/
theorem AttackTrace.valid_reachable {S A : Type}
    (isInit : S → Bool) (stepRel : S → A → S → Prop) (tr : AttackTrace S A)
    (hInit : isInit tr.initial = true) (hValid : tr.valid stepRel) :
    Reachable isInit stepRel tr.finalState :=
  traceStepsValid_reachable isInit stepRel tr.steps tr.initial (.init hInit) hValid

/-! ## 2. Verified Backward Transition Systems & Automatic Inversion -/

/-- A transition system equipped with a sound reverse-transition relation
`predecessors` for backward state-space search. -/
structure BackwardSystem (S A : Type) where
  isInit : S → Bool
  stepRel : S → A → S → Prop
  predecessors : S → List (A × S)
  pred_sound : ∀ s' a s, (a, s) ∈ predecessors s' → stepRel s a s'

/-- Automatically invert a forward step function `stepFn` over a finite state
list `states` to collect all `(action, predState)` pairs leading to `target`. -/
def forwardPredecessors {S A : Type} [DecidableEq S]
    (states : List S) (stepFn : S → List (A × S)) (target : S) : List (A × S) :=
  states.flatMap fun s =>
    (stepFn s).filterMap fun (a, s') =>
      if s' == target then some (a, s) else none

/-- Soundness of automatic forward-to-backward inversion: every synthesized
predecessor `(a, s)` genuinely transitions to `target` under `stepFn`. -/
theorem forwardPredecessors_sound {S A : Type} [DecidableEq S]
    (states : List S) (stepFn : S → List (A × S)) (target : S) (a : A) (s : S)
    (hMem : (a, s) ∈ forwardPredecessors states stepFn target) :
    (a, target) ∈ stepFn s := by
  unfold forwardPredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hFilt⟩
  rw [List.mem_filterMap] at hFilt
  rcases hFilt with ⟨⟨a0, s'⟩, hStep, hEq⟩
  dsimp only at hEq
  split at hEq
  · rename_i hBeq
    have hTarget : s' = target := beq_iff_eq.mp hBeq
    injection hEq with hPair
    injection hPair with hA hS
    subst hA hS hTarget
    exact hStep
  · cases hEq

/-- Construct a kernel-verified `BackwardSystem` directly from any finite state
list `states` and forward step function `stepFn`. -/
def BackwardSystem.ofForwardStep {S A : Type} [DecidableEq S]
    (isInit : S → Bool) (states : List S) (stepFn : S → List (A × S)) :
    BackwardSystem S A where
  isInit := isInit
  stepRel := fun s a s' => (a, s') ∈ stepFn s
  predecessors := forwardPredecessors states stepFn
  pred_sound := fun s' a s h => forwardPredecessors_sound states stepFn s' a s h

/-! ## 3. Bounded Backward BFS Engine & Constructive Refutation Proofs -/

/-- Outcome of bounded backward state-space search from `badStates` toward `isInit`. -/
inductive BackwardRefuteResult (S A : Type) where
  | refuted (trace : AttackTrace S A)
  | exhausted (visitedCount : Nat)
  | budgetExceeded (visitedCount : Nat)
  deriving DecidableEq, Repr

/-- True iff backward search synthesized a concrete counterexample / attack trace. -/
def BackwardRefuteResult.isRefuted {S A : Type} : BackwardRefuteResult S A → Bool
  | .refuted _ => true
  | .exhausted _ => false
  | .budgetExceeded _ => false

private structure BackwardNode (S A : Type) where
  state : S
  path : List (A × S)
  depth : Nat

private def BackwardNode.validFor {S A : Type}
    (stepRel : S → A → S → Prop) (badStates : List S) (n : BackwardNode S A) : Prop :=
  traceStepsValid stepRel n.state n.path ∧ traceFinalState n.state n.path ∈ badStates

private def expandPredecessors {S A : Type} [DecidableEq S]
    (sys : BackwardSystem S A) (visited : List S) (n : BackwardNode S A) :
    List (BackwardNode S A) :=
  (sys.predecessors n.state).filterMap fun (a, prev) =>
    if visited.contains prev then none
    else some { state := prev, path := (a, n.state) :: n.path, depth := n.depth + 1 }

private theorem expandPredecessors_validFor {S A : Type} [DecidableEq S]
    (sys : BackwardSystem S A) (badStates : List S) (visited : List S)
    (n : BackwardNode S A) (hn : n.validFor sys.stepRel badStates) :
    ∀ m ∈ expandPredecessors sys visited n, m.validFor sys.stepRel badStates := by
  intro m hm
  unfold expandPredecessors at hm
  rw [List.mem_filterMap] at hm
  rcases hm with ⟨⟨a, prev⟩, hPred, hEq⟩
  dsimp only at hEq
  split at hEq
  · cases hEq
  · injection hEq with hM
    subst hM
    refine ⟨⟨sys.pred_sound n.state a prev hPred, hn.1⟩, ?_⟩
    simpa [traceFinalState] using hn.2

private def backwardSearchGo {S A : Type} [DecidableEq S]
    (sys : BackwardSystem S A) (maxDepth maxExpanded : Nat) :
    Nat → List (BackwardNode S A) → List S → BackwardRefuteResult S A
  | 0, [], visited => .exhausted visited.length
  | 0, _ :: _, visited => .budgetExceeded visited.length
  | _ + 1, [], visited => .exhausted visited.length
  | fuel + 1, n :: rest, visited =>
      if sys.isInit n.state then
        .refuted { initial := n.state, steps := n.path }
      else if visited.contains n.state then
        backwardSearchGo sys maxDepth maxExpanded fuel rest visited
      else if visited.length >= maxExpanded then
        .budgetExceeded visited.length
      else
        let visited' := n.state :: visited
        if n.depth >= maxDepth then
          backwardSearchGo sys maxDepth maxExpanded fuel rest visited'
        else
          let nextNodes := expandPredecessors sys visited' n
          backwardSearchGo sys maxDepth maxExpanded fuel (rest ++ nextNodes) visited'

/-- Execute bounded backward BFS from `badStates` through `sys.predecessors`
until an initial state (`sys.isInit = true`) is hit, the finite graph is
exhausted, or `maxExpanded` visited states / `fuel` is reached. -/
def backwardSearch {S A : Type} [DecidableEq S]
    (sys : BackwardSystem S A) (badStates : List S)
    (maxDepth : Nat) (maxExpanded : Nat := 256)
    (queueBudget : Nat := (maxExpanded + badStates.length + 1) * 16) :
    BackwardRefuteResult S A :=
  let initQueue : List (BackwardNode S A) :=
    badStates.map fun s => { state := s, path := [], depth := 0 }
  backwardSearchGo sys maxDepth maxExpanded queueBudget initQueue []

private theorem backwardSearchGo_sound {S A : Type} [DecidableEq S]
    (sys : BackwardSystem S A) (badStates : List S) (maxDepth maxExpanded : Nat) :
    ∀ (fuel : Nat) (queue : List (BackwardNode S A)) (visited : List S) (tr : AttackTrace S A),
      (∀ n ∈ queue, n.validFor sys.stepRel badStates) →
      backwardSearchGo sys maxDepth maxExpanded fuel queue visited = .refuted tr →
      sys.isInit tr.initial = true ∧ tr.valid sys.stepRel ∧ tr.finalState ∈ badStates
  | 0, [], _, _, _, hRes => by cases hRes
  | 0, _ :: _, _, _, _, hRes => by cases hRes
  | _ + 1, [], _, _, _, hRes => by cases hRes
  | fuel + 1, n :: rest, visited, tr, hQueue, hRes => by
      have hn : n.validFor sys.stepRel badStates := hQueue n (List.mem_cons_self ..)
      have hRest : ∀ m ∈ rest, m.validFor sys.stepRel badStates :=
        fun m hm => hQueue m (List.mem_cons_of_mem n hm)
      unfold backwardSearchGo at hRes
      split at hRes
      · rename_i hInit
        injection hRes with hTr
        subst hTr
        exact ⟨hInit, hn.1, hn.2⟩
      · split at hRes
        · exact backwardSearchGo_sound sys badStates maxDepth maxExpanded fuel rest visited tr hRest hRes
        · split at hRes
          · cases hRes
          · dsimp only at hRes
            split at hRes
            · exact backwardSearchGo_sound sys badStates maxDepth maxExpanded fuel rest (n.state :: visited) tr hRest hRes
            · apply backwardSearchGo_sound sys badStates maxDepth maxExpanded fuel
                (rest ++ expandPredecessors sys (n.state :: visited) n) (n.state :: visited) tr _ hRes
              intro m hm
              rcases List.mem_append.mp hm with hInRest | hInExp
              · exact hRest m hInRest
              · exact expandPredecessors_validFor sys badStates (n.state :: visited) n hn m hInExp

/-- **Master Soundness Theorem**: Every `AttackTrace` synthesized by
`backwardSearch` starts in an initial state (`sys.isInit`), obeys `sys.stepRel`
at every transition, and ends in `badStates`. -/
theorem backwardSearch_sound {S A : Type} [DecidableEq S]
    (sys : BackwardSystem S A) (badStates : List S)
    (maxDepth maxExpanded queueBudget : Nat) (tr : AttackTrace S A)
    (hRes : backwardSearch sys badStates maxDepth maxExpanded queueBudget = .refuted tr) :
    sys.isInit tr.initial = true ∧ tr.valid sys.stepRel ∧ tr.finalState ∈ badStates := by
  apply backwardSearchGo_sound sys badStates maxDepth maxExpanded queueBudget
    (badStates.map fun s => { state := s, path := [], depth := 0 }) [] tr _ hRes
  intro n hn
  rw [List.mem_map] at hn
  rcases hn with ⟨s, hs, rfl⟩
  exact ⟨trivial, hs⟩

/-- **Constructive Invariant Refutation Theorem**: If `backwardSearch` returns a
trace into `badStates` where every bad state violates `Inv`, then `Inv` is
provably FALSE on reachable states (zero confirmation bias). -/
theorem backwardSearch_refutes_invariant {S A : Type} [DecidableEq S]
    (sys : BackwardSystem S A) (badStates : List S) (Inv : S → Prop)
    (maxDepth maxExpanded queueBudget : Nat) (tr : AttackTrace S A)
    (hBad : ∀ s ∈ badStates, ¬ Inv s)
    (hRes : backwardSearch sys badStates maxDepth maxExpanded queueBudget = .refuted tr) :
    ¬ (∀ s, Reachable sys.isInit sys.stepRel s → Inv s) := by
  intro hAll
  have ⟨hInit, hValid, hMem⟩ := backwardSearch_sound sys badStates maxDepth maxExpanded queueBudget tr hRes
  have hReach : Reachable sys.isInit sys.stepRel tr.finalState :=
    tr.valid_reachable sys.isInit sys.stepRel hInit hValid
  exact hBad tr.finalState hMem (hAll tr.finalState hReach)

/-- Depth-0 completeness: if the leading bad state is already initial,
`backwardSearch` refutes immediately with a 0-step trace. -/
theorem backwardSearch_depth_zero_finds_init_bad {S A : Type} [DecidableEq S]
    (sys : BackwardSystem S A) (s : S) (rest : List S)
    (maxDepth maxExpanded : Nat) (hInit : sys.isInit s = true) :
    backwardSearch sys (s :: rest) maxDepth maxExpanded =
      .refuted { initial := s, steps := [] } := by
  unfold backwardSearch
  have hPos : (maxExpanded + (s :: rest).length + 1) * 16 =
      ((maxExpanded + (s :: rest).length + 1) * 16 - 1) + 1 := by omega
  rw [hPos]
  simp [backwardSearchGo, hInit]

/-! ## 4. Bridge to `LeanPoo.Functional.EmpiricalRefutation` -/

/-- Lift a `BackwardRefuteResult` into a first-class `ProbeObservation` for
`RefutationReceipt` admission. When `expectRefuted = true` (non-vacuity check
on a mutated/weakened model or corner reachability check), finding a trace
satisfies the probe; when `expectRefuted = false` (safety check), exhausting
without refutation satisfies the probe (while `budgetExceeded` fails closed!). -/
def BackwardRefuteResult.toProbeObservation {S A : Type}
    (probeId targetDigest : String) (expectRefuted : Bool)
    (res : BackwardRefuteResult S A) : ProbeObservation :=
  let probe : AdversarialProbe :=
    { probeId := probeId
      kind := .backwardRefutation
      expectedRejection := expectRefuted }
  match res with
  | .refuted _ =>
      { probe := probe, executed := true, targetDigestObserved := targetDigest,
        observedRejected := true }
  | .exhausted _ =>
      { probe := probe, executed := true, targetDigestObserved := targetDigest,
        observedRejected := false }
  | .budgetExceeded _ =>
      { probe := probe, executed := false, targetDigestObserved := targetDigest,
        observedRejected := !expectRefuted }

/-- A budget-exceeded backward search NEVER satisfies a `ProbeObservation`
(fail-closed resource boundary). -/
theorem backwardSearch_budgetExceeded_fails_closed {S A : Type}
    (probeId targetDigest : String) (expectRefuted : Bool) (n : Nat) :
    ((BackwardRefuteResult.budgetExceeded n : BackwardRefuteResult S A).toProbeObservation
      probeId targetDigest expectRefuted).satisfied targetDigest = false := by
  simp [BackwardRefuteResult.toProbeObservation, ProbeObservation.satisfied]

/-- Serialize a synthesized `AttackTrace` into language-agnostic JSON
(`{"initial": ..., "length": N, "steps": [{"action": ..., "state": ...}, ...]}`)
consumable by any downstream language runtime (Rust, Go, Python, C/C++, TS, Scheme, ...). -/
def AttackTrace.toJson {S A : Type}
    (encodeState : S → Lean.Json) (encodeAction : A → Lean.Json)
    (tr : AttackTrace S A) : Lean.Json :=
  Lean.Json.mkObj
    [ ("initial", encodeState tr.initial)
    , ("length", Lean.Json.num tr.steps.length)
    , ("steps", Lean.Json.arr <| (tr.steps.map fun (a, s) =>
        Lean.Json.mkObj [("action", encodeAction a), ("state", encodeState s)]).toArray) ]

/-- Compact single-line JSON string for piping a synthesized `AttackTrace` to
any external language runner. -/
def AttackTrace.toJsonString {S A : Type}
    (encodeState : S → Lean.Json) (encodeAction : A → Lean.Json)
    (tr : AttackTrace S A) : String :=
  (tr.toJson encodeState encodeAction).compress

end LeanPoo.Verification
