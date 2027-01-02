import LeanPoo.Business.Combinators
import LeanPoo.Business.Metatheory

/-!
  Quantitative Multi-Pool Conservation, Dual-Sided Anti-Storm Gating &
  Cartesian Phase-Obligation Matrices (`LeanPoo.Business.Quantitative`).

  Closes three structural blind spots exposed when auditing concurrent
  generational GC and multi-pool resource controllers:
  1. `PoolIsolationLaw`: proves that disjoint backing pools (e.g. movable
     msections vs C-malloc still objects, or segregated escrow vs settlement
     ledgers) never cross-bill or double-count occupied resources into another
     pool's target sizing or free-headroom calculation.
  2. `DualSidedGateLaw`: enforces *dual-sided* boundedness on escalation /
     circuit-breaker / GC-mode gates — proving simultaneously that steady-state
     inputs with ample headroom NEVER trigger expensive fallback storms AND
     critical-pressure inputs ALWAYS escalate, making both constant-`true`
     (storm) and constant-`false` (leak/OOM) implementations unprovable.
  3. `PhaseObligationMatrix`: verifies Cartesian `(Operation × Phase)` barrier
     or guard completeness with zero silent cell omissions (e.g. bulk-move
     operations missing `IM_SYNC` Steele insertion barriers).

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Proof

/-! ## 1. Cross-Pool Isolation & Zero Double-Counting Law -/

/-- Algebraic cross-pool accounting law: changing the occupied footprint of an
external backing pool (`poolB`, e.g. off-heap C-malloc still objects) by any
non-negative `Δ` MUST NOT inflate `poolADemand` (e.g. movable msection sizing)
and MUST cancel identically in `freeHeadroom`. -/
structure PoolIsolationLaw (State : Type) where
  name : String
  poolADemand : State → Int
  freeHeadroom : State → Int
  perturbPoolB : State → Int → State
  demand_invariant :
    ∀ (s : State) (Δ : Int), 0 ≤ Δ → poolADemand (perturbPoolB s Δ) = poolADemand s
  headroom_cancels :
    ∀ (s : State) (Δ : Int), 0 ≤ Δ → freeHeadroom (perturbPoolB s Δ) = freeHeadroom s
  headroom_nonneg : State → Prop := fun s => 0 ≤ freeHeadroom s

/-- Single-step invariant induced by a `PoolIsolationLaw`: after every step,
non-negative Pool B perturbations leave Pool A demand and free headroom
unchanged, and `headroom_nonneg` holds. -/
def PoolIsolationLaw.stepInvariant {State : Type} (law : PoolIsolationLaw State)
    (s' : State) : Prop :=
  law.headroom_nonneg s'

/-- Monotonic POO mixin enforcing a `PoolIsolationLaw` on a `BusinessSpec`
while preserving base `step_sound` and `BusinessRefines`. -/
@[instance_reducible] def withPoolIsolation {State Effect : Type}
    (law : PoolIsolationLaw State) : BusinessMixin State Effect :=
  withStrengthenedInv
    (fun s => law.headroom_nonneg s)
    (fun _ _ s' => law.stepInvariant s')
    (fun _ _ _ _ hStep => hStep)

/-- Any state satisfying a `PoolIsolationLaw` exhibits exact zero sensitivity
to arbitrary pairs of non-negative Pool B perturbations. -/
theorem PoolIsolationLaw.zero_cross_pool_bloat {State : Type}
    (law : PoolIsolationLaw State) (s : State) (Δ₁ Δ₂ : Int)
    (h₁ : 0 ≤ Δ₁) (h₂ : 0 ≤ Δ₂) :
    law.poolADemand (law.perturbPoolB s Δ₁) = law.poolADemand (law.perturbPoolB s Δ₂) ∧
    law.freeHeadroom (law.perturbPoolB s Δ₁) = law.freeHeadroom (law.perturbPoolB s Δ₂) := by
  exact ⟨(law.demand_invariant s Δ₁ h₁).trans (law.demand_invariant s Δ₂ h₂).symm,
         (law.headroom_cancels s Δ₁ h₁).trans (law.headroom_cancels s Δ₂ h₂).symm⟩

/-- Monotonic refinement certificate for `withPoolIsolation`: every trace
authorized under the strengthened spec remains authorized under `base`. -/
theorem withPoolIsolation_refines {State Effect : Type}
    (base : BusinessSpec State Effect) (law : PoolIsolationLaw State) :
    LeanPoo.Business.Metatheory.BusinessRefines (applyBusinessMixin (withPoolIsolation law) base) base := by
  refine ⟨fun _ h => h.1, fun _ _ h => h, fun _ _ _ h => h.1, fun _ h => h⟩

/-! ## 2. Dual-Sided Anti-Storm & Anti-Leak Gate Law -/

/-- Dual-sided threshold/escalation gate contract:
- `anti_storm`: steady-state inputs with ample headroom MUST NOT escalate (`false`).
- `anti_leak`: critical-pressure inputs MUST escalate (`true`).
- `witnessSteady` / `witnessCritical`: non-vacuity witnesses ruling out empty
  domains or degenerate constant gates (`fun _ => true` / `fun _ => false`). -/
structure DualSidedGateLaw (Input : Type) where
  name : String
  escalate : Input → Bool
  steadyState : Input → Prop
  criticalPressure : Input → Prop
  witnessSteady : Input
  witnessCritical : Input
  witnessSteady_ok : steadyState witnessSteady
  witnessCritical_ok : criticalPressure witnessCritical
  anti_storm : ∀ x, steadyState x → escalate x = false
  anti_leak : ∀ x, criticalPressure x → escalate x = true

/-- Soundness consequence: steady-state and critical-pressure regimes are
provably disjoint on any valid `DualSidedGateLaw`. -/
theorem DualSidedGateLaw.regimes_disjoint {Input : Type}
    (law : DualSidedGateLaw Input) (x : Input)
    (hS : law.steadyState x) (hC : law.criticalPressure x) : False := by
  have h1 := law.anti_storm x hS
  have h2 := law.anti_leak x hC
  rw [h1] at h2
  cases h2

/-- No always-escalating ("storm") implementation can satisfy a `DualSidedGateLaw`. -/
theorem DualSidedGateLaw.rejects_always_storm {Input : Type}
    (law : DualSidedGateLaw Input)
    (hStorm : ∀ x, law.escalate x = true) : False := by
  have h1 := law.anti_storm law.witnessSteady law.witnessSteady_ok
  have h2 := hStorm law.witnessSteady
  rw [h1] at h2
  cases h2

/-- No never-escalating ("silent leak / OOM") implementation can satisfy a `DualSidedGateLaw`. -/
theorem DualSidedGateLaw.rejects_always_leak {Input : Type}
    (law : DualSidedGateLaw Input)
    (hLeak : ∀ x, law.escalate x = false) : False := by
  have h1 := law.anti_leak law.witnessCritical law.witnessCritical_ok
  have h2 := hLeak law.witnessCritical
  rw [h1] at h2
  cases h2

/-- Build a non-bypassable `SealedGuard` from a `DualSidedGateLaw` over a
decision effect `(input, chosenEscalation)` so neither storming nor leaking
decisions are admissible. -/
def DualSidedGateLaw.toSealedGuard {State Input : Type}
    (law : DualSidedGateLaw Input) :
    SealedGuard State (Input × Bool) where
  name := s!"dual-sided-gate:{law.name}"
  admits := fun _ e =>
    (law.steadyState e.1 → e.2 = false) ∧
    (law.criticalPressure e.1 → e.2 = true)
  reason := s!"enforce dual-sided anti-storm and anti-leak contract '{law.name}'"

/-! ## 3. Cartesian `(Operation × Phase)` Barrier Obligation Matrix -/

/-- Finite Cartesian coverage matrix checking that every declared operation
enforces the required barrier/guard in every active protocol phase (eliminating
silent cell omissions such as bulk slot-move ops missing `IM_SYNC` barriers). -/
structure PhaseObligationMatrix (Op Phase : Type) where
  name : String
  ops : List Op
  phases : List Phase
  requires : Op → Phase → Bool
  enforces : Op → Phase → Bool

/-- Enumerate every `(op, phase)` cell where `requires op ph = true` but
`enforces op ph = false`. -/
def PhaseObligationMatrix.missingCells {Op Phase : Type}
    (m : PhaseObligationMatrix Op Phase) : List (Op × Phase) :=
  m.ops.flatMap fun op =>
    m.phases.filterMap fun ph =>
      if m.requires op ph && !m.enforces op ph then some (op, ph) else none

/-- Kernel completeness theorem: `missingCells = []` if and only if EVERY
required `(op, phase)` cell in the Cartesian product is enforced. -/
theorem PhaseObligationMatrix.missingCells_nil_iff {Op Phase : Type}
    (m : PhaseObligationMatrix Op Phase) :
    m.missingCells = [] ↔
      (∀ op ∈ m.ops, ∀ ph ∈ m.phases, m.requires op ph = true → m.enforces op ph = true) := by
  unfold PhaseObligationMatrix.missingCells
  constructor
  · intro hNil op hOp ph hPh hReq
    cases hE : m.enforces op ph with
    | true => rfl
    | false =>
      have hMem : (op, ph) ∈
          m.ops.flatMap (fun op =>
            m.phases.filterMap fun ph =>
              if m.requires op ph && !m.enforces op ph then some (op, ph) else none) := by
        rw [List.mem_flatMap]
        refine ⟨op, hOp, ?_⟩
        rw [List.mem_filterMap]
        refine ⟨ph, hPh, ?_⟩
        simp [hReq, hE]
      rw [hNil] at hMem
      cases hMem
  · intro hAll
    rw [List.eq_nil_iff_forall_not_mem]
    intro cell hMem
    rw [List.mem_flatMap] at hMem
    rcases hMem with ⟨op, hOp, hInner⟩
    rw [List.mem_filterMap] at hInner
    rcases hInner with ⟨ph, hPh, hSome⟩
    split at hSome
    · rename_i hCond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      have hEnf := hAll op hOp ph hPh hCond.1
      rw [hCond.2] at hEnf
      cases hEnf
    · cases hSome

/-! ## 4. Parametric Scale & Configuration-Responsiveness Law (Anti-Hardcoding) -/

/-- Algebraic law separating scale-invariant safety laws from configuration-bound
parameters:
- `spec` defines the authoritative configuration-responsive semantics.
- `invariantAt` holds across EVERY admissible configuration `cfg` (unbounded
  across all scales, preventing overfitting to one finite constant).
- `(cfgLow, cfgHigh, witnessInput)` is a non-vacuous sensitivity pair where the
  specification provably distinguishes `cfgLow` from `cfgHigh` on `witnessInput`. -/
structure ParametricScaleLaw (Cfg In Out : Type) where
  name : String
  admissible : Cfg → Prop
  spec : Cfg → In → Out
  invariantAt : Cfg → Prop
  cfgLow : Cfg
  cfgHigh : Cfg
  witnessInput : In
  cfgLow_admissible : admissible cfgLow
  cfgHigh_admissible : admissible cfgHigh
  invariant_all_scales : ∀ cfg, admissible cfg → invariantAt cfg
  spec_responsive : spec cfgLow witnessInput ≠ spec cfgHigh witnessInput

/-- **Anti-Hardcoding Impossibility Theorem**: any implementation `impl` that
hardcodes a constant behavior across `law.cfgLow` and `law.cfgHigh` on
`law.witnessInput` CANNOT agree with `law.spec` on both configurations. -/
theorem ParametricScaleLaw.rejects_constant_hardcode {Cfg In Out : Type}
    (law : ParametricScaleLaw Cfg In Out)
    (impl : Cfg → In → Out)
    (hHardcoded : impl law.cfgLow law.witnessInput = impl law.cfgHigh law.witnessInput)
    (hLow : impl law.cfgLow law.witnessInput = law.spec law.cfgLow law.witnessInput)
    (hHigh : impl law.cfgHigh law.witnessInput = law.spec law.cfgHigh law.witnessInput) :
    False := by
  apply law.spec_responsive
  rw [← hLow, ← hHigh, hHardcoded]

/-- **Scale-Invariant Preservation**: any pair of admissible scales inherits
`law.invariantAt` unconditionally. -/
theorem ParametricScaleLaw.invariant_at_witness_scales {Cfg In Out : Type}
    (law : ParametricScaleLaw Cfg In Out) :
    law.invariantAt law.cfgLow ∧ law.invariantAt law.cfgHigh :=
  ⟨law.invariant_all_scales law.cfgLow law.cfgLow_admissible,
   law.invariant_all_scales law.cfgHigh law.cfgHigh_admissible⟩

/-! ## 5. Fail-Closed Fault Propagation Law (Anti-Defensive Programming) -/

/-- Algebraic contract ruling out BOTH silent AI defensive fallbacks
(`try/catch { return default }` / `unwrap_or(true)`) AND vacuous
reject-everything stubs:
- Every input in `faultDomain` MUST return `.error` (never silently degrade to
  `.ok fallback`).
- Every input in `nominalDomain` MUST return `.ok` (non-degenerate progress).
- Explicit `witnessFault` and `witnessNominal` prevent vacuous domains. -/
structure FailClosedFaultLaw (In Err Out : Type) where
  name : String
  eval : In → Except Err Out
  nominalDomain : In → Prop
  faultDomain : In → Prop
  witnessNominal : In
  witnessFault : In
  witnessNominal_ok : nominalDomain witnessNominal
  witnessFault_ok : faultDomain witnessFault
  nominal_succeeds : ∀ x, nominalDomain x → ∃ y, eval x = .ok y
  fault_fails_closed : ∀ x, faultDomain x → ∃ e, eval x = .error e

/-- Nominal and fault domains of any valid `FailClosedFaultLaw` are provably
disjoint. -/
theorem FailClosedFaultLaw.domains_disjoint {In Err Out : Type}
    (law : FailClosedFaultLaw In Err Out) (x : In)
    (hNom : law.nominalDomain x) (hFault : law.faultDomain x) : False := by
  rcases law.nominal_succeeds x hNom with ⟨_, hOk⟩
  rcases law.fault_fails_closed x hFault with ⟨_, hErr⟩
  rw [hOk] at hErr
  cases hErr

/-- **Anti-Defensive-Fallback Theorem**: wrapping ANY function `f` in a silent
defensive fallback `fun x => match f x with | .ok y => .ok y | .error _ => .ok fallback`
NEVER satisfies `FailClosedFaultLaw` (the fault witness cannot fail closed). -/
theorem FailClosedFaultLaw.rejects_silent_fallback {In Err Out : Type}
    (law : FailClosedFaultLaw In Err Out)
    (inner : In → Except Err Out) (fallback : Out)
    (hWrap : law.eval = fun x =>
      match inner x with
      | .ok y => .ok y
      | .error _ => .ok fallback) : False := by
  rcases law.fault_fails_closed law.witnessFault law.witnessFault_ok with ⟨e, hErr⟩
  rw [hWrap] at hErr
  cases hIn : inner law.witnessFault with
  | ok y => simp [hIn] at hErr
  | error _ => simp [hIn] at hErr

/-- **Anti-Trivial-Stub Theorem**: a degenerate reject-everything stub
`fun _ => .error err` NEVER satisfies `FailClosedFaultLaw`. -/
theorem FailClosedFaultLaw.rejects_always_error {In Err Out : Type}
    (law : FailClosedFaultLaw In Err Out) (err : Err)
    (hStub : law.eval = fun _ => .error err) : False := by
  rcases law.nominal_succeeds law.witnessNominal law.witnessNominal_ok with ⟨y, hOk⟩
  rw [hStub] at hOk
  cases hOk

/-! ## 6. Stateful Fail-Closed Frame Law (Syntax-Independent Anti-Defensive Law) -/

/-- Stateful behavioral contract ruling out ALL syntactic disguises of AI
defensive programming on state transitions `step : State → In → State × Except Err Out`:
- **Nominal progress & invariant preservation**: on any admissible state `s`
  and nominal input `x`, `step s x` succeeds (`.ok`) and preserves `inv`.
- **Fail-closed atomic frame on fault**: on any admissible state `s` and fault
  input `x`, `step s x` MUST return `.error` AND leave committed state
  strictly unchanged (`(step s x).1 = s`), ruling out silent fallbacks,
  silent clamping, and partial-mutation-before-error bugs regardless of how
  the host code is syntactically written. -/
structure StatefulFailClosedLaw (State In Err Out : Type) where
  name : String
  inv : State → Prop
  step : State → In → State × Except Err Out
  nominalDomain : State → In → Prop
  faultDomain : State → In → Prop
  witnessState : State
  witnessNominal : In
  witnessFault : In
  witnessState_inv : inv witnessState
  witnessNominal_ok : nominalDomain witnessState witnessNominal
  witnessFault_ok : faultDomain witnessState witnessFault
  nominal_preserves :
    ∀ s x, inv s → nominalDomain s x →
      inv (step s x).1 ∧ ∃ y, (step s x).2 = .ok y
  fault_frames_and_errors :
    ∀ s x, inv s → faultDomain s x →
      (step s x).1 = s ∧ ∃ e, (step s x).2 = .error e

/-- **Syntax-Independent Anti-Fallback Theorem**: ANY transition that silently
swallows errors into `.ok fallback` (whether via `unwrap_or`, custom helper,
or default-permit branch) provably violates `StatefulFailClosedLaw`. -/
theorem StatefulFailClosedLaw.rejects_silent_fallback {State In Err Out : Type}
    (law : StatefulFailClosedLaw State In Err Out)
    (inner : State → In → State × Except Err Out)
    (fallback : Out)
    (hWrap : law.step = fun s x =>
      let res := inner s x
      match res.2 with
      | .ok y => (res.1, .ok y)
      | .error _ => (res.1, .ok fallback)) : False := by
  rcases (law.fault_frames_and_errors law.witnessState law.witnessFault
      law.witnessState_inv law.witnessFault_ok).2 with ⟨e, hErr⟩
  rw [hWrap] at hErr
  dsimp only at hErr
  cases hRes : (inner law.witnessState law.witnessFault).2 with
  | ok y => simp [hRes] at hErr
  | error _ => simp [hRes] at hErr

/-- **Pointwise Anti-Fallback Theorem**: ANY transition that returns `.ok y`
on `(law.witnessState, law.witnessFault)` — regardless of wrapper syntax or
local matcher identity — provably violates `StatefulFailClosedLaw`. -/
theorem StatefulFailClosedLaw.rejects_ok_on_fault {State In Err Out : Type}
    (law : StatefulFailClosedLaw State In Err Out)
    (y : Out)
    (hOk : (law.step law.witnessState law.witnessFault).2 = .ok y) : False := by
  rcases (law.fault_frames_and_errors law.witnessState law.witnessFault
      law.witnessState_inv law.witnessFault_ok).2 with ⟨e, hErr⟩
  rw [hOk] at hErr
  cases hErr

/-- **Anti-Partial-Mutation-On-Fault Theorem**: ANY transition that mutates
state (`s' ≠ s`) on a fault input — even if it still returns `.error` —
provably violates `StatefulFailClosedLaw`. -/
theorem StatefulFailClosedLaw.rejects_partial_mutation_on_fault {State In Err Out : Type}
    (law : StatefulFailClosedLaw State In Err Out)
    (hMut : (law.step law.witnessState law.witnessFault).1 ≠ law.witnessState) :
    False :=
  hMut (law.fault_frames_and_errors law.witnessState law.witnessFault
      law.witnessState_inv law.witnessFault_ok).1

/-- **Anti-Reject-All-Stub Theorem**: a degenerate transition that always
returns `.error` NEVER satisfies `StatefulFailClosedLaw`. -/
theorem StatefulFailClosedLaw.rejects_always_error {State In Err Out : Type}
    (law : StatefulFailClosedLaw State In Err Out) (err : Err)
    (hStub : ∀ s x, (law.step s x).2 = .error err) : False := by
  rcases (law.nominal_preserves law.witnessState law.witnessNominal
      law.witnessState_inv law.witnessNominal_ok).2 with ⟨y, hOk⟩
  rw [hStub] at hOk
  cases hOk

end LeanPoo.Business
