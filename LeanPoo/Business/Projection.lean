import LeanPoo.Business.Combinators
import LeanPoo.Quint.Spec
import LeanPoo.Quint.Policy
import LeanPoo.Verification.BackwardSearch
import LeanPoo.Verification.AlgorithmicRefutation

/-!
  Single-Source Projection & Non-SMT Refutation Bridge
  (`LeanPoo.Business.Projection`).

  Connects a single `BusinessSpec` prototype directly into existing `LeanPoo`
  verification engines with zero duplicate dispatchers or evaluators:

  1. **Non-SMT Quint Policy (`strictNonSmtQuintProfile`)**:
     Locks `includeApalache := false` (no Z3 SMT), running strictly on Quint's
     concrete simulator (`sim`) and explicit-state BFS checker (`tlc`).
  2. **Threat-Driven Backward Refutation (`refuteBusinessThreats`)**:
     Projects `spec.threats` directly into `LeanPoo.Verification.backwardSearch`,
     yielding kernel-proved safety disproofs and JSON-exportable `AttackTrace`s.
  3. **Economic Hyperproperty Refutation (`refuteEconomicLaw`)**:
     Projects `EconomicLaw` witnesses into `LeanPoo.Verification.AlgorithmicRefutation`,
     yielding kernel-proved algebraic disproofs and `leanpoo.counterexample.v1` JSON.
  4. **Cross-Service Assume-Guarantee Closure (`checkBusinessClosure`)**:
     Projects `BusinessSpec.toContractNode` into `ContractClosureModel.checkAssumeGuaranteeNodes`.
  5. **Quint Threat-Invariant Projection (`projectThreatInvariants`)**:
     Lowers business threat expressions into `QntSpec.addInvariants` (`¬ threat`)
     while retaining `QntSpec`'s automatic frame-condition coverage proofs.
-/

namespace LeanPoo.Business

open LeanPoo.Quint
open LeanPoo.Verification

/-! ## 1. Strictly Non-SMT Quint Profile (Zero Z3) -/

/-- Preset non-SMT Quint verification profile (`includeApalache := false`) for
concrete simulation (`sim`) and explicit-state BFS (`tlc`). For case-adaptive
multi-backend selection (`sim` / `tlc` / `apalache`) driven dynamically by AI
agents via C3/C4 JSON-POO overlays, see `LeanPoo.Business.Strategy`. -/
def strictNonSmtQuintProfile : QuintPolicyProfile :=
  { name := "business-non-smt"
    includeTest := true
    includeSim := true
    includeTlc := true
    includeApalache := false
    includeMutants := true
    maxSteps := 12
    simSteps := 30
    simSamples := 2000
    mutantSimSteps := 20
    mutantSimSamples := 500
    mutantBackend := "sim" }

theorem strictNonSmtQuintProfile_disables_apalache :
    strictNonSmtQuintProfile.includeApalache = false := rfl

/-! ## 2. Threat-Driven Backward State-Space Refutation -/

/-- Synthesize a shortest concrete `AttackTrace` from `sys.isInit` into any
state triggering one of `spec.threats` using `LeanPoo.Verification.backwardSearch`. -/
def refuteBusinessThreats {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A)
    (sys : BackwardSystem S A)
    (states : List S)
    (maxDepth : Nat)
    (maxExpanded : Nat := 256) : BackwardRefuteResult S A :=
  let badStates := states.filter spec.anyThreatActive
  backwardSearch sys badStates maxDepth maxExpanded

/-- Every `AttackTrace` returned by `refuteBusinessThreats` starts in an initial
state, obeys `sys.stepRel` at every step, and ends in a state where at least
one inherited `ThreatGoal` is active. -/
theorem refuteBusinessThreats_sound {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A)
    (sys : BackwardSystem S A)
    (states : List S)
    (maxDepth maxExpanded : Nat)
    (tr : AttackTrace S A)
    (hRes : refuteBusinessThreats spec sys states maxDepth maxExpanded = .refuted tr) :
    sys.isInit tr.initial = true ∧
      tr.valid sys.stepRel ∧
      spec.anyThreatActive tr.finalState = true := by
  unfold refuteBusinessThreats at hRes
  have ⟨hInit, hValid, hMem⟩ := backwardSearch_sound sys (states.filter spec.anyThreatActive)
    maxDepth maxExpanded _ tr hRes
  have hThreat := (List.mem_filter.mp hMem).2
  exact ⟨hInit, hValid, hThreat⟩

/-- **Constructive Business Threat Refutation**: if `refuteBusinessThreats`
returns `.refuted tr`, then safety (`∀ s, Reachable → anyThreatActive s = false`)
is provably FALSE inside Lean's kernel. -/
theorem refuteBusinessThreats_disproves_safety {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A)
    (sys : BackwardSystem S A)
    (states : List S)
    (maxDepth maxExpanded : Nat)
    (tr : AttackTrace S A)
    (hRes : refuteBusinessThreats spec sys states maxDepth maxExpanded = .refuted tr) :
    ¬ (∀ s, Reachable sys.isInit sys.stepRel s → spec.anyThreatActive s = false) := by
  unfold refuteBusinessThreats at hRes
  apply backwardSearch_refutes_invariant sys (states.filter spec.anyThreatActive)
    (fun s => spec.anyThreatActive s = false) maxDepth maxExpanded _ tr _ hRes
  intro s hs hFalse
  have hTrue := (List.mem_filter.mp hs).2
  rw [hFalse] at hTrue
  cases hTrue

/-! ## 3. Economic / Algebraic Hyperproperty Refutation -/

/-- Search `law.witnesses` for a concrete counterexample violating `law.holds`. -/
def refuteEconomicLaw {Input : Type} (law : EconomicLaw Input) : Option Input :=
  searchCounterexample law.witnesses law.holds

/-- Constructive kernel disproof of an `EconomicLaw`: any witness returned by
`refuteEconomicLaw` disproves `∀ x, law.holds x = true`. -/
theorem refuteEconomicLaw_disproves {Input : Type}
    (law : EconomicLaw Input) (x : Input)
    (hFind : refuteEconomicLaw law = some x) :
    ¬ (∀ a : Input, law.holds a = true) :=
  searchCounterexample_refutes law.witnesses law.holds x hFind

/-- Export a discovered `EconomicLaw` counterexample into the universal
`leanpoo.counterexample.v1` JSON schema for direct runtime / `gerbil-poo` replay. -/
def exportEconomicCounterexample {Input : Type}
    (law : EconomicLaw Input) (x : Input)
    (encodeWitness : Input → Lean.Json)
    (expected actual : Lean.Json)
    (note : String := "") : CounterexampleWitness :=
  { kind := .algebraicLaw
    property := law.name
    witness := encodeWitness x
    expected := expected
    actual := actual
    note := note }

/-! ## 4. Cross-Service Assume-Guarantee Closure Projection -/

/-- Check Assume-Guarantee closure across a ranked list of service contract nodes
against a set of verified passing blocking premises. -/
def checkBusinessClosure (nodes : List ContractNodeSpec)
    (dischargedPremises : List String) : List (String × String) :=
  checkAssumeGuaranteeNodes nodes dischargedPremises

/-- All premises guaranteed by at least one node in `nodes`. -/
def allGuaranteedPremises (nodes : List ContractNodeSpec) : List String :=
  nodes.flatMap fun n => n.guarantees

/-- Open assume-guarantee boundary frontier (`Assumes \ Guarantees`): returns
every `(node.id, assumption)` required by a contract node that is not
discharged by any node's `guarantees` in `nodes`. Every returned pair represents
an external environment obligation lying outside the composed proof scope. -/
def openAssumptions (nodes : List ContractNodeSpec) : List (String × String) :=
  let backed := allGuaranteedPremises nodes
  nodes.flatMap fun n =>
    (n.assumes.filter fun a => !(backed.contains a)).map fun a => (n.id, a)

/-- Exact completeness of `openAssumptions`: the open frontier is empty if and
only if every assumption of every contract node is discharged by some node's
`guarantees`. -/
theorem openAssumptions_empty_iff (nodes : List ContractNodeSpec) :
    openAssumptions nodes = [] ↔
      ∀ n ∈ nodes, ∀ a ∈ n.assumes, ∃ m ∈ nodes, a ∈ m.guarantees := by
  unfold openAssumptions allGuaranteedPremises
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro hEmpty n hn a ha
    cases hC : (nodes.flatMap fun m => m.guarantees).contains a
    · exfalso
      apply hEmpty (n.id, a)
      dsimp only
      rw [List.mem_flatMap]
      refine ⟨n, hn, ?_⟩
      rw [List.mem_map]
      refine ⟨a, ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨ha, ?_⟩
      rw [hC]; rfl
    · have hMem : a ∈ nodes.flatMap fun m => m.guarantees := by
        simpa [List.contains_iff_mem] using hC
      exact List.mem_flatMap.mp hMem
  · intro hAll pair hMem
    dsimp only at hMem
    rw [List.mem_flatMap] at hMem
    rcases hMem with ⟨n, hn, hMap⟩
    rw [List.mem_map] at hMap
    rcases hMap with ⟨a, hFilt, _⟩
    rw [List.mem_filter] at hFilt
    rcases hFilt with ⟨ha, hNotBacked⟩
    have hMemBacked : a ∈ nodes.flatMap fun m => m.guarantees :=
      List.mem_flatMap.mpr (hAll n hn a ha)
    have hContains : (nodes.flatMap fun m => m.guarantees).contains a = true :=
      List.contains_iff_mem.mpr hMemBacked
    rw [hContains] at hNotBacked
    cases hNotBacked

/-! ## 5. Quint Specification Threat-Invariant Projection -/

/-- Lower named business threat predicates `(threatName, attackExpr)` into
negated Quint safety invariants (`!attackExpr`) via `QntSpec.addInvariants`,
retaining `QntSpec`'s automatic frame-condition coverage (`frameVars_cover_all_vars`). -/
def projectThreatInvariants (threats : List (String × QntExpr)) : QntSpec.Mixin :=
  QntSpec.addInvariants (threats.map fun (name, attackExpr) =>
    { name := s!"no_{name}", expr := QntExpr.not attackExpr })

theorem projectThreatInvariants_preserves_vars
    (threats : List (String × QntExpr)) (spec : QntSpec) :
    (QntSpec.stack [projectThreatInvariants threats] spec).vars = spec.vars := rfl

end LeanPoo.Business
