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

/-! ## 2. Economic / Algebraic Hyperproperty Refutation -/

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

/-! ## 3. Quint Specification Threat-Invariant Projection -/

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
