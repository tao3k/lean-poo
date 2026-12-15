import Lean.Data.Json
import LeanPoo.Functional.EmpiricalRefutation
import LeanPoo.Verification.ConformanceModel

/-!
  Kernel-Verified Algorithmic, Optimization & Theoretical Counterexample Synthesis
  (`LeanPoo.Verification.AlgorithmicRefutation`).

  Extends `LeanPoo.Verification` beyond security/state-machine attack surfaces to
  general algorithmic, optimization, and theoretical formal verification:

  1. **Optimization Refinement Refutation (`refuteOptimization`)**: compares a
     reference algorithm `spec` against an optimized/fast-path/compressed/lowered
     implementation `opt` under an equivalence or tolerance relation `equiv`,
     producing a kernel-checked disproof `¬ (∀ x, equiv x (spec x) (opt x) = true)`
     when an optimization breaks soundness.
  2. **Theoretical Cost / Energy / Latency Bound Refutation (`refuteCostDomination`)**:
     constructively disproves false dominance claims (`optCost x ≤ baseCost x`)
     under precondition `pre`, synthesizing concrete no-go counterexamples (e.g.,
     energy regression below an amortization knee).
  3. **Algebraic Law & Tightness Refutation (`refuteMonotonicity`, `refuteBinaryLaw`,
     `refuteCommutativity`, `refuteAssociativity`)**: constructively disproves
     broken algebraic/monotonicity assumptions or weakened preconditions, proving
     that preconditions are tight and non-redundant.
  4. **Universal Language-Agnostic Counterexample Witness (`leanpoo.counterexample.v1`)**:
     serializes any synthesized algorithmic/optimization/theoretical counterexample
     to JSON for live replay against real production code in any language, and
     links Lean proofs with on-disk `.qnt` specifications (`QuintAlgorithmicLink`).

  Every soundness theorem is proved strictly inside the Lean kernel
  (`0 sorryAx`, `0 native_decide`).
-/

namespace LeanPoo.Verification

open LeanPoo.Functional.EmpiricalRefutation

/-! ## 1. Universal Counterexample Witness Schema (`leanpoo.counterexample.v1`) -/

/-- Classification of an algorithmic, optimization, or theoretical counterexample. -/
inductive CounterexampleKind where
  | optimizationRefinement
  | algebraicLaw
  | theoreticalBound
  | algorithmicConvergence
  deriving DecidableEq, Repr

/-- Canonical wire tag for `CounterexampleKind`. -/
def CounterexampleKind.tag : CounterexampleKind → String
  | .optimizationRefinement => "optimization-refinement"
  | .algebraicLaw => "algebraic-law"
  | .theoreticalBound => "theoretical-bound"
  | .algorithmicConvergence => "algorithmic-convergence"

/-- Parse a wire tag into a `CounterexampleKind`. -/
def CounterexampleKind.fromTag? : String → Option CounterexampleKind
  | "optimization-refinement" => some .optimizationRefinement
  | "algebraic-law" => some .algebraicLaw
  | "theoretical-bound" => some .theoreticalBound
  | "algorithmic-convergence" => some .algorithmicConvergence
  | _ => none

/-- Map a `CounterexampleKind` to its kernel `AdversarialProbeKind`. -/
def CounterexampleKind.toProbeKind : CounterexampleKind → AdversarialProbeKind
  | .optimizationRefinement => .optimizationRefinement
  | .algebraicLaw => .algebraicLaw
  | .theoreticalBound => .theoreticalBound
  | .algorithmicConvergence => .theoreticalBound

theorem CounterexampleKind.fromTag_tag (k : CounterexampleKind) :
    CounterexampleKind.fromTag? k.tag = some k := by
  cases k <;> rfl

/-- Universal language-agnostic counterexample witness emitted by Lean
algorithmic/optimization/theoretical refuters and replayed against real code. -/
structure CounterexampleWitness where
  kind : CounterexampleKind
  property : String
  witness : Lean.Json
  expected : Lean.Json
  actual : Lean.Json
  note : String := ""

/-- Canonical schema tag for universal algorithmic/theoretical counterexamples. -/
def counterexampleWitnessSchema : String := "leanpoo.counterexample.v1"

/-- Serialize a `CounterexampleWitness` to universal JSON (`leanpoo.counterexample.v1`). -/
def CounterexampleWitness.toJson (w : CounterexampleWitness) : Lean.Json :=
  Lean.Json.mkObj
    [ ("schema", Lean.Json.str counterexampleWitnessSchema)
    , ("kind", Lean.Json.str w.kind.tag)
    , ("property", Lean.Json.str w.property)
    , ("witness", w.witness)
    , ("expected", w.expected)
    , ("actual", w.actual)
    , ("note", Lean.Json.str w.note)
    ]

/-- Render a `CounterexampleWitness` as pretty-printed JSON text. -/
def CounterexampleWitness.toJsonString (w : CounterexampleWitness) : String :=
  w.toJson.pretty 2

/-- Parse a `CounterexampleWitness` from JSON (fail-closed on wrong schema or kind). -/
def CounterexampleWitness.fromJson? (j : Lean.Json) : Option CounterexampleWitness :=
  match j.getObjValAs? String "schema",
        j.getObjValAs? String "kind",
        j.getObjValAs? String "property",
        j.getObjVal? "witness",
        j.getObjVal? "expected",
        j.getObjVal? "actual" with
  | .ok sch, .ok kStr, .ok prop, .ok wit, .ok exp, .ok act =>
      if sch != counterexampleWitnessSchema || prop.isEmpty then
        none
      else
        match CounterexampleKind.fromTag? kStr with
        | none => none
        | some k =>
            let note :=
              match j.getObjValAs? String "note" with
              | .ok s => s
              | .error _ => ""
            some { kind := k, property := prop, witness := wit,
                   expected := exp, actual := act, note := note }
  | _, _, _, _, _, _ => none

/-- Convert a `CounterexampleWitness` into a kernel `AdversarialProbe`. -/
def CounterexampleWitness.toAdversarialProbe (w : CounterexampleWitness)
    (probeId : String) (expectRejected : Bool := true) : AdversarialProbe :=
  { probeId := probeId
    kind := w.kind.toProbeKind
    expectedRejection := expectRejected }

/-- Pure schema+kind tag dispatcher to `AdversarialProbeKind`. -/
def detectWitnessProbeKindTag (schemaTag kindTag : String) : AdversarialProbeKind :=
  if schemaTag == counterexampleWitnessSchema then
    match CounterexampleKind.fromTag? kindTag with
    | some k => k.toProbeKind
    | none => .backwardRefutation
  else
    .backwardRefutation

/-- Inspect any parsed JSON witness (`leanpoo.counterexample.v1` or
`leanpoo.attack-trace.v1`) and resolve its exact `AdversarialProbeKind`. -/
def detectWitnessProbeKind (j : Lean.Json) : AdversarialProbeKind :=
  match j.getObjValAs? String "schema", j.getObjValAs? String "kind" with
  | .ok sch, .ok kStr => detectWitnessProbeKindTag sch kStr
  | _, _ => .backwardRefutation

/-- Every `CounterexampleKind` wire tag under `leanpoo.counterexample.v1` resolves
to its exact kernel `AdversarialProbeKind`. -/
theorem detectWitnessProbeKindTag_counterexample (k : CounterexampleKind) :
    detectWitnessProbeKindTag counterexampleWitnessSchema k.tag = k.toProbeKind := by
  cases k <;> rfl

/-! ## 2. General Constructive Counterexample Search & Soundness -/

/-- Search a finite candidate list for any witness falsifying `prop`. -/
def searchCounterexample {α : Type} (candidates : List α) (prop : α → Bool) : Option α :=
  candidates.find? fun x => !prop x

/-- Any witness returned by `searchCounterexample` belongs to `candidates` and
genuinely falsifies `prop`. -/
theorem searchCounterexample_mem {α : Type} (candidates : List α) (prop : α → Bool) (x : α)
    (hFind : searchCounterexample candidates prop = some x) :
    x ∈ candidates ∧ prop x = false := by
  unfold searchCounterexample at hFind
  have hMem := List.mem_of_find?_eq_some hFind
  have hPred := List.find?_some hFind
  exact ⟨hMem, by simpa using hPred⟩

/-- Constructive kernel refutation: whenever `searchCounterexample` returns `some x`,
the universal claim `∀ a, prop a = true` is strictly disproved inside Lean's kernel. -/
theorem searchCounterexample_refutes {α : Type} (candidates : List α) (prop : α → Bool) (x : α)
    (hFind : searchCounterexample candidates prop = some x) :
    ¬ (∀ a : α, prop a = true) := by
  intro hAll
  have hFalse := (searchCounterexample_mem candidates prop x hFind).2
  have hTrue := hAll x
  rw [hTrue] at hFalse
  cases hFalse

/-- Bounded completeness: if `searchCounterexample` returns `none`, every candidate
in `candidates` satisfies `prop`. -/
theorem searchCounterexample_none_complete {α : Type} (candidates : List α) (prop : α → Bool)
    (hNone : searchCounterexample candidates prop = none) :
    ∀ a ∈ candidates, prop a = true := by
  intro a hMem
  unfold searchCounterexample at hNone
  have hNot := List.find?_eq_none.mp hNone a hMem
  cases hP : prop a with
  | true => rfl
  | false => simp [hP] at hNot

/-! ## 3. Optimization Refinement Refutation (`refuteOptimization`) -/

/-- Search for a concrete input `x` where an optimized algorithm `opt` diverges
from the reference specification `spec` under equivalence/tolerance `equiv`. -/
def refuteOptimization {α β : Type} (candidates : List α)
    (spec opt : α → β) (equiv : α → β → β → Bool) : Option α :=
  searchCounterexample candidates fun x => equiv x (spec x) (opt x)

/-- Constructive optimization disproof: any witness found by `refuteOptimization`
kernel-proves `¬ (∀ x, equiv x (spec x) (opt x) = true)`. -/
theorem refuteOptimization_disproves {α β : Type} (candidates : List α)
    (spec opt : α → β) (equiv : α → β → β → Bool) (x : α)
    (hFind : refuteOptimization candidates spec opt equiv = some x) :
    ¬ (∀ a : α, equiv a (spec a) (opt a) = true) :=
  searchCounterexample_refutes candidates (fun a => equiv a (spec a) (opt a)) x hFind

/-- Export an optimization refinement counterexample directly to a universal
`CounterexampleWitness` JSON object for real-code replay. -/
def exportOptimizationCounterexample {α β : Type}
    (property : String) (x : α) (spec opt : α → β)
    (encodeIn : α → Lean.Json) (encodeOut : β → Lean.Json)
    (note : String := "") : CounterexampleWitness :=
  { kind := .optimizationRefinement
    property := property
    witness := encodeIn x
    expected := encodeOut (spec x)
    actual := encodeOut (opt x)
    note := note }

/-! ## 4. Theoretical Cost / Energy / Latency Bound Refutation -/

/-- Search for a valid input (`pre x = true`) where an optimized/proposed path
regresses cost (`optCost x > baseCost x`) instead of dominating `baseCost`. -/
def refuteCostDomination {α : Type} (candidates : List α)
    (pre : α → Bool) (optCost baseCost : α → Nat) : Option α :=
  searchCounterexample candidates fun x => !pre x || decide (optCost x ≤ baseCost x)

/-- Constructive no-go disproof: any witness returned by `refuteCostDomination`
satisfies `pre x = true` and `baseCost x < optCost x`, disproving universal cost
domination `∀ a, pre a = true → optCost a ≤ baseCost a`. -/
theorem refuteCostDomination_witness {α : Type} (candidates : List α)
    (pre : α → Bool) (optCost baseCost : α → Nat) (x : α)
    (hFind : refuteCostDomination candidates pre optCost baseCost = some x) :
    pre x = true ∧ baseCost x < optCost x := by
  have hFalse := (searchCounterexample_mem candidates
    (fun a => !pre a || decide (optCost a ≤ baseCost a)) x hFind).2
  cases hPre : pre x with
  | false => simp [hPre] at hFalse
  | true =>
      simp [hPre] at hFalse
      exact ⟨rfl, hFalse⟩

theorem refuteCostDomination_disproves {α : Type} (candidates : List α)
    (pre : α → Bool) (optCost baseCost : α → Nat) (x : α)
    (hFind : refuteCostDomination candidates pre optCost baseCost = some x) :
    ¬ (∀ a : α, pre a = true → optCost a ≤ baseCost a) := by
  intro hDom
  have ⟨hPre, hGt⟩ := refuteCostDomination_witness candidates pre optCost baseCost x hFind
  exact Nat.not_lt_of_ge (hDom x hPre) hGt

/-- Export a theoretical cost/energy/latency bound counterexample to JSON. -/
def exportCostDominationCounterexample {α : Type}
    (property : String) (x : α) (optCost baseCost : α → Nat)
    (encodeIn : α → Lean.Json) (note : String := "") : CounterexampleWitness :=
  { kind := .theoreticalBound
    property := property
    witness := encodeIn x
    expected := Lean.Json.mkObj [("maxAllowedCost", Lean.Json.num (baseCost x))]
    actual := Lean.Json.mkObj [("observedOptCost", Lean.Json.num (optCost x))]
    note := note }

/-! ## 5. Algebraic Law & Monotonicity Refutation (Tightness Proofs) -/

/-- Search pairs `(x, y)` for a monotonicity violation (`leIn x y` yet `¬ leOut (f x) (f y)`). -/
def refuteMonotonicity {α β : Type} (pairs : List (α × α))
    (leIn : α → α → Bool) (leOut : β → β → Bool) (f : α → β) : Option (α × α) :=
  searchCounterexample pairs fun p => !leIn p.1 p.2 || leOut (f p.1) (f p.2)

theorem refuteMonotonicity_disproves {α β : Type} (pairs : List (α × α))
    (leIn : α → α → Bool) (leOut : β → β → Bool) (f : α → β) (p : α × α)
    (hFind : refuteMonotonicity pairs leIn leOut f = some p) :
    ¬ (∀ x y : α, leIn x y = true → leOut (f x) (f y) = true) := by
  intro hMono
  have hFalse := (searchCounterexample_mem pairs
    (fun q => !leIn q.1 q.2 || leOut (f q.1) (f q.2)) p hFind).2
  cases hIn : leIn p.1 p.2 with
  | false => simp [hIn] at hFalse
  | true =>
      have hOut := hMono p.1 p.2 hIn
      simp [hIn, hOut] at hFalse

/-- Search pairs for a counterexample to any binary algebraic law `law x y`. -/
def refuteBinaryLaw {α : Type} (pairs : List (α × α)) (law : α → α → Bool) : Option (α × α) :=
  searchCounterexample pairs fun p => law p.1 p.2

theorem refuteBinaryLaw_disproves {α : Type} (pairs : List (α × α))
    (law : α → α → Bool) (p : α × α)
    (hFind : refuteBinaryLaw pairs law = some p) :
    ¬ (∀ x y : α, law x y = true) := by
  intro hLaw
  have hFalse := (searchCounterexample_mem pairs (fun q => law q.1 q.2) p hFind).2
  have hTrue := hLaw p.1 p.2
  rw [hTrue] at hFalse
  cases hFalse

/-- Constructively disprove commutativity (`op x y == op y x`) on `pairs`. -/
def refuteCommutativity {α : Type} [BEq α] (pairs : List (α × α)) (op : α → α → α) :
    Option (α × α) :=
  refuteBinaryLaw pairs fun x y => op x y == op y x

theorem refuteCommutativity_disproves {α : Type} [BEq α] (pairs : List (α × α))
    (op : α → α → α) (p : α × α)
    (hFind : refuteCommutativity pairs op = some p) :
    ¬ (∀ x y : α, (op x y == op y x) = true) :=
  refuteBinaryLaw_disproves pairs (fun x y => op x y == op y x) p hFind

/-- Constructively disprove associativity (`op (op x y) z == op x (op y z)`) on `triples`. -/
def refuteAssociativity {α : Type} [BEq α] (triples : List (α × α × α)) (op : α → α → α) :
    Option (α × α × α) :=
  searchCounterexample triples fun t => op (op t.1 t.2.1) t.2.2 == op t.1 (op t.2.1 t.2.2)

theorem refuteAssociativity_disproves {α : Type} [BEq α] (triples : List (α × α × α))
    (op : α → α → α) (t : α × α × α)
    (hFind : refuteAssociativity triples op = some t) :
    ¬ (∀ x y z : α, (op (op x y) z == op x (op y z)) = true) := by
  intro hAssoc
  have hFalse := (searchCounterexample_mem triples
    (fun q => op (op q.1 q.2.1) q.2.2 == op q.1 (op q.2.1 q.2.2)) t hFind).2
  have hTrue := hAssoc t.1 t.2.1 t.2.2
  rw [hTrue] at hFalse
  cases hFalse

/-- Export a broken algebraic law counterexample (e.g., non-commutativity witness) to JSON. -/
def exportAlgebraicCounterexample {α : Type}
    (property : String) (lhs rhs : α)
    (witnessJson : Lean.Json) (encodeVal : α → Lean.Json)
    (note : String := "") : CounterexampleWitness :=
  { kind := .algebraicLaw
    property := property
    witness := witnessJson
    expected := encodeVal lhs
    actual := encodeVal rhs
    note := note }

/-! ## 6. Lean ↔ Quint Joint Algorithmic Verification Linkage -/

/-- Declarative bridge linking a Lean algorithmic/optimization/theoretical proof
and its concrete `CounterexampleWitness` directly to an on-disk Quint `.qnt`
specification (`specPath`, loaded by `LeanPoo.Quint.Loader` without rewriting)
and real production code replay (`replay`). -/
structure QuintAlgorithmicLink where
  linkName : String
  domain : String
  specPath : String
  mainMod : String
  witnessFile : String
  quintGoals : List AdversarialGoalSpec := []
  expectRejected : Bool := true
  deriving DecidableEq, Repr

/-- Well-formedness of a `QuintAlgorithmicLink`: requires non-empty identity,
on-disk `.qnt` path, module name, counterexample witness file, and valid Quint
adversarial/bound goals. -/
def QuintAlgorithmicLink.valid (l : QuintAlgorithmicLink) : Bool :=
  !l.linkName.isEmpty && !l.domain.isEmpty &&
  !l.specPath.isEmpty && !l.mainMod.isEmpty &&
  !l.witnessFile.isEmpty &&
  l.quintGoals.all AdversarialGoalSpec.valid

/-- Derive the language-agnostic `AttackReplaySpec` for replaying the Lean
`CounterexampleWitness` JSON against real production code. -/
def QuintAlgorithmicLink.toReplaySpec (l : QuintAlgorithmicLink)
    (cmd? : Option String := none) (args : List String := []) : AttackReplaySpec :=
  { name := l.linkName
    traceFile := l.witnessFile
    cmd := cmd?
    args := args
    expectRejected := l.expectRejected }

/-- Soundness of link derivation: every valid `QuintAlgorithmicLink` produces a
valid `AttackReplaySpec` when `cmd?` is omitted or non-empty. -/
theorem quintAlgorithmicLink_valid_implies_replay_valid (l : QuintAlgorithmicLink)
    (hValid : l.valid = true) :
    (l.toReplaySpec none []).valid = true := by
  unfold QuintAlgorithmicLink.valid at hValid
  simp only [Bool.and_eq_true] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨hName, _⟩, _⟩, _⟩, hWit⟩, _⟩
  simp [QuintAlgorithmicLink.toReplaySpec, AttackReplaySpec.valid, hName, hWit]

end LeanPoo.Verification
