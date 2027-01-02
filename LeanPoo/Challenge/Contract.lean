/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Top-Level Prototype-Extensible Challenge Contract (`LeanPoo.Challenge.Contract`).

  Dual to `LeanPoo.Proof`: whereas `LeanPoo.Proof` constructs forward soundness
  and refinement certificates, `LeanPoo.Challenge` composes open adversarial
  challenges against both program design and specification/proof itself as a
  first-class open-recursive POO prototype (`self [...]`) built on
  `LeanPoo.Prototype.Proto` and `LeanPoo.Object.MOP.stackProto`:

  - Open JSON-extensible search budget (`Budget`: arbitrary `maxDepth`,
    `maxExpanded`, and free-form `Lean.Data.Json` parameters — no closed
    hardcoded tier enum).
  - Open stage contract (`Stage Target`: arbitrary stage name, category string,
    optional `sealed` lock, and `Budget → Target → Verdict` evaluator — no
    closed hardcoded stage-kind enum).
  - Fail-closed structured `Verdict` with open `rejected` extensibility.
  - Monotonic sealed-stage extension (`sealedExtend`) guaranteeing that no child
    prototype can strip sealed anti-translator contracts or lower budget floors.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import Lean.Data.Json
import LeanPoo.Prototype.MVP
import LeanPoo.Quint.Config
import LeanPoo.Verification.ContractClosureModel

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Prototype
open LeanPoo.Quint.Orchestrator

/-! ## 1. Open Search Budget & JSON Parameters -/

/-- Open exploration budget passed to every challenge stage.
Instead of a closed depth enum with hardcoded constants, callers and agents
specify arbitrary `maxDepth`, `maxExpanded`, and open `Lean.Data.Json` `params`
that individual prototypes inspect dynamically. -/
structure Budget where
  maxDepth : Nat := 8
  maxExpanded : Nat := 256
  params : Json := Json.mkObj []

/-- Pointwise monotonic join of two budgets: floors can only rise, and overlay
JSON object keys merge on top of inherited `params`. Non-object overlay `params`
never wipe an inherited JSON object. -/
def Budget.join (base overlay : Budget) : Budget :=
  let mergedParams :=
    match base.params, overlay.params with
    | .obj b, .obj o =>
        let updated := o.toList.foldl (fun acc (k, v) =>
          (acc.filter fun kv => kv.1 != k) ++ [(k, v)]) b.toList
        Json.mkObj updated
    | .obj b, _ => .obj b
    | _, other => other
  { maxDepth := max base.maxDepth overlay.maxDepth
    maxExpanded := max base.maxExpanded overlay.maxExpanded
    params := mergedParams }

instance : Lean.ToJson Budget where
  toJson b :=
    Json.mkObj
      [ ("maxDepth", Lean.toJson b.maxDepth),
        ("maxExpanded", Lean.toJson b.maxExpanded),
        ("params", b.params) ]

theorem Budget.join_ge_left (a b : Budget) :
    a.maxDepth ≤ (Budget.join a b).maxDepth ∧
      a.maxExpanded ≤ (Budget.join a b).maxExpanded :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩

theorem Budget.join_ge_right (a b : Budget) :
    b.maxDepth ≤ (Budget.join a b).maxDepth ∧
      b.maxExpanded ≤ (Budget.join a b).maxExpanded :=
  ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩

/-- Non-object overlay `params` cannot overwrite an inherited JSON object. -/
theorem Budget.join_preserves_base_obj_on_non_obj
    (b : Std.TreeMap.Raw String Json compare) (d1 e1 d2 e2 : Nat)
    (v : Json) (hNotObj : ∀ o, v ≠ .obj o) :
    (Budget.join { maxDepth := d1, maxExpanded := e1, params := .obj b }
      { maxDepth := d2, maxExpanded := e2, params := v }).params = .obj b := by
  unfold Budget.join
  cases v with
  | obj o => exact False.elim (hNotObj o rfl)
  | null => rfl
  | bool _ => rfl
  | num _ => rfl
  | str _ => rfl
  | arr _ => rfl

/-! ## 2. Open Fail-Closed Challenge Verdicts & Reports -/

/-- Fail-closed verdict returned by a single challenge stage.
Core failure modes (`refuted`, `vacuous`, `translatorTrap`, `openGap`) sit
alongside an open `rejected kind reason evidence` constructor so agents and
downstream domains can introduce arbitrary new challenge categories freely. -/
inductive Verdict where
  | passed (evidence : Json)
  | refuted (property : String) (counterexample : Json)
  | vacuous (reason : String)
  | translatorTrap (reason : String) (survivingMutants : List String)
  | openGap (gaps : List String)
  | rejected (kind : String) (reason : String) (evidence : Json)

/-- Only `.passed` counts as a passing challenge outcome. -/
def Verdict.isPassed : Verdict → Bool
  | .passed _ => true
  | _         => false

def Verdict.statusTag : Verdict → String
  | .passed _           => "passed"
  | .refuted _ _        => "refuted"
  | .vacuous _          => "vacuous"
  | .translatorTrap _ _ => "translator-trap"
  | .openGap _          => "open-gap"
  | .rejected k _ _     => k

instance : Lean.ToJson Verdict where
  toJson
    | .passed ev =>
        Json.mkObj [("status", .str "passed"), ("evidence", ev)]
    | .refuted prop cex =>
        Json.mkObj [("status", .str "refuted"), ("property", .str prop), ("counterexample", cex)]
    | .vacuous reason =>
        Json.mkObj [("status", .str "vacuous"), ("reason", .str reason)]
    | .translatorTrap reason survivors =>
        Json.mkObj
          [ ("status", .str "translator-trap"),
            ("reason", .str reason),
            ("survivingMutants", .arr (survivors.map Json.str).toArray) ]
    | .openGap gaps =>
        Json.mkObj
          [ ("status", .str "open-gap"),
            ("gaps", .arr (gaps.map Json.str).toArray) ]
    | .rejected kind reason ev =>
        Json.mkObj
          [ ("status", .str kind),
            ("reason", .str reason),
            ("evidence", ev) ]

/-- Recorded outcome of running one named challenge stage. -/
structure StageResult where
  name : String
  category : String
  sealed : Bool
  verdict : Verdict

instance : Lean.ToJson StageResult where
  toJson r :=
    Json.mkObj
      [ ("name", .str r.name),
        ("category", .str r.category),
        ("sealed", .bool r.sealed),
        ("verdict", Lean.toJson r.verdict) ]

/-- Complete audit report produced by executing a composed `Pipeline`. -/
structure Report where
  pipelineName : String
  budget : Budget
  results : List StageResult
  overallPassed : Bool
  tags : List String := []

/-- Canonical schema identifier for top-level challenge reports. -/
def reportSchema : String := "leanpoo.challenge.report.v1"

instance : Lean.ToJson Report where
  toJson rep :=
    Json.mkObj
      [ ("schema", .str reportSchema),
        ("pipeline", .str rep.pipelineName),
        ("budget", Lean.toJson rep.budget),
        ("overallPassed", .bool rep.overallPassed),
        ("tags", .arr (rep.tags.map Json.str).toArray),
        ("stageCount", Lean.toJson rep.results.length),
        ("failedStages", .arr ((rep.results.filter fun r => !r.verdict.isPassed).map fun r => Json.str r.name).toArray),
        ("results", .arr (rep.results.map Lean.toJson).toArray) ]

/-! ## 3. Open Prototype-Extensible Pipeline (`self [...]`) -/

/-- One modular challenge stage over an arbitrary `Target` type.
Receives the late-bound `Budget` from the final composed `self` pipeline. -/
structure Stage (Target : Type) where
  name : String
  category : String := "challenge"
  sealed : Bool := false
  run : Budget → Target → Verdict

/-- Top-level composable challenge & refutation pipeline modeled as an open
POO prototype object. -/
structure Pipeline (Target : Type) where
  name : String := "challenge-pipeline"
  budget : Budget := {}
  stages : List (Stage Target) := []
  quintConfig : OrchestratorConfig := {}
  tags : List String := []

/-- Open-recursive POO prototype mixin over `Pipeline Target`:
`Mixin Target = self → inherited → result`. -/
abbrev Mixin (Target : Type) :=
  Prototype.Proto (Pipeline Target) (Pipeline Target) (Pipeline Target)

/-- Insert or replace a stage by name while refusing to replace or unseal an
existing `sealed` stage. -/
def upsertStage {Target : Type} (stages : List (Stage Target))
    (st : Stage Target) : List (Stage Target) :=
  match stages with
  | [] => [st]
  | hd :: tl =>
      if hd.name == st.name then
        if hd.sealed then hd :: tl else st :: tl
      else
        hd :: upsertStage tl st

/-- Ensure every `sealed` stage from `baseStages` remains present identically
in `candidate`, preventing any child prototype from stripping OR spoofing a
sealed stage by reusing its name with a weaker evaluator. -/
def preserveSealedStages {Target : Type}
    (baseStages candidate : List (Stage Target)) : List (Stage Target) :=
  let sealedBase := baseStages.filter fun s => s.sealed
  let unsealedCandidate := candidate.filter fun c =>
    !(sealedBase.any fun s => s.name == c.name)
  sealedBase ++ unsealedCandidate

/-- Direct POO prototype stack composition (`self [...]`), definitionally
identical to `LeanPoo.Object.MOP.stackProto`. -/
def build {Target : Type} (base : Pipeline Target)
    (protos : List (Mixin Target)) : Pipeline Target :=
  (protos.foldr Prototype.compose Prototype.identity) base base

/-- Monotonic sealed prototype extension (`self [...]`) that:
1. Composes `protos` on top of `base` via late-bound `MOP.stackProto`;
2. Re-anchors every `sealed` stage from `base` so no child prototype can ever
   strip a mandatory anti-translator or refutation contract;
3. Enforces monotonic non-decreasing floors on `budget.maxDepth` and
   `budget.maxExpanded`. -/
def sealedExtend {Target : Type} (base : Pipeline Target)
    (protos : List (Mixin Target)) : Pipeline Target :=
  let raw := build base protos
  { raw with
    stages := preserveSealedStages base.stages raw.stages
    budget :=
      { raw.budget with
        maxDepth := max base.budget.maxDepth raw.budget.maxDepth
        maxExpanded := max base.budget.maxExpanded raw.budget.maxExpanded } }

/-- Execute all challenge stages in `p` against `target` and aggregate a
fail-closed `Report` (empty stage lists fail closed as well). -/
def Pipeline.run {Target : Type} (p : Pipeline Target) (target : Target) : Report :=
  let res := p.stages.map fun st =>
    { name := st.name
      category := st.category
      sealed := st.sealed
      verdict := st.run p.budget target }
  { pipelineName := p.name
    budget := p.budget
    results := res
    overallPassed := !res.isEmpty && res.all (fun r => r.verdict.isPassed)
    tags := p.tags }

/-! ## 4. Kernel-Proved Monotonicity & Fail-Closed Soundness Theorems -/

theorem build_nil {Target : Type} (base : Pipeline Target) :
    build base [] = base := rfl

theorem build_singleton {Target : Type} (base : Pipeline Target) (m : Mixin Target) :
    build base [m] = m base base := rfl

/-- **Exact Sealed-Stage Preservation**: every `sealed` stage in `baseStages`
is preserved identically (exact evaluator, not merely by name) in
`preserveSealedStages baseStages candidate`. -/
theorem preserveSealedStages_mem_exact {Target : Type}
    (baseStages candidate : List (Stage Target)) (st : Stage Target)
    (hMem : st ∈ baseStages) (hSealed : st.sealed = true) :
    st ∈ preserveSealedStages baseStages candidate := by
  unfold preserveSealedStages
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨hMem, hSealed⟩)

theorem preserveSealedStages_mem {Target : Type}
    (baseStages candidate : List (Stage Target)) (st : Stage Target)
    (hMem : st ∈ baseStages) (hSealed : st.sealed = true) :
    ∃ s' ∈ preserveSealedStages baseStages candidate, s'.name = st.name :=
  ⟨st, preserveSealedStages_mem_exact baseStages candidate st hMem hSealed, rfl⟩

/-- **Exact Monotonic Sealed-Contract Preservation**: extending `base` with ANY
arbitrary prototype stack `protos` via `sealedExtend` preserves every `sealed`
stage of `base` with its exact original evaluator (blocking name spoofing). -/
theorem sealedExtend_preserves_sealed_exact {Target : Type}
    (base : Pipeline Target) (protos : List (Mixin Target))
    (st : Stage Target) (hMem : st ∈ base.stages) (hSealed : st.sealed = true) :
    st ∈ (sealedExtend base protos).stages :=
  preserveSealedStages_mem_exact base.stages (build base protos).stages st hMem hSealed

/-- **Monotonic Sealed-Contract Preservation**: extending `base` with ANY
arbitrary prototype stack `protos` via `sealedExtend` preserves every `sealed`
stage of `base`. -/
theorem sealedExtend_preserves_sealed {Target : Type}
    (base : Pipeline Target) (protos : List (Mixin Target))
    (st : Stage Target) (hMem : st ∈ base.stages) (hSealed : st.sealed = true) :
    ∃ s' ∈ (sealedExtend base protos).stages, s'.name = st.name :=
  preserveSealedStages_mem base.stages (build base protos).stages st hMem hSealed

/-- **Monotonic Budget Floor Preservation**: `sealedExtend` can never lower
`budget.maxDepth` or `budget.maxExpanded` below `base`. -/
theorem sealedExtend_monotone_budget {Target : Type}
    (base : Pipeline Target) (protos : List (Mixin Target)) :
    base.budget.maxDepth ≤ (sealedExtend base protos).budget.maxDepth ∧
      base.budget.maxExpanded ≤ (sealedExtend base protos).budget.maxExpanded := by
  unfold sealedExtend
  exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩

/-- **Empty Pipeline Fails Closed**: a pipeline with zero challenge stages can
never claim `overallPassed = true`. -/
theorem run_empty_fails_closed {Target : Type}
    (p : Pipeline Target) (target : Target) (hEmpty : p.stages = []) :
    (p.run target).overallPassed = false := by
  unfold Pipeline.run
  simp [hEmpty]

/-- **Fail-Closed Conjunction Theorem**: if ANY stage in `p.stages` returns a
non-passing verdict on `target`, the overall report MUST fail closed
(`overallPassed = false`). -/
theorem run_rejects_failing_stage {Target : Type}
    (p : Pipeline Target) (target : Target) (st : Stage Target)
    (hMem : st ∈ p.stages)
    (hFail : (st.run p.budget target).isPassed = false) :
    (p.run target).overallPassed = false := by
  unfold Pipeline.run
  dsimp only
  let f : Stage Target → StageResult := fun s =>
    { name := s.name
      category := s.category
      sealed := s.sealed
      verdict := s.run p.budget target }
  have hResMem : f st ∈ p.stages.map f := List.mem_map_of_mem hMem
  have hAllFalse : (p.stages.map f).all (fun r => r.verdict.isPassed) = false := by
    rw [List.all_eq_false]
    exact ⟨f st, hResMem, by simp [f, hFail]⟩
  change (!((p.stages.map f).isEmpty) && (p.stages.map f).all (fun r => r.verdict.isPassed)) = false
  rw [hAllFalse, Bool.and_false]

/-- **Soundness of Overall Pass**: if `(p.run target).overallPassed = true`,
then `p.stages` is non-empty and EVERY stage in `p.stages` returned `.passed`. -/
theorem run_passed_implies_all_stages_passed {Target : Type}
    (p : Pipeline Target) (target : Target)
    (hPass : (p.run target).overallPassed = true) :
    p.stages ≠ [] ∧
      ∀ st ∈ p.stages, (st.run p.budget target).isPassed = true := by
  unfold Pipeline.run at hPass
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hPass
  rcases hPass with ⟨hNonEmpty, hAll⟩
  constructor
  · intro hNil
    simp [hNil] at hNonEmpty
  · intro st hMem
    have hResMem :
        ({ name := st.name
           category := st.category
           sealed := st.sealed
           verdict := st.run p.budget target } : StageResult) ∈
        p.stages.map (fun s =>
          { name := s.name
            category := s.category
            sealed := s.sealed
            verdict := s.run p.budget target }) :=
      List.mem_map_of_mem hMem
    exact List.all_eq_true.mp hAll _ hResMem

theorem run_refuted_blocks_pass {Target : Type}
    (p : Pipeline Target) (target : Target) (st : Stage Target)
    (prop : String) (cex : Json)
    (hMem : st ∈ p.stages)
    (hRef : st.run p.budget target = .refuted prop cex) :
    (p.run target).overallPassed = false :=
  run_rejects_failing_stage p target st hMem (by simp [hRef, Verdict.isPassed])

theorem run_vacuous_blocks_pass {Target : Type}
    (p : Pipeline Target) (target : Target) (st : Stage Target)
    (reason : String)
    (hMem : st ∈ p.stages)
    (hVac : st.run p.budget target = .vacuous reason) :
    (p.run target).overallPassed = false :=
  run_rejects_failing_stage p target st hMem (by simp [hVac, Verdict.isPassed])

theorem run_translatorTrap_blocks_pass {Target : Type}
    (p : Pipeline Target) (target : Target) (st : Stage Target)
    (reason : String) (survivors : List String)
    (hMem : st ∈ p.stages)
    (hTrap : st.run p.budget target = .translatorTrap reason survivors) :
    (p.run target).overallPassed = false :=
  run_rejects_failing_stage p target st hMem (by simp [hTrap, Verdict.isPassed])

theorem run_openGap_blocks_pass {Target : Type}
    (p : Pipeline Target) (target : Target) (st : Stage Target)
    (gaps : List String)
    (hMem : st ∈ p.stages)
    (hGap : st.run p.budget target = .openGap gaps) :
    (p.run target).overallPassed = false :=
  run_rejects_failing_stage p target st hMem (by simp [hGap, Verdict.isPassed])

theorem run_rejected_blocks_pass {Target : Type}
    (p : Pipeline Target) (target : Target) (st : Stage Target)
    (kind reason : String) (ev : Json)
    (hMem : st ∈ p.stages)
    (hRej : st.run p.budget target = .rejected kind reason ev) :
    (p.run target).overallPassed = false :=
  run_rejects_failing_stage p target st hMem (by simp [hRej, Verdict.isPassed])

/-- One semantic mutant challenging whether a specification/oracle actually
catches injected design flaws (anti-translator verification). -/
structure MutantProbe where
  name : String
  mandatory : Bool := true
  killed : Bool
  detail : String := ""
  deriving DecidableEq, Repr

/-- One host-code callsite-guard check binding formal preconditions to concrete
host source text (e.g. Scheme, C, Rust). -/
structure HostGuardProbe where
  label : String
  spec : LeanPoo.Verification.CallsiteGuardSpec
  sourceText : String
  filePath : String := "<host>"
  deriving DecidableEq, Repr

/-- Open POO prototype mixin appending or updating a stage via `upsertStage`. -/
def addStage {Target : Type} (st : Stage Target) : Mixin Target :=
  fun _ inherited => { inherited with stages := upsertStage inherited.stages st }

/-- **Anti-Spoofing Monotonicity Theorem**: if any `sealed` stage `st` of `base`
fails on `target` at the extended budget, then NO prototype stack `protos`
(even one attempting to drop or spoof `st.name` with a fake passing stage) can
ever make `(sealedExtend base protos).run target` pass. -/
theorem sealedExtend_cannot_mask_sealed_failure {Target : Type}
    (base : Pipeline Target) (protos : List (Mixin Target))
    (target : Target) (st : Stage Target)
    (hMem : st ∈ base.stages) (hSealed : st.sealed = true)
    (hFail : (st.run (sealedExtend base protos).budget target).isPassed = false) :
    ((sealedExtend base protos).run target).overallPassed = false :=
  run_rejects_failing_stage (sealedExtend base protos) target st
    (sealedExtend_preserves_sealed_exact base protos st hMem hSealed)
    hFail

end LeanPoo.Challenge
