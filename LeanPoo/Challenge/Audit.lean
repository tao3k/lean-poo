/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open Registry-Driven Audit Orchestration, Boundary Closure & Dynamic JSON-POO
  Prototype Scheduling (`LeanPoo.Challenge.Audit`).

  Extends `LeanPoo.Challenge.Refutation` without hardcoded feature menus or
  closed depth tiers:
  1. `quintEscalation`: validates `QntSpec` coverage and reads Quint/TLC/Apalache
     knobs dynamically from late-bound `self.budget.params`.
  2. `boundaryFrontier`: enforces closed Assume-Guarantee composition
     (`openAssumptions = []`) and host `CallsiteGuardSpec` landings.
  3. `defaultPipeline` (sealed anti-translator core: `non-vacuity`,
     `backward-refute`, `mutation-challenge`) and `fullAuditPipeline`.
  4. `PrototypeRegistry` + `applyJsonConfig`: open registry-driven JSON-POO
     composition where agents pass `"prototypes": [...]` selecting ANY
     built-in or custom-registered prototype names alongside arbitrary
     `"maxDepth"`, `"maxExpanded"`, and `"params": {...}`, while C4
     `jsonCheckedMergeE` enforces `$sealed` and `$min` floors fail-closed.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Challenge.Refutation
import LeanPoo.Verification.JsonProto

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint
open LeanPoo.Quint.Orchestrator

/-! ## 1. Audit Stage Evaluators (`quint-escalation`, `boundary-frontier`) -/

/-- Derive a Quint `OrchestratorConfig` dynamically from `Budget.params`
(falling back to sensible non-SMT defaults when keys are omitted). -/
def orchestratorOfBudget (b : Budget) : OrchestratorConfig :=
  { enableZeroCli := (b.params.getObjValAs? Bool "enableZeroCli").toOption.getD true
    preferRustFuzz := (b.params.getObjValAs? Bool "preferRustFuzz").toOption.getD false
    enableTlcEscalation := (b.params.getObjValAs? Bool "enableTlcEscalation").toOption.getD true
    enableApalacheEscalation := (b.params.getObjValAs? Bool "enableApalacheEscalation").toOption.getD false
    maxSamples := (b.params.getObjValAs? Nat "quintMaxSamples").toOption.getD (max 1000 (b.maxExpanded * 4))
    maxSteps := (b.params.getObjValAs? Nat "quintMaxSteps").toOption.getD (max 12 (b.maxDepth * 2)) }

/-- `quint-escalation` evaluator: validates that an attached `QntSpec` declares
state variables and invariants, and emits the dynamically resolved
`OrchestratorConfig`. -/
def evalQuintEscalation (b : Budget) (target : Target) : Verdict :=
  let plan := orchestratorOfBudget b
  match target.quintSpec? with
  | none =>
      .openGap [s!"target '{target.name}' has no attached QntSpec for multi-backend escalation"]
  | some qspec =>
      if qspec.vars.isEmpty || qspec.invariants.isEmpty then
        .openGap [s!"QntSpec '{qspec.moduleName}' must declare at least one state variable and one invariant"]
      else
        .passed (Json.mkObj
          [ ("moduleName", .str qspec.moduleName),
            ("varCount", Lean.toJson qspec.vars.length),
            ("actionCount", Lean.toJson qspec.actions.length),
            ("invariantCount", Lean.toJson qspec.invariants.length),
            ("orchestratorPlan", Lean.toJson plan) ])

/-- Canonical formatted tag for an unbacked Assume-Guarantee assumption. -/
def formatOpenAssumptionGap (pair : String × String) : String :=
  s!"unbacked-assumption:{pair.1}:{pair.2}"

/-- Collect all open Assume-Guarantee frontier gaps (`Assumes \ Guarantees`)
and failing host `CallsiteGuardSpec` checks for `target`. -/
def collectBoundaryGaps (target : Target) : List String :=
  let agGaps : List String :=
    (openAssumptions target.contractNodes).map formatOpenAssumptionGap
  let guardGaps : List String :=
    target.hostGuards.flatMap fun (g : HostGuardProbe) =>
      (evalCallsiteGuardOnText g.spec g.sourceText).map fun pair =>
        s!"host-guard:{g.label}:{g.filePath}:{pair.1}:{pair.2}"
  agGaps ++ guardGaps

/-- Classify collected boundary gaps into `.passed` or `.openGap`. -/
def verdictOfBoundaryGaps (nodeCount guardCount : Nat) (gaps : List String) : Verdict :=
  match gaps with
  | [] =>
      .passed (Json.mkObj
        [ ("contractNodes", Lean.toJson nodeCount),
          ("hostGuards", Lean.toJson guardCount) ])
  | g :: rest =>
      .openGap (g :: rest)

/-- `boundary-frontier` evaluator: enforces closed Assume-Guarantee composition
and passing host `CallsiteGuardSpec` landings. -/
def evalBoundaryFrontier (_b : Budget) (target : Target) : Verdict :=
  verdictOfBoundaryGaps target.contractNodes.length target.hostGuards.length
    (collectBoundaryGaps target)

/-! ## 2. Audit Stages, Prototypes & Open Prototype Registry -/

def quintEscalationStage : Stage Target :=
  { name := "quint-escalation", category := "multi-backend", sealed := false, run := evalQuintEscalation }

def boundaryFrontierStage : Stage Target :=
  { name := "boundary-frontier", category := "boundary-closure", sealed := false, run := evalBoundaryFrontier }

/-- Quint/TLC Zero-CLI multi-backend escalation prototype (reads late-bound
`self.budget` dynamically to sync `quintConfig`). -/
def quintEscalation : Mixin Target :=
  fun self inherited =>
    { inherited with
      stages := upsertStage inherited.stages quintEscalationStage
      quintConfig := orchestratorOfBudget self.budget }

/-- Assume-Guarantee frontier & host callsite-guard prototype. -/
def boundaryFrontier : Mixin Target := addStage boundaryFrontierStage

/-- Prototype mixin merging budget floors and arbitrary JSON parameters. -/
def withBudget {Target : Type} (b : Budget) : Mixin Target :=
  fun _ inherited => { inherited with budget := Budget.join inherited.budget b }

/-- Prototype mixin attaching a scenario tag. -/
def withTag {Target : Type} (tag : String) : Mixin Target :=
  fun _ inherited => { inherited with tags := inherited.tags ++ [tag] }

/-- Prototype mixin naming the composed pipeline. -/
def withName {Target : Type} (newName : String) : Mixin Target :=
  fun _ inherited => { inherited with name := newName }

/-- **Default Top-Level Challenge Contract**:
Ships with the three sealed anti-translator challenge stages (`non-vacuity`,
`backward-refute`, `mutation-challenge`) so no agent or user can pass a vacuous
spec, a buggy design, or a mechanical 1-to-1 translation. -/
def defaultPipeline : Pipeline Target :=
  { name := "default-challenge-pipeline"
    budget := { maxDepth := 4, maxExpanded := 64 }
    stages := [nonVacuityStage, backwardRefuteStage, mutationChallengeStage]
    quintConfig := {}
    tags := ["anti-translator-core"] }

/-- **Full Multi-Prototype Audit Pipeline**: extends `defaultPipeline` via
`sealedExtend` (`self [...]`) with relational refutation, differential probing,
Quint/TLC escalation, and boundary closure. -/
def fullAuditPipeline : Pipeline Target :=
  sealedExtend defaultPipeline
    [ withName "full-audit-challenge-pipeline",
      withBudget { maxDepth := 14, maxExpanded := 1024 },
      relational,
      differential,
      quintEscalation,
      boundaryFrontier,
      withTag "full-audit" ]

/-- Open association list mapping prototype names to `Mixin Target`s.
Agents and downstream libraries can extend `builtinRegistry` with arbitrary
custom prototypes without modifying `LeanPoo.Challenge`. -/
abbrev PrototypeRegistry (Target : Type) := List (String × Mixin Target)

/-- Built-in semantic prototype registry (extensible via list prepend/append). -/
def builtinRegistry : PrototypeRegistry Target :=
  [ ("non-vacuity", nonVacuity),
    ("backward-refute", backwardRefute),
    ("mutation", mutation),
    ("relational", relational),
    ("differential", differential),
    ("quint-escalation", quintEscalation),
    ("boundary-frontier", boundaryFrontier) ]

/-- Resolve a list of prototype names against an open `PrototypeRegistry`,
failing closed on any unknown name. -/
def lookupPrototypesE {Target : Type} (registry : PrototypeRegistry Target)
    (names : List String) (ctx : String) : Except String (List (Mixin Target)) :=
  names.mapM fun nm =>
    match registry.find? fun kv => kv.1 == nm with
    | some (_, m) => .ok m
    | none => .error s!"{ctx}: unknown prototype '{nm}'"

/-! ## 3. Dynamic C4-Guarded JSON Prototype Scheduling (`Lean.Data.Json`) -/

/-- Default JSON-POO configuration contract for agent-driven dynamic challenge
scheduling. C4 `"$sealed"` locks the anti-translator core invariants, `"$min"`
locks minimum search floors, and `"prototypes"` + `"params"` stay completely
open for agent-chosen prototypes and domain parameters. -/
def defaultConfigJson : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[.str "requireNonVacuity", .str "requireBackwardRefute", .str "requireMutantKill"]),
      ("$min", Json.mkObj
        [ ("maxDepth", .num 4),
          ("maxExpanded", .num 64) ]),
      ("requireNonVacuity", .bool true),
      ("requireBackwardRefute", .bool true),
      ("requireMutantKill", .bool true),
      ("maxDepth", .num 8),
      ("maxExpanded", .num 256),
      ("prototypes", .arr #[]),
      ("params", Json.mkObj []) ]

private def extractStringArray (j : Json) (key : String) : List String :=
  match j.getObjVal? key with
  | .ok (.arr xs) =>
      xs.toList.filterMap fun x =>
        match x with
        | .str s => if s.isEmpty then none else some s
        | _ => none
  | _ => []

/-- Materialize an agent's `Lean.Data.Json` overlay on top of `defaultConfigJson`
under C4 `$sealed`/`$min` enforcement (`jsonCheckedMergeE`), resolve ANY named
prototypes from `registry` (`"prototypes": [...]`), pass arbitrary `"params"`
into `Budget`, and assemble the resulting stack via `sealedExtend`. -/
def applyJsonConfig (base : Pipeline Target := defaultPipeline)
    (overlay : Json)
    (registry : PrototypeRegistry Target := builtinRegistry)
    (ctx : String := "challenge-config") :
    Except String (Pipeline Target) := do
  let merged ← jsonCheckedMergeE defaultConfigJson overlay ctx
  let maxDepth := (merged.getObjValAs? Nat "maxDepth").toOption.getD base.budget.maxDepth
  let maxExpanded := (merged.getObjValAs? Nat "maxExpanded").toOption.getD base.budget.maxExpanded
  let params := (merged.getObjVal? "params").toOption.getD (Json.mkObj [])
  let protoNames := extractStringArray merged "prototypes"
  let chosenProtos ← lookupPrototypesE registry protoNames ctx
  let budgetProto : Mixin Target :=
    withBudget { maxDepth := maxDepth, maxExpanded := maxExpanded, params := params }
  .ok (sealedExtend base (budgetProto :: chosenProtos))

/-! ## 4. Kernel-Proved Audit, Boundary & Non-Bypassability Metatheory -/

private theorem verdictOfBoundaryGaps_nonempty_isPassed_false
    (n1 n2 : Nat) (gaps : List String) (x : String) (hMem : x ∈ gaps) :
    (verdictOfBoundaryGaps n1 n2 gaps).isPassed = false := by
  cases gaps with
  | nil => cases hMem
  | cons _ _ => rfl

/-- Any unbacked assume-guarantee assumption in `target.contractNodes` forces
`boundaryFrontierStage` to fail closed with `.openGap`. -/
theorem boundaryStage_rejects_open_assumption
    (b : Budget) (target : Target)
    (nid asm : String)
    (hOpen : (nid, asm) ∈ openAssumptions target.contractNodes) :
    (boundaryFrontierStage.run b target).isPassed = false :=
  verdictOfBoundaryGaps_nonempty_isPassed_false
    target.contractNodes.length target.hostGuards.length
    (collectBoundaryGaps target)
    (formatOpenAssumptionGap (nid, asm))
    (List.mem_append_left _ (List.mem_map_of_mem hOpen))

/-- **Default Contract Anti-Vacuity Guarantee**: `defaultPipeline` provably
rejects any target with zero passing positive witnesses. -/
theorem defaultPipeline_rejects_vacuous_spec (target : Target)
    (hNone : target.positiveWitnesses.filter (fun kv => kv.2) = []) :
    (defaultPipeline.run target).overallPassed = false :=
  run_rejects_failing_stage defaultPipeline target nonVacuityStage
    (by simp [defaultPipeline])
    (nonVacuityStage_rejects_all_false_witnesses _ target hNone)

/-- **Default Contract Anti-Translator Guarantee**: `defaultPipeline` provably
rejects any target whose semantic mutants achieve zero kills. -/
theorem defaultPipeline_rejects_translator_trap (target : Target)
    (hZero : target.mutants.filter (fun m => m.killed) = []) :
    (defaultPipeline.run target).overallPassed = false :=
  run_rejects_failing_stage defaultPipeline target mutationChallengeStage
    (by simp [defaultPipeline])
    (mutationStage_rejects_zero_kills _ target hZero)

/-- **Default Contract Sealed Core Preservation**: ANY prototype extension
`sealedExtend defaultPipeline protos` retains `non-vacuity`, `backward-refute`,
and `mutation-challenge`. -/
theorem sealedExtend_defaultPipeline_preserves_core
    (protos : List (Mixin Target)) :
    (∃ s ∈ (sealedExtend defaultPipeline protos).stages, s.name = "non-vacuity") ∧
    (∃ s ∈ (sealedExtend defaultPipeline protos).stages, s.name = "backward-refute") ∧
    (∃ s ∈ (sealedExtend defaultPipeline protos).stages, s.name = "mutation-challenge") :=
  ⟨sealedExtend_preserves_sealed defaultPipeline protos nonVacuityStage (by simp [defaultPipeline]) rfl,
   sealedExtend_preserves_sealed defaultPipeline protos backwardRefuteStage (by simp [defaultPipeline]) rfl,
   sealedExtend_preserves_sealed defaultPipeline protos mutationChallengeStage (by simp [defaultPipeline]) rfl⟩

/-- **C4 JSON Overlay Non-Bypassability Theorem 1**: any agent JSON overlay
attempting to override a `$sealed` anti-translator flag fails closed in
`applyJsonConfig`. -/
theorem applyJsonConfig_rejects_sealed_override
    (base : Pipeline Target) (o : Std.TreeMap.Raw String Json compare)
    (registry : PrototypeRegistry Target) (ctx k : String) (v : Json)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hSealed : (jMetaStringList defaultConfigJson "$sealed").contains k = true) :
    (applyJsonConfig base (.obj o) registry ctx).isOk = false := by
  have hMerge : (jsonCheckedMergeE defaultConfigJson (.obj o) ctx).isOk = false :=
    jsonCheckedMergeE_rejects_sealed_override _ o ctx k v hMem hNotMeta hNoPlus hSealed
  unfold applyJsonConfig
  cases hM : jsonCheckedMergeE defaultConfigJson (.obj o) ctx with
  | ok _ => rw [hM] at hMerge; cases hMerge
  | error _ => rfl

/-- **C4 JSON Overlay Non-Bypassability Theorem 2**: any agent JSON overlay
attempting to lower any `"$min"` floor slot fails closed in `applyJsonConfig`. -/
theorem applyJsonConfig_rejects_below_min
    (base : Pipeline Target) (o : Std.TreeMap.Raw String Json compare)
    (registry : PrototypeRegistry Target) (ctx k : String) (v : Json) (floor n : Nat)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hFloor : lookupMin? (jMetaMinMap defaultConfigJson) k = some floor)
    (hVal : jNatOfJson? v = some n)
    (hLt : n < floor) :
    (applyJsonConfig base (.obj o) registry ctx).isOk = false := by
  have hMerge : (jsonCheckedMergeE defaultConfigJson (.obj o) ctx).isOk = false :=
    jsonCheckedMergeE_rejects_below_min _ o ctx k v floor n hMem hNotMeta hNoPlus hFloor hVal hLt
  unfold applyJsonConfig
  cases hM : jsonCheckedMergeE defaultConfigJson (.obj o) ctx with
  | ok _ => rw [hM] at hMerge; cases hMerge
  | error _ => rfl

end LeanPoo.Challenge
