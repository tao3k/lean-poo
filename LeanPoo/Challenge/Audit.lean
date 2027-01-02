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
import LeanPoo.Challenge.Synthesis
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
state variables and invariants, checks any attached live `QuintExecutionReceipt`
(from Zero-CLI Rust FFI `BridgeAuditReport` or multi-backend `OrchestrationReport`)
fail-closed for module binding, status, IR findings, minimum sample floor, and
mutant kill rate, and enforces `requireLiveQuintReceipt` when enabled in
`Budget.params`. -/
def evalQuintEscalation (b : Budget) (target : Target) : Verdict :=
  let plan := orchestratorOfBudget b
  let requireLive := (b.params.getObjValAs? Bool "requireLiveQuintReceipt").toOption.getD false
  let minSamples := (b.params.getObjValAs? Nat "minQuintSamples").toOption.getD 1
  match target.quintSpec? with
  | none =>
      .openGap [s!"target '{target.name}' has no attached QntSpec for multi-backend escalation"]
  | some qspec =>
      if qspec.vars.isEmpty || qspec.invariants.isEmpty then
        .openGap [s!"QntSpec '{qspec.moduleName}' must declare at least one state variable and one invariant"]
      else
        match target.quintReceipt? with
        | none =>
            if requireLive then
              .openGap [s!"target '{target.name}' requires a live QuintExecutionReceipt (requireLiveQuintReceipt=true)"]
            else
              .passed (Json.mkObj
                [ ("moduleName", .str qspec.moduleName),
                  ("varCount", Lean.toJson qspec.vars.length),
                  ("actionCount", Lean.toJson qspec.actions.length),
                  ("invariantCount", Lean.toJson qspec.invariants.length),
                  ("liveReceiptVerified", .bool false),
                  ("orchestratorPlan", Lean.toJson plan) ])
        | some rec =>
            if rec.moduleName != qspec.moduleName then
              .rejected "quint-receipt-module-mismatch"
                s!"Quint receipt module '{rec.moduleName}' does not match QntSpec '{qspec.moduleName}'"
                (Lean.toJson rec)
            else if rec.status != "ok" then
              .refuted s!"quint:{rec.moduleName}" (Lean.toJson rec)
            else if rec.findingCount != 0 then
              .rejected "quint-ir-findings"
                s!"Quint IR audit reported {rec.findingCount} blocking finding(s) for '{rec.moduleName}'"
                (Lean.toJson rec)
            else if rec.samplesExecuted < minSamples then
              .rejected "quint-under-sampled"
                s!"Quint receipt ran {rec.samplesExecuted} sample(s), below required floor {minSamples}"
                (Lean.toJson rec)
            else if rec.mutantsTotal > 0 && rec.mutantsKilled < rec.mutantsTotal then
              .translatorTrap
                s!"Quint mutant suite killed only {rec.mutantsKilled}/{rec.mutantsTotal} mutants for '{rec.moduleName}'"
                [s!"{rec.moduleName}:{rec.mutantsTotal - rec.mutantsKilled}-surviving"]
            else
              .passed (Json.mkObj
                [ ("moduleName", .str qspec.moduleName),
                  ("varCount", Lean.toJson qspec.vars.length),
                  ("actionCount", Lean.toJson qspec.actions.length),
                  ("invariantCount", Lean.toJson qspec.invariants.length),
                  ("liveReceiptVerified", .bool true),
                  ("receipt", Lean.toJson rec),
                  ("orchestratorPlan", Lean.toJson plan) ])

/-- Load a real host source file from disk into a `HostGuardProbe` so
`boundary-frontier` audits live repository code rather than static inline
snippets. -/
def HostGuardProbe.ofFileIO (label : String) (spec : CallsiteGuardSpec)
    (path : System.FilePath) : IO (Except String HostGuardProbe) := do
  try
    let text ← IO.FS.readFile path
    pure (.ok { label := label, spec := spec, sourceText := text, filePath := path.toString })
  catch e =>
    pure (.error s!"failed to load host guard file '{path}': {e}")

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

/-- Find the first `HostGuardProbe` whose active call-site match count falls
below `g.spec.minMatchedCallsites` (vacuous zero/low-match guard). -/
def findVacuousHostGuard? (guards : List HostGuardProbe) : Option (HostGuardProbe × Nat) :=
  match guards with
  | [] => none
  | g :: rest =>
      let matched := countCallsiteGuardMatches g.spec g.sourceText
      if matched < g.spec.minMatchedCallsites then
        some (g, matched)
      else
        findVacuousHostGuard? rest

/-- `boundary-frontier` evaluator: demands at least one contract node or host
guard, rejects vacuous zero/low-match `HostGuardProbe`s with `.vacuous`, and
enforces closed Assume-Guarantee composition plus passing host
`CallsiteGuardSpec` landings. -/
def evalBoundaryFrontier (_b : Budget) (target : Target) : Verdict :=
  if target.contractNodes.isEmpty && target.hostGuards.isEmpty then
    .vacuous s!"target '{target.name}' declares neither contractNodes nor hostGuards for boundary-frontier closure"
  else
    match findVacuousHostGuard? target.hostGuards with
    | some (g, matched) =>
        .vacuous s!"vacuous host guard '{g.label}' ({g.filePath}): matched {matched} callsite(s), required >= {g.spec.minMatchedCallsites} for {g.spec.calleeTokens}"
    | none =>
        verdictOfBoundaryGaps target.contractNodes.length target.hostGuards.length
          (collectBoundaryGaps target)

/-- `surface-coverage` evaluator: audits every `SurfaceCoverageProbe` on `target`,
failing closed on empty probe lists, vacuous zero-match scans, or any unmodeled
host sibling site. -/
def evalSurfaceCoverage (_b : Budget) (target : Target) : Verdict :=
  evalSurfaceCoverageProbes target.name target.surfaceProbes

/-- `cross-table` evaluator: audits every `CrossTableProbe` and
`MatrixParityProbe` on `target`, failing closed on metadata drift, missing
right-table entries, incomplete Cartesian coverage, or failing parity cells. -/
def evalCrossTable (_b : Budget) (target : Target) : Verdict :=
  evalCrossTableAndMatrix target.name target.crossTableProbes target.matrixProbes

/-- `structured-surface` evaluator: audits language-agnostic parsed
`StructuredNode` surfaces against `modeledSites` and per-node invariants. -/
def evalStructuredSurface (_b : Budget) (target : Target) : Verdict :=
  Structural.evalStructuredSurfaceProbes target.name target.structuredSurfaceProbes

/-- `dispatch-table-audit` evaluator: audits language-agnostic dispatch-table
completeness, fail-closed defaults, and raw pass-through refusal. -/
def evalDispatchTableAudit (_b : Budget) (target : Target) : Verdict :=
  Structural.evalDispatchTableProbes target.name target.dispatchTableProbes

/-- `challenge-generators` evaluator: runs pluggable automated bug-hunting
generators fail-closed. -/
def evalGeneratorsStage (_b : Budget) (target : Target) : Verdict :=
  Generators.evalChallengeGenerators target.name target.challengeGenerators

/-- `differential-exec` evaluator: audits live real-code differential execution
receipts fail-closed (exit code 0, non-vacuous case floor, 100% oracle match). -/
def evalDifferentialExec (_b : Budget) (target : Target) : Verdict :=
  ExecBridge.evalDifferentialExecProbes target.name target.differentialExecProbes

/-! ## 2. Audit Stages, Prototypes & Open Prototype Registry -/

def quintEscalationStage : Stage Target :=
  { name := "quint-escalation", category := "multi-backend", sealed := false, run := evalQuintEscalation }

def boundaryFrontierStage : Stage Target :=
  { name := "boundary-frontier", category := "boundary-closure", sealed := false, run := evalBoundaryFrontier }

def surfaceCoverageStage : Stage Target :=
  { name := "surface-coverage", category := "surface-exhaustiveness", sealed := false, run := evalSurfaceCoverage }

def crossTableStage : Stage Target :=
  { name := "cross-table", category := "cross-table-parity", sealed := false, run := evalCrossTable }

def structuredSurfaceStage : Stage Target :=
  { name := "structured-surface", category := "structural-ast-probe", sealed := false, run := evalStructuredSurface }

def dispatchTableAuditStage : Stage Target :=
  { name := "dispatch-table-audit", category := "dispatch-completeness", sealed := false, run := evalDispatchTableAudit }

def challengeGeneratorsStage : Stage Target :=
  { name := "challenge-generators", category := "automated-bug-hunt", sealed := false, run := evalGeneratorsStage }

def differentialExecStage : Stage Target :=
  { name := "differential-exec", category := "real-code-differential", sealed := false, run := evalDifferentialExec }

/-- Quint/TLC Zero-CLI multi-backend escalation prototype (reads late-bound
`self.budget` dynamically to sync `quintConfig`). -/
def quintEscalation : Mixin Target :=
  fun self inherited =>
    { inherited with
      stages := upsertStage inherited.stages quintEscalationStage
      quintConfig := orchestratorOfBudget self.budget }

/-- Assume-Guarantee frontier & host callsite-guard prototype. -/
def boundaryFrontier : Mixin Target := addStage boundaryFrontierStage

/-- Host effect-surface exhaustiveness prototype (prevents omitted siblings). -/
def surfaceCoverage : Mixin Target := addStage surfaceCoverageStage

/-- Cross-table metadata consistency & Cartesian flag-matrix parity prototype. -/
def crossTable : Mixin Target := addStage crossTableStage

/-- Language-agnostic structured AST surface & invariant audit prototype. -/
def structuredSurface : Mixin Target := addStage structuredSurfaceStage

/-- Language-agnostic dispatch-table completeness & fail-closed default prototype. -/
def dispatchTableAudit : Mixin Target := addStage dispatchTableAuditStage

/-- Automated pluggable Challenge generator prototype. -/
def challengeGenerators : Mixin Target := addStage challengeGeneratorsStage

/-- Live real-code differential execution receipt prototype. -/
def differentialExec : Mixin Target := addStage differentialExecStage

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
    ("boundary-frontier", boundaryFrontier),
    ("surface-coverage", surfaceCoverage),
    ("cross-table", crossTable),
    ("structured-surface", structuredSurface),
    ("dispatch-table-audit", dispatchTableAudit),
    ("challenge-generators", challengeGenerators),
    ("differential-exec", differentialExec) ]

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

private def extractStringArrayE (j : Json) (key ctx : String) :
    Except String (List String) :=
  match j.getObjVal? key with
  | .error _ => .ok []
  | .ok (.arr xs) =>
      xs.toList.mapM fun x =>
        match x with
        | .str s =>
            if s.isEmpty then
              .error s!"{ctx}: '{key}' entries must be non-empty strings"
            else
              .ok s
        | _ =>
            .error s!"{ctx}: '{key}' entries must be non-empty strings"
  | .ok _ =>
      .error s!"{ctx}: '{key}' must be a JSON array of non-empty strings"

private def extractNatFieldE (j : Json) (key ctx : String) (fallback : Nat) :
    Except String Nat :=
  match j.getObjVal? key with
  | .error _ => .ok fallback
  | .ok v =>
      match jNatOfJson? v with
      | some n => .ok n
      | none => .error s!"{ctx}: '{key}' must be a non-negative integer"

private def extractParamsObjE (j : Json) (ctx : String) : Except String Json :=
  match j.getObjVal? "params" with
  | .error _ => .ok (Json.mkObj [])
  | .ok (.obj o) => .ok (.obj o)
  | .ok _ => .error s!"{ctx}: 'params' must be a JSON object"

private def requireTrueBoolFieldE (j : Json) (key ctx : String) : Except String Unit :=
  match j.getObjVal? key with
  | .ok (.bool true) => .ok ()
  | _ => .error s!"{ctx}: sealed requirement '{key}' must remain true"

private def requireSealedStageE (p : Pipeline Target) (stageName ctx : String) :
    Except String Unit :=
  if p.stages.any fun s => s.name == stageName && s.sealed then
    .ok ()
  else
    .error s!"{ctx}: base pipeline is missing required sealed stage '{stageName}'"

/-- Materialize an already C4-merged JSON configuration object into a
`Pipeline Target`, enforcing all sealed requirements, monotonic budget floors,
and prototype resolution fail-closed. -/
def materializeMergedConfigE (base : Pipeline Target := defaultPipeline)
    (merged : Json)
    (registry : PrototypeRegistry Target := builtinRegistry)
    (ctx : String := "challenge-config") :
    Except String (Pipeline Target) := do
  requireTrueBoolFieldE merged "requireNonVacuity" ctx
  requireTrueBoolFieldE merged "requireBackwardRefute" ctx
  requireTrueBoolFieldE merged "requireMutantKill" ctx
  let maxDepth ← extractNatFieldE merged "maxDepth" ctx base.budget.maxDepth
  let maxExpanded ← extractNatFieldE merged "maxExpanded" ctx base.budget.maxExpanded
  let params ← extractParamsObjE merged ctx
  let protoNames ← extractStringArrayE merged "prototypes" ctx
  let chosenProtos ← lookupPrototypesE registry protoNames ctx
  let budgetProto : Mixin Target :=
    withBudget { maxDepth := maxDepth, maxExpanded := maxExpanded, params := params }
  let built := sealedExtend base (budgetProto :: chosenProtos)
  requireSealedStageE built "non-vacuity" ctx
  requireSealedStageE built "backward-refute" ctx
  requireSealedStageE built "mutation-challenge" ctx
  .ok built

/-- Materialize an agent's `Lean.Data.Json` overlay on top of `defaultConfigJson`
under C4 `$sealed`/`$min` enforcement (`jsonCheckedMergeE`), validate all
required sealed flags, `"maxDepth"`, `"maxExpanded"`, `"params"`, and
`"prototypes"` fail-closed, resolve ANY named prototypes from `registry`, and
assemble the resulting stack via `sealedExtend`. -/
def applyJsonConfig (base : Pipeline Target := defaultPipeline)
    (overlay : Json)
    (registry : PrototypeRegistry Target := builtinRegistry)
    (ctx : String := "challenge-config") :
    Except String (Pipeline Target) := do
  let merged ← jsonCheckedMergeE defaultConfigJson overlay ctx
  materializeMergedConfigE base merged registry ctx

/-! ## 4. Kernel-Proved Audit, Boundary & Non-Bypassability Metatheory -/

private theorem verdictOfBoundaryGaps_nonempty_isPassed_false
    (n1 n2 : Nat) (gaps : List String) (x : String) (hMem : x ∈ gaps) :
    (verdictOfBoundaryGaps n1 n2 gaps).isPassed = false := by
  cases gaps with
  | nil => cases hMem
  | cons _ _ => rfl

private theorem findVacuousHostGuard?_some_of_mem
    (guards : List HostGuardProbe) (g : HostGuardProbe)
    (hMem : g ∈ guards)
    (hLow : countCallsiteGuardMatches g.spec g.sourceText < g.spec.minMatchedCallsites) :
    ∃ p, findVacuousHostGuard? guards = some p := by
  induction guards with
  | nil => cases hMem
  | cons hd tl ih =>
      unfold findVacuousHostGuard?
      by_cases hHd : countCallsiteGuardMatches hd.spec hd.sourceText < hd.spec.minMatchedCallsites
      · exact ⟨(hd, countCallsiteGuardMatches hd.spec hd.sourceText), by simp [hHd]⟩
      · cases hMem with
        | head => exact absurd hLow hHd
        | tail _ hTl =>
            obtain ⟨p, hp⟩ := ih hTl
            exact ⟨p, by simp [hHd, hp]⟩

/-- Any unbacked assume-guarantee assumption in `target.contractNodes` forces
`boundaryFrontierStage` to fail closed (`.vacuous` or `.openGap`). -/
theorem boundaryStage_rejects_open_assumption
    (b : Budget) (target : Target)
    (nid asm : String)
    (hOpen : (nid, asm) ∈ openAssumptions target.contractNodes) :
    (boundaryFrontierStage.run b target).isPassed = false := by
  unfold boundaryFrontierStage evalBoundaryFrontier
  dsimp only
  cases hEmp : (target.contractNodes.isEmpty && target.hostGuards.isEmpty) with
  | true => rfl
  | false =>
      cases hVac : findVacuousHostGuard? target.hostGuards with
      | some _ => rfl
      | none =>
          exact verdictOfBoundaryGaps_nonempty_isPassed_false
            target.contractNodes.length target.hostGuards.length
            (collectBoundaryGaps target)
            (formatOpenAssumptionGap (nid, asm))
            (List.mem_append_left _ (List.mem_map_of_mem hOpen))

/-- Any `HostGuardProbe` matching fewer than `minMatchedCallsites` active call
sites forces `boundaryFrontierStage` to fail closed with `.vacuous`. -/
theorem boundaryStage_rejects_vacuous_host_guard
    (b : Budget) (target : Target) (g : HostGuardProbe)
    (hMem : g ∈ target.hostGuards)
    (hLow : countCallsiteGuardMatches g.spec g.sourceText < g.spec.minMatchedCallsites) :
    (boundaryFrontierStage.run b target).isPassed = false := by
  unfold boundaryFrontierStage evalBoundaryFrontier
  dsimp only
  cases hEmp : (target.contractNodes.isEmpty && target.hostGuards.isEmpty) with
  | true => rfl
  | false =>
      obtain ⟨p, hp⟩ := findVacuousHostGuard?_some_of_mem target.hostGuards g hMem hLow
      rw [hp]
      rfl

/-- Empty boundary specification (`contractNodes = []` and `hostGuards = []`)
fails closed with `.vacuous`. -/
theorem boundaryStage_rejects_empty_boundary
    (b : Budget) (target : Target)
    (hNodes : target.contractNodes = [])
    (hGuards : target.hostGuards = []) :
    (boundaryFrontierStage.run b target).isPassed = false := by
  simp [boundaryFrontierStage, evalBoundaryFrontier, hNodes, hGuards, Verdict.isPassed]

theorem surfaceCoverageStage_rejects_unmodeled_sibling
    (b : Budget) (target : Target) (p : SurfaceCoverageProbe) (site : String)
    (hMem : p ∈ target.surfaceProbes)
    (hDisc : site ∈ discoverSurfaceSites p)
    (hNotMod : p.modeledSites.contains site = false) :
    (surfaceCoverageStage.run b target).isPassed = false :=
  evalSurfaceCoverageProbes_rejects_unmodeled_sibling target.name target.surfaceProbes p site
    hMem hDisc hNotMod

theorem crossTableStage_rejects_disallowed_pair
    (b : Budget) (target : Target) (cp : CrossTableProbe) (k lv rv : String)
    (hMem : cp ∈ target.crossTableProbes)
    (hLeft : (k, lv) ∈ cp.leftEntries)
    (hRight : lookupTag? cp.rightEntries k = some rv)
    (hBad : cp.allowedPairs.contains (lv, rv) = false) :
    (crossTableStage.run b target).isPassed = false :=
  evalCrossTableAndMatrix_rejects_disallowed_pair target.name target.crossTableProbes
    target.matrixProbes cp k lv rv hMem hLeft hRight hBad

theorem crossTableStage_rejects_incomplete_cartesian
    (b : Budget) (target : Target) (mp : MatrixParityProbe) (coord : List (String × String))
    (hMem : mp ∈ target.matrixProbes)
    (hCoord : coord ∈ cartesianAssignments mp.axes)
    (hMissing : (mp.cells.any fun cell => cell.assignment == coord) = false) :
    (crossTableStage.run b target).isPassed = false :=
  evalCrossTableAndMatrix_rejects_incomplete_cartesian target.name target.crossTableProbes
    target.matrixProbes mp coord hMem hCoord hMissing

/-- When `requireLiveQuintReceipt = true` in `Budget.params`, omitting
`target.quintReceipt?` fails closed in `quintEscalationStage`. -/
theorem quintEscalation_rejects_missing_live_receipt
    (b : Budget) (target : Target)
    (hReq : (b.params.getObjValAs? Bool "requireLiveQuintReceipt").toOption = some true)
    (hNone : target.quintReceipt? = none) :
    (quintEscalationStage.run b target).isPassed = false := by
  unfold quintEscalationStage evalQuintEscalation
  dsimp only
  cases hSpec : target.quintSpec? with
  | none => rfl
  | some qspec =>
      dsimp only
      cases (qspec.vars.isEmpty || qspec.invariants.isEmpty) with
      | true => rfl
      | false =>
          rw [hNone, hReq]
          rfl

/-- A `QuintExecutionReceipt` bound to a different module than `qspec.moduleName`
fails closed in `quintEscalationStage`. -/
theorem quintEscalation_rejects_module_mismatch
    (b : Budget) (target : Target) (qspec : QntSpec) (rec : QuintExecutionReceipt)
    (hSpec : target.quintSpec? = some qspec)
    (hRec : target.quintReceipt? = some rec)
    (hNe : rec.moduleName ≠ qspec.moduleName) :
    (quintEscalationStage.run b target).isPassed = false := by
  unfold quintEscalationStage evalQuintEscalation
  dsimp only
  rw [hSpec, hRec]
  dsimp only
  cases (qspec.vars.isEmpty || qspec.invariants.isEmpty) with
  | true => rfl
  | false =>
      have hBne : (rec.moduleName != qspec.moduleName) = true := by
        simp [bne, hNe]
      simp [hBne, Verdict.isPassed]

/-- A `QuintExecutionReceipt` with `status ≠ "ok"` (e.g. `"violation"` or
`"error"`) fails closed in `quintEscalationStage`. -/
theorem quintEscalation_rejects_failing_receipt_status
    (b : Budget) (target : Target) (qspec : QntSpec) (rec : QuintExecutionReceipt)
    (hSpec : target.quintSpec? = some qspec)
    (hRec : target.quintReceipt? = some rec)
    (hStatus : rec.status ≠ "ok") :
    (quintEscalationStage.run b target).isPassed = false := by
  unfold quintEscalationStage evalQuintEscalation
  dsimp only
  rw [hSpec, hRec]
  dsimp only
  cases (qspec.vars.isEmpty || qspec.invariants.isEmpty) with
  | true => rfl
  | false =>
      cases hMod : (rec.moduleName != qspec.moduleName) with
      | true => simp [Verdict.isPassed]
      | false =>
          have hSt : (rec.status != "ok") = true := by
            simp [bne, hStatus]
          simp [hSt, Verdict.isPassed]

/-- A `QuintExecutionReceipt` with surviving Quint mutants
(`mutantsTotal > 0` and `mutantsKilled < mutantsTotal`) fails closed as a
`.translatorTrap`. -/
theorem quintEscalation_rejects_surviving_quint_mutants
    (b : Budget) (target : Target) (qspec : QntSpec) (rec : QuintExecutionReceipt)
    (hSpec : target.quintSpec? = some qspec)
    (hRec : target.quintReceipt? = some rec)
    (hPos : rec.mutantsTotal > 0)
    (hSurv : rec.mutantsKilled < rec.mutantsTotal) :
    (quintEscalationStage.run b target).isPassed = false := by
  unfold quintEscalationStage evalQuintEscalation
  dsimp only
  rw [hSpec, hRec]
  dsimp only
  cases (qspec.vars.isEmpty || qspec.invariants.isEmpty) with
  | true => rfl
  | false =>
      cases (rec.moduleName != qspec.moduleName) with
      | true => simp [Verdict.isPassed]
      | false =>
          cases (rec.status != "ok") with
          | true => simp [Verdict.isPassed]
          | false =>
              cases (rec.findingCount != 0) with
              | true => simp [Verdict.isPassed]
              | false =>
                  by_cases hS : rec.samplesExecuted < (b.params.getObjValAs? Nat "minQuintSamples").toOption.getD 1
                  · simp [hS, Verdict.isPassed]
                  · simp [hS, hPos, hSurv, Verdict.isPassed]

/-- **Default Contract Anti-Empty-Probe Guarantee**: `defaultPipeline` provably
rejects any target that omits `backwardProbes`. -/
theorem defaultPipeline_rejects_empty_backwardProbes (target : Target)
    (hEmpty : target.backwardProbes = []) :
    (defaultPipeline.run target).overallPassed = false :=
  run_rejects_failing_stage defaultPipeline target backwardRefuteStage
    (by simp [defaultPipeline])
    (backwardStage_rejects_empty_probes _ target hEmpty)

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

/-! ## 5. Closed-Loop Multi-Round Overlay × Backward Escalation Ladder -/

/-- Monotonic join of two `OverlayBackwardPolicy` layers (`max` budgets, `$appendOnly` threats). -/
def OverlayBackwardPolicy.join (p q : OverlayBackwardPolicy) : OverlayBackwardPolicy where
  minDepth := max p.minDepth q.minDepth
  minExpanded := max p.minExpanded q.minExpanded
  extraThreats := p.extraThreats ++ q.extraThreats
  escalateToQuint := p.escalateToQuint || q.escalateToQuint
  recommendedQuintSamples := max p.recommendedQuintSamples q.recommendedQuintSamples

/-- Joining two overlay policies never shrinks effective search depth or expansion. -/
theorem OverlayBackwardPolicy.join_monotone (p q : OverlayBackwardPolicy) (b : Budget) :
    p.effectiveDepth b ≤ (p.join q).effectiveDepth b ∧
    q.effectiveDepth b ≤ (p.join q).effectiveDepth b ∧
    p.effectiveExpanded b ≤ (p.join q).effectiveExpanded b ∧
    q.effectiveExpanded b ≤ (p.join q).effectiveExpanded b := by
  unfold OverlayBackwardPolicy.effectiveDepth OverlayBackwardPolicy.effectiveExpanded
    OverlayBackwardPolicy.join
  dsimp only; omega

/-- Any threat active under `p` or `q` remains active under `p.join q` (`$appendOnly`). -/
theorem extendSpecWithOverlayThreats_join_preserves {S A : Type}
    (spec : BusinessSpec S A) (catalog : List (ThreatGoal S))
    (p q : OverlayBackwardPolicy) (s : S)
    (hActive : (extendSpecWithOverlayThreats spec catalog p.extraThreats).anyThreatActive s = true ∨
      (extendSpecWithOverlayThreats spec catalog q.extraThreats).anyThreatActive s = true) :
    (extendSpecWithOverlayThreats spec catalog (p.join q).extraThreats).anyThreatActive s = true := by
  unfold BusinessSpec.anyThreatActive extendSpecWithOverlayThreats OverlayBackwardPolicy.join at *
  dsimp only at *
  simp only [List.any_append, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
    List.contains_iff_mem, List.mem_append] at hActive ⊢
  rcases hActive with (hBase | ⟨t, ⟨hMem, hInP⟩, hHit⟩) | (hBase | ⟨t, ⟨hMem, hInQ⟩, hHit⟩)
  · exact Or.inl hBase
  · exact Or.inr ⟨t, ⟨hMem, Or.inl hInP⟩, hHit⟩
  · exact Or.inl hBase
  · exact Or.inr ⟨t, ⟨hMem, Or.inr hInQ⟩, hHit⟩

/-- Result of executing a multi-round closed-loop Overlay × Backward escalation ladder. -/
inductive OverlayLadderOutcome (S A : Type) where
  | refuted (round : Nat) (policy : OverlayBackwardPolicy) (trace : AttackTrace S A) (reproducer : Json)
  | exhaustedFrontier (roundsExecuted : Nat) (finalPolicy : OverlayBackwardPolicy)
      (totalExpanded : Nat) (escalationJson : Json)

private def buildLadderFrontierJson {S : Type} (catalog : List (ThreatGoal S))
    (roundsExecuted totalExpanded : Nat) (acc : OverlayBackwardPolicy) (baseBudget : Budget) : Json :=
  let unselected := (catalog.map ThreatGoal.name).filter fun n => !acc.extraThreats.contains n
  Json.mkObj
    [ ("schema", .str "leanpoo.overlay-ladder-frontier.v1"),
      ("roundsExecuted", Lean.toJson roundsExecuted),
      ("effectiveDepth", Lean.toJson (acc.effectiveDepth baseBudget)),
      ("effectiveExpanded", Lean.toJson (acc.effectiveExpanded baseBudget)),
      ("totalExpanded", Lean.toJson totalExpanded),
      ("activeExtraThreats", .arr (acc.extraThreats.map Json.str).toArray),
      ("unselectedCatalogThreats", .arr (unselected.map Json.str).toArray),
      ("escalateToQuint", .bool acc.escalateToQuint),
      ("recommendedQuintSamples", Lean.toJson acc.recommendedQuintSamples) ]

private def runOverlayBackwardLadderAux {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A) (catalog : List (ThreatGoal S))
    (sys : BackwardSystem S A) (states : List S) (baseBudget : Budget)
    (encodeState : S → Json) (encodeAction : A → Json) :
    Nat → OverlayBackwardPolicy → Nat → List OverlayBackwardPolicy → OverlayLadderOutcome S A
  | roundIdx, acc, totalExpanded, [] =>
      .exhaustedFrontier roundIdx acc totalExpanded
        (buildLadderFrontierJson catalog roundIdx totalExpanded acc baseBudget)
  | roundIdx, acc, totalExpanded, p :: rest =>
      let nextAcc := acc.join p
      let extSpec := extendSpecWithOverlayThreats spec catalog nextAcc.extraThreats
      let effDepth := nextAcc.effectiveDepth baseBudget
      let effExpanded := nextAcc.effectiveExpanded baseBudget
      match refuteBusinessThreats extSpec sys states effDepth effExpanded with
      | .refuted tr =>
          let rep := Json.mkObj
            [ ("round", Lean.toJson roundIdx),
              ("effectiveDepth", Lean.toJson effDepth),
              ("effectiveExpanded", Lean.toJson effExpanded),
              ("activeExtraThreats", .arr (nextAcc.extraThreats.map Json.str).toArray),
              ("reproducer", tr.toReproducerJson encodeState encodeAction) ]
          .refuted roundIdx nextAcc tr rep
      | .exhausted n | .budgetExceeded n =>
          runOverlayBackwardLadderAux spec catalog sys states baseBudget
            encodeState encodeAction (roundIdx + 1) nextAcc (totalExpanded + n) rest

/-- **Closed-Loop Multi-Round Overlay × Backward Escalation Engine**: monotonically
joins each AI-proposed `OverlayBackwardPolicy` round (`$appendOnly` threats, `max`
budgets), halting at the first concrete attack with a kernel-certified
`"leanpoo.reproducer.v1"` payload or emitting `"leanpoo.overlay-ladder-frontier.v1"`. -/
def runOverlayBackwardLadder {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A) (catalog : List (ThreatGoal S))
    (sys : BackwardSystem S A) (states : List S) (baseBudget : Budget)
    (encodeState : S → Json) (encodeAction : A → Json)
    (rounds : List OverlayBackwardPolicy) (initialPolicy : OverlayBackwardPolicy := {}) :
    OverlayLadderOutcome S A :=
  runOverlayBackwardLadderAux spec catalog sys states baseBudget
    encodeState encodeAction 0 initialPolicy 0 rounds

private theorem runOverlayBackwardLadderAux_refuted_disproves {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A) (catalog : List (ThreatGoal S))
    (sys : BackwardSystem S A) (states : List S) (baseBudget : Budget)
    (encodeState : S → Json) (encodeAction : A → Json) :
    ∀ (rounds : List OverlayBackwardPolicy) (roundIdx : Nat)
      (acc : OverlayBackwardPolicy) (totalExpanded hitRound : Nat)
      (hitPolicy : OverlayBackwardPolicy) (tr : AttackTrace S A) (rep : Json),
      runOverlayBackwardLadderAux spec catalog sys states baseBudget
        encodeState encodeAction roundIdx acc totalExpanded rounds =
        .refuted hitRound hitPolicy tr rep →
      ¬ (∀ s, Reachable sys.isInit sys.stepRel s →
          (extendSpecWithOverlayThreats spec catalog hitPolicy.extraThreats).anyThreatActive s = false)
  | [], _, _, _, _, _, _, _, h => by cases h
  | p :: rest, roundIdx, acc, totalExpanded, hitRound, hitPolicy, tr, rep, h => by
      unfold runOverlayBackwardLadderAux at h; dsimp only at h
      cases hRes : refuteBusinessThreats
          (extendSpecWithOverlayThreats spec catalog (acc.join p).extraThreats) sys states
          ((acc.join p).effectiveDepth baseBudget) ((acc.join p).effectiveExpanded baseBudget) with
      | refuted tr' =>
          rw [hRes] at h; injection h with _ hPolEq hTrEq _
          subst hPolEq; subst hTrEq
          exact refuteBusinessThreats_disproves_safety _ sys states _ _ tr' hRes
      | exhausted n | budgetExceeded n =>
          rw [hRes] at h
          exact runOverlayBackwardLadderAux_refuted_disproves spec catalog sys states
            baseBudget encodeState encodeAction rest (roundIdx + 1) (acc.join p)
            (totalExpanded + n) hitRound hitPolicy tr rep h

/-- **Kernel Refutation Soundness**: any `.refuted` result from `runOverlayBackwardLadder`
constructively disproves safety of `sys` against the accumulated overlay threat set. -/
theorem runOverlayBackwardLadder_refuted_disproves {S A : Type} [DecidableEq S]
    (spec : BusinessSpec S A) (catalog : List (ThreatGoal S))
    (sys : BackwardSystem S A) (states : List S) (baseBudget : Budget)
    (encodeState : S → Json) (encodeAction : A → Json)
    (rounds : List OverlayBackwardPolicy) (initialPolicy : OverlayBackwardPolicy)
    (hitRound : Nat) (hitPolicy : OverlayBackwardPolicy)
    (tr : AttackTrace S A) (rep : Json)
    (hRef : runOverlayBackwardLadder spec catalog sys states baseBudget
        encodeState encodeAction rounds initialPolicy = .refuted hitRound hitPolicy tr rep) :
    ¬ (∀ s, Reachable sys.isInit sys.stepRel s →
        (extendSpecWithOverlayThreats spec catalog hitPolicy.extraThreats).anyThreatActive s = false) :=
  runOverlayBackwardLadderAux_refuted_disproves spec catalog sys states baseBudget
    encodeState encodeAction rounds 0 initialPolicy 0 hitRound hitPolicy tr rep hRef

/-- Lift a multi-round escalation ladder into an `OverlayBackwardProbe` anchored at
the live JSON-POO `OverlayBackwardPolicy`. -/
def OverlayBackwardProbe.ofEscalationLadder {S A : Type} [DecidableEq S]
    (label : String) (spec : BusinessSpec S A) (catalog : List (ThreatGoal S))
    (sys : BackwardSystem S A) (states : List S)
    (encodeState : S → Json) (encodeAction : A → Json)
    (rounds : List OverlayBackwardPolicy) : OverlayBackwardProbe :=
  { name := label
    catalogThreatNames := catalog.map ThreatGoal.name
    runWithPolicy := fun rootPolicy b =>
      let finalPolicy := rounds.foldl OverlayBackwardPolicy.join rootPolicy
      let finalSpec := extendSpecWithOverlayThreats spec catalog finalPolicy.extraThreats
      if (states.filter finalSpec.anyThreatActive).isEmpty then
        .vacuousThreat s!"overlay ladder probe '{label}' has zero threat states across all escalation rounds"
      else
        match runOverlayBackwardLadder spec catalog sys states b encodeState encodeAction rounds rootPolicy with
        | .refuted _ _ _ rep => .refuted rep
        | .exhaustedFrontier _ _ totalExpanded _ => .exhausted totalExpanded }

end LeanPoo.Challenge
