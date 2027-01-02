/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open Self-Scheduling JSON Prototype Layer (`LeanPoo.Challenge.JsonSchedule`).

  Gives users and LLM agents an open, portable JSON-POO scheduling and
  extension interface directly on top of `LeanPoo.Verification.JsonProto` —
  with ZERO closed key allowlists, ZERO hardcoded probe menus, and ZERO need
  to edit Lean core modules when adding new configuration slots or prototypes:

  1. **Multi-Layer C4-Guarded JSON Prototype Chains (`composeConfigChainE`)**:
     merges arbitrary prototype layers (`List Json`) onto `defaultConfigJson`
     via `jsonCheckedMergeE`, inheriting C4 `$sealed`, `$appendOnly`, `$min`,
     `$max`, additive `+` slots (`"prototypes+"`, `"tags+"`), `${self.*}` /
     `${super.*}` late binding, and `{"$ref": "..."}` value splices.
  2. **Generic `{"$file": "<path>"}` Host-Source Resolution (`resolveFileRefsIO`)**:
     recursively loads any `{"$file": "..."}` node inside arbitrary JSON
     prototypes from disk without hardcoding specific probe names.
  3. **Open Pluggable Target Hydrators (`TargetHydrator`, `HydratorRegistry`,
     `builtinHydrators`)**: callers attach arbitrary JSON-to-`Target` hydrators
     by name; unconsumed custom JSON slots flow straight into `budget.params`
     and `target.metadata` for custom prototype stages to inspect dynamically.
  4. **Dynamic Capability Reflection (`capabilitiesJson`)**: reflects ANY
     `(base, registry, hydrators)` dynamically without hardcoded stage lists.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Challenge.Audit
import LeanPoo.Challenge.Concurrency
import LeanPoo.Challenge.ProtocolConcurrency
import LeanPoo.Challenge.DispatchAndSafepoint
import LeanPoo.Challenge.Extensions
import LeanPoo.Challenge.JsonFieldDiscipline
import LeanPoo.Challenge.JsonHyperReplay
import LeanPoo.Challenge.Quantitative
import LeanPoo.Evolution.JsonCodec

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification

/-! ## 1. Open Pluggable JSON-to-Target Hydrators -/

/-- One pluggable JSON-to-`Target` hydrator reading its own slot value from a
resolved JSON prototype and extending `Target` additively. -/
abbrev TargetHydrator := Json → Target → Except String Target

/-- Open association list mapping JSON slot names to `TargetHydrator`s.
Downstream domains extend `builtinHydrators` freely via list prepend/append. -/
abbrev HydratorRegistry := List (String × TargetHydrator)

private def reqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then .error s!"{ctx}: '{k}' must be non-empty" else .ok s
  | _ => .error s!"{ctx}: missing or non-string '{k}'"

private def optStrE (j : Json) (k ctx : String) (d : String) : Except String String :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: '{k}' must be a string"

private def optBoolE (j : Json) (k ctx : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"{ctx}: '{k}' must be a boolean"

private def optNatE (j : Json) (k ctx : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok v => match jNatOfJson? v with
      | some n => .ok n
      | none => .error s!"{ctx}: '{k}' must be a non-negative integer"

private def strListE (j : Json) (k ctx : String) (req : Bool := false) :
    Except String (List String) :=
  match j.getObjVal? k with
  | .error _ => if req then .error s!"{ctx}: missing '{k}'" else .ok []
  | .ok (.arr xs) =>
      xs.toList.mapM fun
        | .str s => .ok s
        | _ => .error s!"{ctx}: '{k}' elements must be strings"
  | .ok _ => .error s!"{ctx}: '{k}' must be a string array"

private def pairListE (j : Json) (k ctx : String) (req : Bool := false) :
    Except String (List (String × String)) :=
  match j.getObjVal? k with
  | .error _ => if req then .error s!"{ctx}: missing '{k}'" else .ok []
  | .ok (.arr xs) =>
      xs.toList.mapM fun
        | .arr #[.str a, .str b] => .ok (a, b)
        | _ => .error s!"{ctx}: '{k}' elements must be [string, string]"
  | .ok _ => .error s!"{ctx}: '{k}' must be a pair array"

private def decodeHostGuardE (j : Json) : Except String HostGuardProbe := do
  let label ← reqStrE j "label" "hostGuards"
  let filePath ← optStrE j "filePath" "hostGuards" "<json>"
  let sourceText ← reqStrE j "sourceText" "hostGuards"
  let callees ← strListE j "calleeTokens" "hostGuards" true
  let guards ← strListE j "guardTokens" "hostGuards" true
  let win ← optNatE j "windowLines" "hostGuards" 6
  .ok { label := label, filePath := filePath, sourceText := sourceText
        spec := { calleeTokens := callees, guardTokens := guards, windowLines := win } }

private def decodeSurfaceProbeE (j : Json) : Except String SurfaceCoverageProbe := do
  let label ← reqStrE j "label" "surfaceProbes"
  let filePath ← optStrE j "filePath" "surfaceProbes" "<json>"
  let sourceText ← reqStrE j "sourceText" "surfaceProbes"
  let mustContain ← strListE j "lineMustContain" "surfaceProbes" true
  let excl ← strListE j "excludeSubstrings" "surfaceProbes" false
  let extPfx ← optStrE j "extractPrefix" "surfaceProbes" ""
  let stops ← optStrE j "stopChars" "surfaceProbes" "(),;[]{}:=\"' "
  let keepPfx ← optBoolE j "keepPrefix" "surfaceProbes" false
  let modeled ← strListE j "modeledSites" "surfaceProbes" true
  let nonEmpty ← optBoolE j "requireNonEmptyDiscovery" "surfaceProbes" true
  .ok { label := label, filePath := filePath, sourceText := sourceText
        lineMustContain := mustContain, excludeSubstrings := excl
        extractPrefix := extPfx, stopChars := stops, keepPrefix := keepPfx
        modeledSites := modeled, requireNonEmptyDiscovery := nonEmpty }

private def decodeCrossTableProbeE (j : Json) : Except String CrossTableProbe := do
  let label ← reqStrE j "label" "crossTableProbes"
  let lName ← reqStrE j "leftTableName" "crossTableProbes"
  let rName ← reqStrE j "rightTableName" "crossTableProbes"
  let lEntries ← pairListE j "leftEntries" "crossTableProbes" true
  let rEntries ← pairListE j "rightEntries" "crossTableProbes" true
  let allowed ← pairListE j "allowedPairs" "crossTableProbes" true
  let reqR ← optBoolE j "requireRightPresence" "crossTableProbes" true
  .ok { label := label, leftTableName := lName, rightTableName := rName
        leftEntries := lEntries, rightEntries := rEntries
        allowedPairs := allowed, requireRightPresence := reqR }

private def decodeMatrixProbeE (j : Json) : Except String MatrixParityProbe := do
  let label ← reqStrE j "label" "matrixProbes"
  let axes ← match j.getObjVal? "axes" with
    | .ok (.arr xs) =>
        xs.toList.mapM fun
          | .arr #[.str ax, .arr vs] => do
              let ss ← vs.toList.mapM fun
                | .str s => .ok s
                | _ => .error "matrixProbes: axis values must be strings"
              .ok (ax, ss)
          | _ => .error "matrixProbes: axes must be [name, [val, ...]]"
    | _ => .error "matrixProbes: missing 'axes'"
  let cells ← match j.getObjVal? "cells" with
    | .ok (.arr xs) =>
        xs.toList.mapM fun c => do
          let asgn ← pairListE c "assignment" "matrixProbes" true
          let ok ← match c.getObjVal? "passed" with
            | .ok (.bool b) => .ok b
            | _ => .error "matrixProbes: cell requires boolean 'passed'"
          let det ← optStrE c "detail" "matrixProbes" ""
          .ok { assignment := asgn, passed := ok, detail := det }
    | _ => .error "matrixProbes: missing 'cells'"
  .ok { label := label, axes := axes, cells := cells }

private def decodeArrayFieldE {α : Type} (v : Json) (slot : String)
    (f : Json → Except String α) : Except String (List α) :=
  match v with
  | .arr xs => xs.toList.mapM f
  | _ => .error s!"hydrator '{slot}' expects a JSON array"

/-- Built-in open hydrators for `LeanPoo.Challenge`'s generic host probes.
Users may extend or override non-core slots freely via `HydratorRegistry`. -/
def builtinHydrators : HydratorRegistry :=
  [ ("hostGuards", fun v t => do
      let gs ← decodeArrayFieldE v "hostGuards" decodeHostGuardE
      .ok { t with hostGuards := t.hostGuards ++ gs }),
    ("surfaceProbes", fun v t => do
      let ps ← decodeArrayFieldE v "surfaceProbes" decodeSurfaceProbeE
      .ok { t with surfaceProbes := t.surfaceProbes ++ ps }),
    ("crossTableProbes", fun v t => do
      let ps ← decodeArrayFieldE v "crossTableProbes" decodeCrossTableProbeE
      .ok { t with crossTableProbes := t.crossTableProbes ++ ps }),
    ("matrixProbes", fun v t => do
      let ps ← decodeArrayFieldE v "matrixProbes" decodeMatrixProbeE
      .ok { t with matrixProbes := t.matrixProbes ++ ps }),
    ("evolutionProbes", fun v t => do
      let ps ← LeanPoo.Evolution.decodeEvolutionProbesFieldE v "evolutionProbes"
      .ok { t with evolutionProbes := t.evolutionProbes ++ ps }) ] ++
  hyperReplayHydrators ++ fieldDisciplineHydrators

/-- Apply every matching registered hydrator from `hydrators` to `baseTarget`,
then attach the resolved JSON prototype into `target.metadata` so custom stages
can read arbitrary user/LLM JSON slots without modifying Lean. -/
def hydrateTargetWithE (hydrators : HydratorRegistry)
    (resolvedJson : Json) (baseTarget : Target) : Except String Target := do
  let t1 ← hydrators.foldlM (fun acc (slot, fn) =>
    match resolvedJson.getObjVal? slot with
    | .error _ => .ok acc
    | .ok v => fn v acc) baseTarget
  .ok { t1 with metadata := resolvedJson }

/-! ## 1b. Fine-Grained Portable Aggressive Schedules (Bounded Quint ↔ Unbounded Lean) -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Minimum bounded verification floor enforced across every per-action budget
in a `PortableAggressiveProfile`. -/
structure BoundedAggressiveFloor where
  minSimSamples : Nat := 500
  minSimSteps : Nat := 12
  minScalePoints : Nat := 2
  requireItfKernelReplay : Bool := true
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Unbounded Lean kernel & CEGIS obligation floor enforced across every
`PortableAggressiveProfile`. -/
structure UnboundedObligationFloor where
  requireZeroSorry : Bool := true
  requireZeroNativeDecide : Bool := true
  requireParametricScale : Bool := true
  requireFailClosedFault : Bool := true
  requireDifferentialHostOracle : Bool := false
  minCegisRounds : Nat := 1
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Per-action / per-invariant fine-grained aggressive verification budget
spanning bounded Quint sweeps (`boundedScales`, `boundaryValues`, `simSamples`,
`tlcDepth`, `faultMutantPack`) and unbounded Lean proof obligations
(`unboundedObligations`, `cegisMaxRounds`, `hasDifferentialHostOracle`). -/
structure AggressiveActionBudget where
  targetName : String
  riskTier : String := "high"
  boundedScales : List Nat
  boundaryValues : List Nat := []
  simSamples : Nat
  simSteps : Nat
  tlcDepth : Nat := 12
  enableTlc : Bool := false
  enableApalache : Bool := false
  faultMutantPack : List String := []
  unboundedObligations : List String := []
  cegisMaxRounds : Nat := 2
  hasDifferentialHostOracle : Bool := false
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Complete portable aggressive verification profile resolved from an
`"aggressiveSchedule"` JSON-POO slot after C4 merge and `${self.*}` expansion. -/
structure PortableAggressiveProfile where
  profileName : String
  boundedFloor : BoundedAggressiveFloor
  unboundedFloor : UnboundedObligationFloor
  actionBudgets : List AggressiveActionBudget
  deriving BEq, Repr

private def natListE (j : Json) (k ctx : String) : Except String (List Nat) :=
  match j.getObjVal? k with
  | .error _ => .error s!"{ctx}: missing '{k}'"
  | .ok (.arr xs) =>
      xs.toList.mapM fun v =>
        match jNatOfJson? v with
        | some n => .ok n
        | none => .error s!"{ctx}: '{k}' elements must be non-negative integers"
  | .ok _ => .error s!"{ctx}: '{k}' must be a non-negative integer array"

private def parseBoundedFloorE (j : Json) (ctx : String) : Except String BoundedAggressiveFloor :=
  match j.getObjVal? "boundedFloor" with
  | .error _ => .ok {}
  | .ok obj => do
      let minSimSamples ← optNatE obj "minSimSamples" s!"{ctx}.boundedFloor" 500
      let minSimSteps ← optNatE obj "minSimSteps" s!"{ctx}.boundedFloor" 12
      let minScalePoints ← optNatE obj "minScalePoints" s!"{ctx}.boundedFloor" 2
      let requireItfKernelReplay ← optBoolE obj "requireItfKernelReplay" s!"{ctx}.boundedFloor" true
      .ok { minSimSamples, minSimSteps, minScalePoints, requireItfKernelReplay }

private def optNatListE (j : Json) (k ctx : String) : Except String (List Nat) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr xs) =>
      xs.toList.mapM fun v =>
        match jNatOfJson? v with
        | some n => .ok n
        | none => .error s!"{ctx}: '{k}' elements must be non-negative integers"
  | .ok _ => .error s!"{ctx}: '{k}' must be a non-negative integer array"

private def parseUnboundedFloorE (j : Json) (ctx : String) : Except String UnboundedObligationFloor :=
  match j.getObjVal? "unboundedFloor" with
  | .error _ => .ok {}
  | .ok obj => do
      let requireZeroSorry ← optBoolE obj "requireZeroSorry" s!"{ctx}.unboundedFloor" true
      let requireZeroNativeDecide ← optBoolE obj "requireZeroNativeDecide" s!"{ctx}.unboundedFloor" true
      let requireParametricScale ← optBoolE obj "requireParametricScale" s!"{ctx}.unboundedFloor" true
      let requireFailClosedFault ← optBoolE obj "requireFailClosedFault" s!"{ctx}.unboundedFloor" true
      let requireDifferentialHostOracle ← optBoolE obj "requireDifferentialHostOracle" s!"{ctx}.unboundedFloor" false
      let minCegisRounds ← optNatE obj "minCegisRounds" s!"{ctx}.unboundedFloor" 1
      .ok { requireZeroSorry, requireZeroNativeDecide, requireParametricScale,
            requireFailClosedFault, requireDifferentialHostOracle, minCegisRounds }

private def parseActionBudgetE (j : Json) (ctx : String) : Except String AggressiveActionBudget := do
  let targetName ← reqStrE j "targetName" ctx
  let riskTier ← optStrE j "riskTier" ctx "high"
  let boundedScales ← natListE j "boundedScales" ctx
  let boundaryValues ← optNatListE j "boundaryValues" ctx
  let simSamples ← optNatE j "simSamples" ctx 0
  let simSteps ← optNatE j "simSteps" ctx 0
  let tlcDepth ← optNatE j "tlcDepth" ctx 12
  let enableTlc ← optBoolE j "enableTlc" ctx false
  let enableApalache ← optBoolE j "enableApalache" ctx false
  let faultMutantPack ← strListE j "faultMutantPack" ctx false
  let unboundedObligations ← strListE j "unboundedObligations" ctx false
  let cegisMaxRounds ← optNatE j "cegisMaxRounds" ctx 2
  let hasDifferentialHostOracle ← optBoolE j "hasDifferentialHostOracle" ctx false
  .ok { targetName, riskTier, boundedScales, boundaryValues, simSamples, simSteps, tlcDepth,
        enableTlc, enableApalache, faultMutantPack, unboundedObligations, cegisMaxRounds,
        hasDifferentialHostOracle }

/-- Predicate characterizing whether one per-action aggressive budget satisfies
both bounded and unbounded floors. -/
def AggressiveActionBudget.meetsFloors
    (bf : BoundedAggressiveFloor) (uf : UnboundedObligationFloor)
    (b : AggressiveActionBudget) : Bool :=
  decide (bf.minSimSamples ≤ b.simSamples) &&
    decide (bf.minSimSteps ≤ b.simSteps) &&
    decide (bf.minScalePoints ≤ b.boundedScales.length) &&
    decide (uf.minCegisRounds ≤ b.cegisMaxRounds) &&
    !b.unboundedObligations.isEmpty &&
    (!uf.requireFailClosedFault || !b.faultMutantPack.isEmpty) &&
    (!uf.requireDifferentialHostOracle || b.hasDifferentialHostOracle)

/-- Serialize a validated `PortableAggressiveProfile` into a deterministic
execution plan JSON bridging bounded Quint runs and unbounded Lean checks. -/
def PortableAggressiveProfile.toPlanJson (p : PortableAggressiveProfile) : Json :=
  let totalScales := p.actionBudgets.foldl (fun acc b => acc + b.boundedScales.length) 0
  let totalFaultMutants := p.actionBudgets.foldl (fun acc b => acc + b.faultMutantPack.length) 0
  let totalUnbounded := p.actionBudgets.foldl (fun acc b => acc + b.unboundedObligations.length) 0
  Json.mkObj
    [ ("profileName", .str p.profileName),
      ("actionCount", Lean.toJson p.actionBudgets.length),
      ("totalScalePoints", Lean.toJson totalScales),
      ("totalFaultMutants", Lean.toJson totalFaultMutants),
      ("totalUnboundedObligations", Lean.toJson totalUnbounded),
      ("requireItfKernelReplay", .bool p.boundedFloor.requireItfKernelReplay),
      ("requireZeroSorry", .bool p.unboundedFloor.requireZeroSorry),
      ("requireZeroNativeDecide", .bool p.unboundedFloor.requireZeroNativeDecide),
      ("actions", .arr (p.actionBudgets.map fun b =>
        Json.mkObj
          [ ("targetName", .str b.targetName),
            ("riskTier", .str b.riskTier),
            ("boundedScales", Lean.toJson b.boundedScales),
            ("boundaryValues", Lean.toJson b.boundaryValues),
            ("simSamples", Lean.toJson b.simSamples),
            ("simSteps", Lean.toJson b.simSteps),
            ("tlcDepth", Lean.toJson b.tlcDepth),
            ("enableTlc", .bool b.enableTlc),
            ("enableApalache", .bool b.enableApalache),
            ("faultMutantPack", Lean.toJson b.faultMutantPack),
            ("unboundedObligations", Lean.toJson b.unboundedObligations),
            ("cegisMaxRounds", Lean.toJson b.cegisMaxRounds),
            ("hasDifferentialHostOracle", .bool b.hasDifferentialHostOracle) ]).toArray) ]

/-- Fail-closed parser and floor validator for fine-grained portable aggressive
JSON-POO profiles. Rejects disabled kernel hygiene (`requireZeroSorry = false`
or `requireZeroNativeDecide = false`), empty `actionBudgets`, or any per-action
budget violating the bounded or unbounded floors. -/
def parsePortableAggressiveProfileE (j : Json) (ctx : String := "aggressiveSchedule") :
    Except String PortableAggressiveProfile :=
  match reqStrE j "profileName" ctx with
  | .error e => .error e
  | .ok profileName =>
    match parseBoundedFloorE j ctx with
    | .error e => .error e
    | .ok bf =>
      match parseUnboundedFloorE j ctx with
      | .error e => .error e
      | .ok uf =>
        if !uf.requireZeroSorry || !uf.requireZeroNativeDecide then
          .error s!"{ctx}: kernel hygiene floors (requireZeroSorry, requireZeroNativeDecide) cannot be disabled"
        else
          match j.getObjVal? "actionBudgets" with
          | .ok (.arr xs) =>
            match xs.toList.mapM (fun x => parseActionBudgetE x s!"{ctx}.actionBudgets") with
            | .error e => .error e
            | .ok [] => .error s!"{ctx}: 'actionBudgets' must be non-empty"
            | .ok (hd :: tl) =>
              match (hd :: tl).find? (fun b => !b.meetsFloors bf uf) with
              | some bad =>
                  .error s!"{ctx}: actionBudget '{bad.targetName}' violates bounded/unbounded safety floor"
              | none =>
                  .ok { profileName := profileName, boundedFloor := bf,
                        unboundedFloor := uf, actionBudgets := hd :: tl }
          | _ => .error s!"{ctx}: missing or non-array 'actionBudgets'"

/-- **Kernel Non-Weakening Theorem for Portable Aggressive Profiles**: every
accepted `PortableAggressiveProfile` preserves strict kernel hygiene
(`requireZeroSorry = true`, `requireZeroNativeDecide = true`), is non-empty,
and satisfies `AggressiveActionBudget.meetsFloors` on EVERY per-action budget. -/
theorem parsePortableAggressiveProfileE_enforces_floors
    (j : Json) (ctx : String) (prof : PortableAggressiveProfile)
    (hOk : parsePortableAggressiveProfileE j ctx = .ok prof) :
    prof.unboundedFloor.requireZeroSorry = true ∧
      prof.unboundedFloor.requireZeroNativeDecide = true ∧
      prof.actionBudgets ≠ [] ∧
      (∀ b ∈ prof.actionBudgets, b.meetsFloors prof.boundedFloor prof.unboundedFloor = true) := by
  unfold parsePortableAggressiveProfileE at hOk
  cases hN : reqStrE j "profileName" ctx with
  | error _ => simp [hN] at hOk
  | ok pName =>
    simp only [hN] at hOk
    cases hBf : parseBoundedFloorE j ctx with
    | error _ => simp [hBf] at hOk
    | ok bf =>
      simp only [hBf] at hOk
      cases hUf : parseUnboundedFloorE j ctx with
      | error _ => simp [hUf] at hOk
      | ok uf =>
        simp only [hUf] at hOk
        by_cases hHyg : (!uf.requireZeroSorry || !uf.requireZeroNativeDecide) = true
        · simp [hHyg] at hOk
        · simp only [hHyg, Bool.false_eq_true, ↓reduceIte] at hOk
          have hSorry : uf.requireZeroSorry = true := by
            cases hS : uf.requireZeroSorry
            · simp [hS] at hHyg
            · rfl
          have hNative : uf.requireZeroNativeDecide = true := by
            cases hD : uf.requireZeroNativeDecide
            · simp [hD] at hHyg
            · rfl
          cases hArr : j.getObjVal? "actionBudgets" with
          | error _ => simp [hArr] at hOk
          | ok val =>
            simp only [hArr] at hOk
            cases val with
            | arr xs =>
              simp only at hOk
              cases hParse : xs.toList.mapM (fun x => parseActionBudgetE x s!"{ctx}.actionBudgets") with
              | error _ => simp [hParse] at hOk
              | ok budgets =>
                simp only [hParse] at hOk
                cases budgets with
                | nil => cases hOk
                | cons hd tl =>
                  cases hFind : (hd :: tl).find? (fun b => !b.meetsFloors bf uf) with
                  | some _ => simp [hFind] at hOk
                  | none =>
                    simp only [hFind] at hOk
                    injection hOk with hEq; subst hEq
                    refine ⟨hSorry, hNative, by simp, ?_⟩
                    intro b hMem
                    have hFalse := List.find?_eq_none.mp hFind b hMem
                    cases hM : b.meetsFloors bf uf
                    · simp [hM] at hFalse
                    · rfl
            | null => cases hOk
            | bool _ => cases hOk
            | num _ => cases hOk
            | str _ => cases hOk
            | obj _ => cases hOk

/-! ## 2. Multi-Layer C4-Guarded JSON Prototype Chain & Generic `$file` Resolution -/

/-- Fold an arbitrary chain of JSON prototype overlays on top of `baseJson`
under C4 `$sealed`/`$appendOnly`/`$min`/`$max` enforcement, followed by
late-bound `${self.*}` / `{"$ref": "self.*"}` resolution. -/
def composeConfigChainE (baseJson : Json := defaultConfigJson)
    (overlays : List Json) (ctx : String := "challenge-proto") :
    Except String Json := do
  let merged ← overlays.foldlM (fun acc ov => jsonCheckedMergeE acc ov ctx) baseJson
  .ok (interpolateProtoPaths "self" merged merged)

private def resolveRelOrAbsPath (rootDir? : Option System.FilePath) (rel : String) :
    System.FilePath :=
  let p := System.FilePath.mk rel
  if p.isAbsolute then p
  else match rootDir? with
    | some r => r / p
    | none => p

/-- Recursively resolve any generic `{"$file": "<path>"}` node (raw UTF-8 text
string) or `{"$jsonFile": "<path>"}` node (parsed JSON document) inside
arbitrary JSON prototypes against an optional `rootDir?` — works uniformly for
both built-in and user-defined slots (source files, benchmark reports, etc.). -/
def resolveFileRefsIO (rootDir? : Option System.FilePath := none) :
    Nat → Json → IO (Except String Json)
  | 0, j => pure (.ok j)
  | fuel + 1, .arr xs => do
      let mut out : Array Json := #[]
      for x in xs do
        match ← resolveFileRefsIO rootDir? fuel x with
        | .error err => return .error err
        | .ok x' => out := out.push x'
      pure (.ok (.arr out))
  | fuel + 1, .obj m => do
      match m.toList with
      | [("$file", .str rel)] =>
          let fullPath := resolveRelOrAbsPath rootDir? rel
          try
            let text ← IO.FS.readFile fullPath
            pure (.ok (.str text))
          catch e =>
            pure (.error s!"failed to load $file '{fullPath}': {e}")
      | [("$jsonFile", .str rel)] =>
          let fullPath := resolveRelOrAbsPath rootDir? rel
          try
            let text ← IO.FS.readFile fullPath
            match Json.parse text with
            | .error err =>
                pure (.error s!"failed to parse $jsonFile '{fullPath}': {err}")
            | .ok parsed =>
                resolveFileRefsIO rootDir? fuel parsed
          catch e =>
            pure (.error s!"failed to load $jsonFile '{fullPath}': {e}")
      | entries =>
          let mut out : List (String × Json) := []
          for (k, v) in entries do
            match ← resolveFileRefsIO rootDir? fuel v with
            | .error err => return .error err
            | .ok v' => out := out ++ [(k, v')]
          pure (.ok (Json.mkObj out))
  | _, scalar => pure (.ok scalar)

private def extractOptStrListE (j : Json) (k ctx : String) : Except String (List String) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr xs) =>
      xs.toList.mapM fun
        | .str s => if s.isEmpty then .error s!"{ctx}: '{k}' entries must be non-empty" else .ok s
        | _ => .error s!"{ctx}: '{k}' must be a string array"
  | .ok _ => .error s!"{ctx}: '{k}' must be a string array"

/-- Default open prototype registry for JSON-POO self-scheduling, combining
`builtinRegistry` with `concurrencyRegistry` and fine-grained
`"aggressive-portable-profile"` validation (extensible via list prepend). -/
def defaultScheduleRegistry : PrototypeRegistry Target :=
  builtinRegistry ++ concurrencyRegistry ++ protocolConcurrencyRegistry ++
    dispatchAndSafepointRegistry ++ refutationExtensionRegistry ++
    [ ("design-challenge", designChallenge),
      ("overlay-backward", overlayBackward),
      ("aggressive-portable-profile",
        addStage
          { name := "aggressive-portable-profile"
            category := "aggressive-schedule"
            sealed := true
            run := fun _ target =>
              match target.metadata.getObjVal? "aggressiveSchedule" with
              | .error _ =>
                  .vacuous "aggressive-portable-profile requires 'aggressiveSchedule' slot in resolved JSON prototype"
              | .ok schedJson =>
                  match parsePortableAggressiveProfileE schedJson "aggressiveSchedule" with
                  | .error err =>
                      .refuted "aggressive-portable-profile:invalid"
                        (Json.mkObj [("error", .str err)])
                  | .ok prof =>
                      .passed (prof.toPlanJson) }) ]

/-- Materialize a multi-layer JSON prototype chain on top of `defaultConfigJson`
under C4 enforcement, resolving ANY prototype names from `registry` (and optional
`"pipelineName"` / `"tags"`), preserving all sealed stages and monotonic budget
floors via `sealedExtend`. -/
def applyJsonPrototypeChain
    (base : Pipeline Target := defaultPipeline)
    (overlays : List Json)
    (registry : PrototypeRegistry Target := defaultScheduleRegistry)
    (ctx : String := "challenge-proto") : Except String (Pipeline Target × Json) := do
  let merged ← composeConfigChainE defaultConfigJson overlays ctx
  let pipe0 ← materializeMergedConfigE base merged registry ctx
  let pipe1 ← match merged.getObjVal? "pipelineName" with
    | .error _ => .ok pipe0
    | .ok (.str s) =>
        if s.isEmpty then .error s!"{ctx}: 'pipelineName' must be non-empty"
        else .ok { pipe0 with name := s }
    | .ok _ => .error s!"{ctx}: 'pipelineName' must be a string"
  let extraTags ← extractOptStrListE merged "tags" ctx
  .ok ({ pipe1 with tags := pipe1.tags ++ extraTags }, merged)

/-- Execute a self-scheduled JSON prototype chain against `baseTarget`, running
all matching pluggable `hydrators` and returning the standard `Report`. -/
def runJsonPrototypeChain
    (base : Pipeline Target := defaultPipeline)
    (baseTarget : Target)
    (overlays : List Json)
    (registry : PrototypeRegistry Target := defaultScheduleRegistry)
    (hydrators : HydratorRegistry := builtinHydrators)
    (ctx : String := "challenge-proto") : Except String Report := do
  let (pipe, merged) ← applyJsonPrototypeChain base overlays registry ctx
  let hydrated ← hydrateTargetWithE hydrators merged baseTarget
  .ok (pipe.run hydrated)

/-- IO convenience wrapper resolving generic `{"$file": "..."}` references from
disk before running `runJsonPrototypeChain`. -/
def runJsonPrototypeChainIO
    (base : Pipeline Target := defaultPipeline)
    (baseTarget : Target)
    (overlays : List Json)
    (rootDir? : Option System.FilePath := none)
    (registry : PrototypeRegistry Target := defaultScheduleRegistry)
    (hydrators : HydratorRegistry := builtinHydrators)
    (ctx : String := "challenge-proto") : IO (Except String Report) := do
  let mut resolved : List Json := []
  for ov in overlays do
    match ← resolveFileRefsIO rootDir? 32 ov with
    | .error err => return .error err
    | .ok j' => resolved := resolved ++ [j']
  pure (runJsonPrototypeChain base baseTarget resolved registry hydrators ctx)

/-! ## 3. Dynamic Self-Describing Capability Reflection (Zero Hardcoding) -/

/-- Dynamically reflect any `(base, registry, hydrators)` into portable JSON so
users or LLMs can discover available prototypes, hydrator slots, sealed stages,
and C4 default policy contracts at runtime without hardcoded stage menus. -/
def capabilitiesJson
    (base : Pipeline Target := defaultPipeline)
    (registry : PrototypeRegistry Target := defaultScheduleRegistry)
    (hydrators : HydratorRegistry := builtinHydrators) : Json :=
  let sealedStages := (base.stages.filter fun s => s.sealed).map fun s => Json.str s.name
  Json.mkObj
    [ ("reportSchema", .str reportSchema),
      ("basePipeline", .str base.name),
      ("baseBudget", Lean.toJson base.budget),
      ("sealedStages", .arr sealedStages.toArray),
      ("defaultConfig", defaultConfigJson),
      ("prototypes", .arr (registry.map fun kv => Json.str kv.1).toArray),
      ("hydrators", .arr (hydrators.map fun kv => Json.str kv.1).toArray),
      ("supportsFileRef", .bool true),
      ("supportsSelfSuperInterpolation", .bool true),
      ("supportsAdditivePlusSlots", .bool true) ]

/-! ## 4. Kernel-Proved Non-Bypassability & Core Preservation Theorems -/

/-- **First-Layer C4 Sealed Non-Bypassability**: any leading overlay attempting
to tamper with a `$sealed` anti-translator flag fails closed in
`applyJsonPrototypeChain`. -/
theorem applyJsonPrototypeChain_rejects_sealed_override
    (base : Pipeline Target)
    (o : Std.TreeMap.Raw String Json compare) (rest : List Json)
    (registry : PrototypeRegistry Target) (ctx k : String) (v : Json)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hSealed : (jMetaStringList defaultConfigJson "$sealed").contains k = true) :
    (applyJsonPrototypeChain base (.obj o :: rest) registry ctx).isOk = false := by
  have hMerge : (jsonCheckedMergeE defaultConfigJson (.obj o) ctx).isOk = false :=
    jsonCheckedMergeE_rejects_sealed_override _ o ctx k v hMem hNotMeta hNoPlus hSealed
  unfold applyJsonPrototypeChain composeConfigChainE
  dsimp only [List.foldlM, bind, Except.bind]
  cases hM : jsonCheckedMergeE defaultConfigJson (.obj o) ctx with
  | error _ => rfl
  | ok _ => rw [hM] at hMerge; cases hMerge

/-- **First-Layer C4 Monotonic Floor Non-Bypassability**: any leading overlay
attempting to lower a `$min` search floor fails closed in
`applyJsonPrototypeChain`. -/
theorem applyJsonPrototypeChain_rejects_below_min
    (base : Pipeline Target)
    (o : Std.TreeMap.Raw String Json compare) (rest : List Json)
    (registry : PrototypeRegistry Target) (ctx k : String) (v : Json) (floor n : Nat)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hFloor : lookupMin? (jMetaMinMap defaultConfigJson) k = some floor)
    (hVal : jNatOfJson? v = some n)
    (hLt : n < floor) :
    (applyJsonPrototypeChain base (.obj o :: rest) registry ctx).isOk = false := by
  have hMerge : (jsonCheckedMergeE defaultConfigJson (.obj o) ctx).isOk = false :=
    jsonCheckedMergeE_rejects_below_min _ o ctx k v floor n hMem hNotMeta hNoPlus hFloor hVal hLt
  unfold applyJsonPrototypeChain composeConfigChainE
  dsimp only [List.foldlM, bind, Except.bind]
  cases hM : jsonCheckedMergeE defaultConfigJson (.obj o) ctx with
  | error _ => rfl
  | ok _ => rw [hM] at hMerge; cases hMerge

/-- Core preservation relation between a base `Target` and a hydrated `Target`:
inherited witnesses, backward probes, mutants, contract nodes, and every prior
probe are strictly retained. -/
def CorePreserved (t0 t1 : Target) : Prop :=
  t1.positiveWitnesses = t0.positiveWitnesses ∧
  t1.backwardProbes = t0.backwardProbes ∧
  t1.mutants = t0.mutants ∧
  t1.contractNodes = t0.contractNodes ∧
  (∀ g ∈ t0.hostGuards, g ∈ t1.hostGuards) ∧
  (∀ s ∈ t0.surfaceProbes, s ∈ t1.surfaceProbes) ∧
  (∀ c ∈ t0.crossTableProbes, c ∈ t1.crossTableProbes) ∧
  (∀ m ∈ t0.matrixProbes, m ∈ t1.matrixProbes)

theorem CorePreserved.refl (t : Target) : CorePreserved t t :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem CorePreserved.trans {a b c : Target}
    (hab : CorePreserved a b) (hbc : CorePreserved b c) : CorePreserved a c :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.1.trans hab.2.2.1,
   hbc.2.2.2.1.trans hab.2.2.2.1,
   fun x h => hbc.2.2.2.2.1 x (hab.2.2.2.2.1 x h),
   fun x h => hbc.2.2.2.2.2.1 x (hab.2.2.2.2.2.1 x h),
   fun x h => hbc.2.2.2.2.2.2.1 x (hab.2.2.2.2.2.2.1 x h),
   fun x h => hbc.2.2.2.2.2.2.2 x (hab.2.2.2.2.2.2.2 x h)⟩

private theorem foldlM_hydrators_preserves
    (resolvedJson : Json) :
    ∀ (hs : HydratorRegistry) (t0 t1 : Target),
      (∀ entry ∈ hs, ∀ v t t', entry.2 v t = .ok t' → CorePreserved t t') →
      hs.foldlM (fun acc (slot, fn) =>
        match resolvedJson.getObjVal? slot with
        | .error _ => Except.ok acc
        | .ok v => fn v acc) t0 = .ok t1 →
      CorePreserved t0 t1
  | [], t0, t1, _, hOk => by
      dsimp only [List.foldlM, pure, Except.pure] at hOk
      injection hOk with hEq; subst hEq
      exact CorePreserved.refl t0
  | (slot, fn) :: rest, t0, t1, hAll, hOk => by
      dsimp only [List.foldlM, bind, Except.bind] at hOk
      have hHead := hAll (slot, fn) List.mem_cons_self
      have hTail : ∀ e ∈ rest, ∀ v t t', e.2 v t = .ok t' → CorePreserved t t' :=
        fun e he => hAll e (List.mem_cons_of_mem _ he)
      cases hGet : resolvedJson.getObjVal? slot with
      | error _ =>
          rw [hGet] at hOk
          exact foldlM_hydrators_preserves resolvedJson rest t0 t1 hTail hOk
      | ok v =>
          rw [hGet] at hOk
          dsimp only at hOk
          cases hStep : fn v t0 with
          | error _ => rw [hStep] at hOk; cases hOk
          | ok tMid =>
              rw [hStep] at hOk
              dsimp only at hOk
              exact (hHead v t0 tMid hStep).trans
                (foldlM_hydrators_preserves resolvedJson rest tMid t1 hTail hOk)

/-- **Universal Pluggable Hydrator Preservation Theorem**: for ANY user-supplied
or built-in `HydratorRegistry` whose hydrators are core-preserving,
`hydrateTargetWithE` preserves all inherited witnesses, backward probes,
mutants, contract nodes, and existing probes. -/
theorem hydrateTargetWith_preserves_core
    (hydrators : HydratorRegistry) (resolvedJson : Json) (baseTarget hydrated : Target)
    (hAll : ∀ entry ∈ hydrators, ∀ v t t', entry.2 v t = .ok t' → CorePreserved t t')
    (hOk : hydrateTargetWithE hydrators resolvedJson baseTarget = .ok hydrated) :
    CorePreserved baseTarget hydrated := by
  unfold hydrateTargetWithE at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hF : hydrators.foldlM (fun acc (slot, fn) =>
      match resolvedJson.getObjVal? slot with
      | .error _ => Except.ok acc
      | .ok v => fn v acc) baseTarget with
  | error _ => rw [hF] at hOk; cases hOk
  | ok t1 =>
      rw [hF] at hOk
      injection hOk with hEq; subst hEq
      exact foldlM_hydrators_preserves resolvedJson hydrators baseTarget t1 hAll hF

/-- **Builtin Hydrator Core Preservation**: instantiates
`hydrateTargetWith_preserves_core` for `builtinHydrators`. -/
theorem hydrateTargetWith_builtin_preserves_core
    (resolvedJson : Json) (baseTarget hydrated : Target)
    (hOk : hydrateTargetWithE builtinHydrators resolvedJson baseTarget = .ok hydrated) :
    CorePreserved baseTarget hydrated := by
  apply hydrateTargetWith_preserves_core builtinHydrators resolvedJson baseTarget hydrated _ hOk
  intro entry hMem v t t' hStep
  simp only [builtinHydrators, hyperReplayHydrators, fieldDisciplineHydrators,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [bind, Except.bind] at hStep;
     split at hStep
     · cases hStep
     · injection hStep with hEq; subst hEq
       refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
         intro x hx <;>
         first | exact hx | exact List.mem_append_left _ hx)

end LeanPoo.Challenge
