/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Executable Control & Axiom Audit for `LeanPoo.Challenge.SurfaceModel` and
  `LeanPoo.Challenge.JsonSchedule` (`Tests/ChallengeSurfaceAndJson.lean`).

  Verifies:
  1. `surface-coverage` detects omitted sibling host mutators/allocators and
     rejects vacuous zero-match scans.
  2. `cross-table` detects cross-table metadata drift, missing right-table
     keys, incomplete Cartesian flag matrices, and failing parity cells.
  3. Open multi-layer JSON-POO prototype scheduling (`runJsonPrototypeChain`):
     - Users and LLM agents freely compose arbitrary custom JSON slots,
       `${self.*}` / `${super.*}` interpolation, and additive `"prototypes+"`
       without modifying Lean core or hitting closed key menus.
     - Custom stages & custom `HydratorRegistry` entries plug in cleanly.
     - C4 `$sealed` and `$min` floors fail closed across multi-layer chains.
  4. Zero `sorryAx` and zero `Lean.ofReduceBool` across all new theorems.
-/

import LeanPoo.Challenge.JsonSchedule
import LeanPoo.FFI.BusinessExports

namespace Tests.ChallengeSurfaceAndJson

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Challenge

/-! ## 1. Minimal Sound Base Target -/

private structure MiniState where
  armed : Bool
  breached : Bool
  deriving DecidableEq, Repr

private inductive MiniAction where
  | safeOp
  | breachOp
  deriving DecidableEq, Repr

private def allMiniStates : List MiniState :=
  [ { armed := false, breached := false },
    { armed := true,  breached := false },
    { armed := true,  breached := true  } ]

private def miniSpec : BusinessSpec MiniState MiniAction where
  name := "mini-enclave"
  protocol :=
    { inv := fun s => !s.breached
      authorized := fun _ _ => True
      transition := fun s _ s' => s' = { s with armed := true }
      step_sound := fun _ _ _ h _ hEq => by subst hEq; exact h }
  threats :=
    [ { name := "enclave-breach"
        isAttack := fun s => s.breached } ]

private def safeMiniSys : BackwardSystem MiniState MiniAction :=
  BackwardSystem.ofForwardStep
    (fun s => !s.breached)
    allMiniStates
    (fun s => [(.safeOp, { s with armed := true })])

private def buggyMiniSys : BackwardSystem MiniState MiniAction :=
  BackwardSystem.ofForwardStep
    (fun s => !s.breached)
    allMiniStates
    (fun s => [(.breachOp, { s with armed := true, breached := true })])

private def encodeMiniTrace (tr : AttackTrace MiniState MiniAction) : Json :=
  Json.mkObj [("steps", Lean.toJson tr.steps.length)]

private def baseSafeTarget : Target :=
  { name := "mini-enclave-target"
    positiveWitnesses := [("safe-enclave-transition", true)]
    backwardProbes :=
      [BackwardProbe.ofBusinessSpec "mini-safe-bfs" miniSpec safeMiniSys allMiniStates encodeMiniTrace]
    mutants :=
      [MutantProbe.ofBackwardSpec "drop-enclave-trap" miniSpec buggyMiniSys allMiniStates 6 64]
    contractNodes :=
      [ { id := "enclave-guard", rank := 0, assumes := [], guarantees := ["enclave-confined"] } ] }

/-! ## 2. Surface-Coverage Exhaustiveness (Omitted Sibling Detection) -/

private def sampleHeaderSource : String :=
  String.intercalate "\n"
    [ "/* header mutators */"
    , "#define ___HEADER_SET(x,h) (___UNTAG(x)[0]=(h))"
    , "#define ___SUBTYPESET(x,y) do { ___HEADER_SET(x, y); } while (0)"
    , "#define ___STILL_HDR_SET(x,y) do { ___HEADER_SET(x, y); } while (0)" ]

private def omittedSiblingProbe : SurfaceCoverageProbe :=
  { label := "header-mutators"
    filePath := "include/ops.h.in"
    sourceText := sampleHeaderSource
    lineMustContain := ["#define", "___HEADER_SET"]
    extractPrefix := "#define "
    modeledSites := ["___HEADER_SET", "___STILL_HDR_SET"] }

private def completeSurfaceProbe : SurfaceCoverageProbe :=
  { omittedSiblingProbe with
    modeledSites := ["___HEADER_SET", "___SUBTYPESET", "___STILL_HDR_SET"] }

private def vacuousSurfaceProbe : SurfaceCoverageProbe :=
  { omittedSiblingProbe with
    lineMustContain := ["#define", "___NONEXISTENT_MACRO_TOKEN"] }

#guard discoverSurfaceSites omittedSiblingProbe == ["___HEADER_SET", "___SUBTYPESET", "___STILL_HDR_SET"]
#guard unmodeledSurfaceSites omittedSiblingProbe == ["___SUBTYPESET"]
#guard (surfaceCoverageStage.run {} { baseSafeTarget with surfaceProbes := [omittedSiblingProbe] }).isPassed == false
#guard (surfaceCoverageStage.run {} { baseSafeTarget with surfaceProbes := [completeSurfaceProbe] }).isPassed == true
#guard match surfaceCoverageStage.run {} { baseSafeTarget with surfaceProbes := [vacuousSurfaceProbe] } with
  | .vacuous _ => true
  | _ => false
#guard (surfaceCoverageStage.run {} baseSafeTarget).isPassed == false

/-! ## 3. Cross-Table Consistency & Cartesian Flag-Matrix Parity -/

private def samplePrimTableText : String :=
  String.intercalate "\n"
    [ "(##gc-hash-table-set! (side-effects #t))"
    , "(##primitive-trylock! (side-effects #t))" ]

private def sampleBuggyInlinerText : String :=
  String.intercalate "\n"
    [ "(targ-inliner \"##gc-hash-table-set!\" #f)"
    , "(targ-ifjump-simp-se-u \"##primitive-trylock!\")" ]

private def sampleFixedInlinerText : String :=
  String.intercalate "\n"
    [ "(targ-inliner \"##gc-hash-table-set!\" 'expr)"
    , "(targ-ifjump-simp-se-u \"##primitive-trylock!\")" ]

private def primClassifiers : List (String × String) :=
  [("side-effecting", "side-effects #t"), ("pure", "side-effects #f")]

private def inlinerClassifiers : List (String × String) :=
  [("expr", "'expr"), ("se-jump", "targ-ifjump-simp-se-u"), ("pure-dropped", "#f")]

private def effectAllowedPairs : List (String × String) :=
  [("side-effecting", "expr"), ("side-effecting", "se-jump"), ("pure", "pure-dropped")]

private def buggyCrossTableProbe : CrossTableProbe :=
  { label := "prim-vs-inliner-se"
    leftTableName := "prim-table-ext.scm"
    rightTableName := "jump-inliners.scm"
    leftEntries := extractKeyWindowTags samplePrimTableText ["##gc-hash-table-set!", "##primitive-trylock!"] primClassifiers 0
    rightEntries := extractKeyWindowTags sampleBuggyInlinerText ["##gc-hash-table-set!", "##primitive-trylock!"] inlinerClassifiers 0
    allowedPairs := effectAllowedPairs }

private def fixedCrossTableProbe : CrossTableProbe :=
  { buggyCrossTableProbe with
    rightEntries := extractKeyWindowTags sampleFixedInlinerText ["##gc-hash-table-set!", "##primitive-trylock!"] inlinerClassifiers 0 }

#guard (crossTableStage.run {} { baseSafeTarget with crossTableProbes := [buggyCrossTableProbe] }).isPassed == false
#guard (crossTableStage.run {} { baseSafeTarget with crossTableProbes := [fixedCrossTableProbe] }).isPassed == true

private def flagAxes : List (String × List String) :=
  [("weak_keys", ["0", "1"]), ("mem_alloc", ["0", "1"]), ("scheme_index", ["0", "1"])]

private def completeFlagMatrix : MatrixParityProbe :=
  MatrixParityProbe.ofEvaluator "gcht-key-moved-flags" flagAxes fun coord =>
    let memAlloc := coord.contains ("mem_alloc", "1")
    let schemeIdx := coord.contains ("scheme_index", "1")
    let trackMoved := memAlloc && !schemeIdx
    if schemeIdx && trackMoved then .error "SCHEME_INDEX must never set KEY_MOVED" else .ok ()

private def incompleteFlagMatrix : MatrixParityProbe :=
  { completeFlagMatrix with cells := completeFlagMatrix.cells.drop 1 }

private def failingFlagMatrix : MatrixParityProbe :=
  MatrixParityProbe.ofEvaluator "buggy-nursery-flags" flagAxes fun coord =>
    let schemeIdx := coord.contains ("scheme_index", "1")
    if schemeIdx then .error "buggy nursery sets KEY_MOVED on SCHEME_INDEX" else .ok ()

#guard completeFlagMatrix.cells.length == 8
#guard (crossTableStage.run {} { baseSafeTarget with matrixProbes := [completeFlagMatrix] }).isPassed == true
#guard match crossTableStage.run {} { baseSafeTarget with matrixProbes := [incompleteFlagMatrix] } with
  | .openGap _ => true
  | _ => false
#guard match crossTableStage.run {} { baseSafeTarget with matrixProbes := [failingFlagMatrix] } with
  | .refuted _ _ => true
  | _ => false

/-! ## 4. Open Multi-Layer JSON-POO Self-Scheduling (Zero Closed Key Menu) -/

/-- Custom domain prototype reading arbitrary user/LLM JSON slots directly from
`target.metadata` without modifying `LeanPoo.Challenge` core! -/
private def customDomainSlotProto : Mixin Target :=
  addStage
    { name := "custom-domain-slot"
      category := "domain-extension"
      sealed := false
      run := fun _ target =>
        match (target.metadata.getObjValAs? String "renderedLabel").toOption with
        | some "arm64-gambit" => .passed (Json.mkObj [("matched", .str "arm64-gambit")])
        | other => .rejected "domain-slot-mismatch" s!"got {repr other}" target.metadata }

private def extendedRegistry : PrototypeRegistry Target :=
  ("custom-domain-slot", customDomainSlotProto) :: builtinRegistry

/-- Layer 1: reusable domain base prototype (declares arbitrary open slots,
`$min` floor, and `surface-coverage`). -/
private def domainLayerJson : Json :=
  Json.mkObj
    [ ("arch", .str "arm64"),
      ("project", .str "gambit"),
      ("renderedLabel", .str "${self.arch}-${self.project}"),
      ("maxDepth", .num 10),
      ("prototypes", .arr #[.str "surface-coverage"]),
      ("surfaceProbes", .arr #[
        Json.mkObj
          [ ("label", .str "header-mutators"),
            ("filePath", .str "include/ops.h.in"),
            ("sourceText", .str sampleHeaderSource),
            ("lineMustContain", .arr #[.str "#define", .str "___HEADER_SET"]),
            ("extractPrefix", .str "#define "),
            ("modeledSites", .arr #[.str "___HEADER_SET", .str "___SUBTYPESET", .str "___STILL_HDR_SET"]) ]
      ]) ]

/-- Layer 2: caller/LLM self-scheduled overlay extending `prototypes+` additively
with `cross-table` and `custom-domain-slot` plus declarative `crossTableProbes`. -/
private def taskLayerJson : Json :=
  Json.mkObj
    [ ("pipelineName", .str "multi-layer-json-proto"),
      ("prototypes+", .arr #[.str "cross-table", .str "custom-domain-slot"]),
      ("tags", .arr #[.str "open-proto"]),
      ("crossTableProbes", .arr #[
        Json.mkObj
          [ ("label", .str "prim-vs-inliner-se"),
            ("leftTableName", .str "prim-table-ext.scm"),
            ("rightTableName", .str "jump-inliners.scm"),
            ("leftEntries", .arr #[.arr #[.str "##gc-hash-table-set!", .str "side-effecting"]]),
            ("rightEntries", .arr #[.arr #[.str "##gc-hash-table-set!", .str "expr"]]),
            ("allowedPairs", .arr #[.arr #[.str "side-effecting", .str "expr"]]) ]
      ]) ]

private def multiLayerPassCheck : Bool :=
  match runJsonPrototypeChain defaultPipeline baseSafeTarget [domainLayerJson, taskLayerJson]
      extendedRegistry builtinHydrators with
  | .ok rep =>
      rep.overallPassed &&
      rep.results.length == 6 &&
      rep.pipelineName == "multi-layer-json-proto" &&
      rep.budget.maxDepth == 10
  | .error _ => false

#guard multiLayerPassCheck == true

-- Omitted sibling injected dynamically via JSON layer fails closed in `surface-coverage`.
private def omittedSiblingOverlay : Json :=
  Json.mkObj
    [ ("prototypes", .arr #[.str "surface-coverage"]),
      ("surfaceProbes", .arr #[
        Json.mkObj
          [ ("label", .str "header-mutators"),
            ("sourceText", .str sampleHeaderSource),
            ("lineMustContain", .arr #[.str "#define", .str "___HEADER_SET"]),
            ("extractPrefix", .str "#define "),
            ("modeledSites", .arr #[.str "___HEADER_SET"]) ]
      ]) ]

#guard match runJsonPrototypeChain defaultPipeline baseSafeTarget [omittedSiblingOverlay] with
  | .ok rep => !rep.overallPassed
  | .error _ => false

-- C4 `$sealed` and `$min` floors fail closed even across multi-layer prototype chains.
#guard (applyJsonPrototypeChain defaultPipeline [Json.mkObj [("requireMutantKill", .bool false)]]).isOk == false
#guard (applyJsonPrototypeChain defaultPipeline [domainLayerJson, Json.mkObj [("requireNonVacuity", .bool false)]]).isOk == false
#guard (applyJsonPrototypeChain defaultPipeline [Json.mkObj [("maxDepth", .num 1)]]).isOk == false

-- Dynamic reflection reflects any extended registry without hardcoding.
#guard match (capabilitiesJson defaultPipeline extendedRegistry builtinHydrators).getObjVal? "prototypes" with
  | .ok (.arr xs) => xs.size == extendedRegistry.length
  | _ => false

-- C11 FFI string-ABI exports work cleanly.
#guard (Lean.Json.parse LeanPoo.FFI.exportChallengeCapabilities).isOk == true
#guard match Lean.Json.parse (LeanPoo.FFI.exportChallengeScheduleJson domainLayerJson.compress) with
  | .ok j => (j.getObjValAs? Bool "ok").toOption == some true
  | .error _ => false
#guard match Lean.Json.parse (LeanPoo.FFI.exportChallengeScheduleJson "{\"requireMutantKill\":false}") with
  | .ok j => (j.getObjValAs? Bool "ok").toOption == some false
  | .error _ => false

-- Fine-grained portable aggressive schedule (bounded Quint <-> unbounded Lean) via JSON-POO chain.
private def aggressivePortableOverlay : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "aggressive-portable-profile"]),
      ("aggressiveSchedule", Json.mkObj
        [ ("profileName", .str "high-risk-concurrent-seam"),
          ("boundedFloor", Json.mkObj
            [ ("minSimSamples", .num 1000),
              ("minSimSteps", .num 16),
              ("minScalePoints", .num 3),
              ("requireItfKernelReplay", .bool true) ]),
          ("unboundedFloor", Json.mkObj
            [ ("requireZeroSorry", .bool true),
              ("requireZeroNativeDecide", .bool true),
              ("requireParametricScale", .bool true),
              ("requireFailClosedFault", .bool true),
              ("requireDifferentialHostOracle", .bool true),
              ("minCegisRounds", .num 2) ]),
          ("actionBudgets", .arr #[
            Json.mkObj
              [ ("targetName", .str "release_quorum_write"),
                ("riskTier", .str "critical"),
                ("boundedScales", .arr #[.num 2, .num 4, .num 8]),
                ("boundaryValues", .arr #[.num 0, .num 1, .num 65535]),
                ("simSamples", .num 5000),
                ("simSteps", .num 32),
                ("tlcDepth", .num 18),
                ("enableTlc", .bool true),
                ("faultMutantPack", .arr #[.str "silent-fallback-permit", .str "hardcoded-cap"]),
                ("unboundedObligations", .arr #[.str "ParametricScaleLaw", .str "StatefulFailClosedLaw"]),
                ("cegisMaxRounds", .num 3),
                ("hasDifferentialHostOracle", .bool true) ]
          ]) ]) ]

private def weakenedAggressiveOverlay : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "aggressive-portable-profile"]),
      ("aggressiveSchedule", Json.mkObj
        [ ("profileName", .str "weakened-attempt"),
          ("unboundedFloor", Json.mkObj [("requireZeroSorry", .bool false)]),
          ("actionBudgets", .arr #[
            Json.mkObj
              [ ("targetName", .str "release_quorum_write"),
                ("boundedScales", .arr #[.num 2, .num 4]),
                ("simSamples", .num 1000),
                ("simSteps", .num 20),
                ("faultMutantPack", .arr #[.str "silent-fallback"]),
                ("unboundedObligations", .arr #[.str "ParametricScaleLaw"]),
                ("cegisMaxRounds", .num 2) ]
          ]) ]) ]

#guard match runJsonPrototypeChain defaultPipeline baseSafeTarget [aggressivePortableOverlay] with
  | .ok rep => rep.overallPassed
  | .error _ => false

#guard match runJsonPrototypeChain defaultPipeline baseSafeTarget [weakenedAggressiveOverlay] with
  | .ok rep => !rep.overallPassed
  | .error _ => false

/-! ## 5. Kernel Axiom Hygiene Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Challenge.parsePortableAggressiveProfileE_enforces_floors

#print axioms LeanPoo.Challenge.evalSurfaceCoverageProbes_rejects_empty
#print axioms LeanPoo.Challenge.evalSurfaceCoverageProbes_rejects_vacuous_discovery
#print axioms LeanPoo.Challenge.evalSurfaceCoverageProbes_rejects_unmodeled_sibling
#print axioms LeanPoo.Challenge.findCrossTableViolations_nonempty_of_disallowed
#print axioms LeanPoo.Challenge.findCrossTableViolations_nonempty_of_missing_right
#print axioms LeanPoo.Challenge.evalMatrixParityProbe_rejects_missing_coord
#print axioms LeanPoo.Challenge.evalMatrixParityProbe_rejects_failing_cell
#print axioms LeanPoo.Challenge.evalCrossTableAndMatrix_rejects_empty
#print axioms LeanPoo.Challenge.evalCrossTableAndMatrix_rejects_disallowed_pair
#print axioms LeanPoo.Challenge.evalCrossTableAndMatrix_rejects_incomplete_cartesian
#print axioms LeanPoo.Challenge.evalCrossTableAndMatrix_rejects_failing_matrix_cell
#print axioms LeanPoo.Challenge.surfaceCoverageStage_rejects_unmodeled_sibling
#print axioms LeanPoo.Challenge.crossTableStage_rejects_disallowed_pair
#print axioms LeanPoo.Challenge.crossTableStage_rejects_incomplete_cartesian
#print axioms LeanPoo.Challenge.applyJsonPrototypeChain_rejects_sealed_override
#print axioms LeanPoo.Challenge.applyJsonPrototypeChain_rejects_below_min
#print axioms LeanPoo.Challenge.hydrateTargetWith_preserves_core
#print axioms LeanPoo.Challenge.hydrateTargetWith_builtin_preserves_core

end Tests.ChallengeSurfaceAndJson
