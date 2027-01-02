/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Domain-Agnostic Pluggable Challenge Generator Protocol & Differential Algebra
  (`LeanPoo.Challenge.Generators`).

  Defines the pure, domain-agnostic architectural core for automated
  bug-hunting generators — completely free of target-specific OS, ISA, or
  language assumptions. Concrete deterministic engineering extractors (ABI
  header diffing, ISA/compiler emitters, protocol state extractors, etc.) plug
  into `ChallengeGenerator` and compose with these algebraic checkers:

  1. **Pluggable `ChallengeGenerator` Protocol (`GeneratorFinding`,
     `ChallengeGenerator`, `evalChallengeGenerators`)**: fail-closed stage
     interface with kernel-proved soundness (`rejects_empty`,
     `rejects_finding`, `passed_implies_all_clean`).
  2. **Translation-Table Divergence & Collision Algebra (`ConstMapping`,
     `TableDivergenceSpec`, `checkTableDivergence`)**: given ANY source-vs-target
     numeric constant table plus the handler's handled set and fallback mode,
     detects raw pass-through aliasing collisions (`srcVal ≠ dstVal` where
     `srcVal` collides with another target constant) and unhandled divergences.
  3. **Bitmask Guard & Field-Mask Parity Algebra (`BitmaskGuardSpec`,
     `FieldMaskParitySpec`, `checkBitmaskGuard`, `checkFieldMaskParity`)**:
     verifies fail-closed unknown-bit rejection and populated-field/bitmask
     consistency.
  4. **Structured Numeric & Symbol Constraint Algebra (`NumericRangeRule`,
     `AlignmentRule`, `checkStructuredConstraints`)**: checks arbitrary
     `StructuredNode` streams for forbidden symbols, numeric range bounds
     `[lo, hi]`, modulo alignment (`n % align == 0`), and per-scope duplicate
     label/symbol definitions.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.StructuralProbe

namespace LeanPoo.Challenge.Generators

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Challenge.Structural

/-! ## 1. Pluggable Challenge Generator Protocol -/

/-- One structured finding emitted by an automated `ChallengeGenerator`. -/
structure GeneratorFinding where
  generator : String
  severity : String
  filePath : String
  line : Nat
  symbol : String
  kind : String
  detail : String
  hint : String := ""
  deriving DecidableEq, Repr

instance : Lean.ToJson GeneratorFinding where
  toJson f :=
    Json.mkObj
      [ ("generator", .str f.generator),
        ("severity", .str f.severity),
        ("filePath", .str f.filePath),
        ("line", Lean.toJson f.line),
        ("symbol", .str f.symbol),
        ("kind", .str f.kind),
        ("detail", .str f.detail),
        ("hint", .str f.hint) ]

/-- Open pluggable automated Challenge generator. Downstream deterministic
engineering layers instantiate this with any domain/language scanner. -/
structure ChallengeGenerator where
  name : String
  category : String
  run : Unit → List GeneratorFinding

/-- Evaluate a list of `ChallengeGenerator`s fail-closed:
1. Empty generator list -> `.vacuous`.
2. Any finding emitted by any generator -> `.refuted`.
3. Zero findings across all generators -> `.passed`. -/
def evalChallengeGenerators (targetName : String)
    (gens : List ChallengeGenerator) : Verdict :=
  if gens.isEmpty then
    .vacuous s!"target '{targetName}' declares zero automated challenge generators"
  else
    let findings := gens.flatMap fun g => g.run ()
    match findings with
    | [] =>
        .passed (Json.mkObj
          [ ("generatorsRun", Lean.toJson gens.length),
            ("generatorNames", .arr (gens.map fun g => Json.str g.name).toArray),
            ("findingsCount", Lean.toJson (0 : Nat)) ])
    | f :: rest =>
        .refuted s!"generator:{f.generator}:{f.kind}"
          (Json.mkObj
            [ ("findingsCount", Lean.toJson (rest.length + 1)),
              ("findings", .arr ((f :: rest).map Lean.toJson).toArray) ])

theorem evalChallengeGenerators_rejects_empty (targetName : String) :
    (evalChallengeGenerators targetName []).isPassed = false := rfl

private theorem flatMap_mem_gen {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (x : α) (y : β), x ∈ xs → y ∈ f x → y ∈ xs.flatMap f
  | [], _, _, hMem, _ => by cases hMem
  | a :: xs, x, y, hMem, hY => by
      simp only [List.flatMap_cons, List.mem_append]
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact Or.inl hY
      · exact Or.inr (flatMap_mem_gen f xs x y hTail hY)

/-- **Kernel Soundness of Automated Generators**: if ANY registered generator
produces a `GeneratorFinding`, `evalChallengeGenerators` MUST fail closed. -/
theorem evalChallengeGenerators_rejects_finding
    (targetName : String) (gens : List ChallengeGenerator)
    (g : ChallengeGenerator) (f : GeneratorFinding)
    (hMem : g ∈ gens) (hFind : f ∈ g.run ()) :
    (evalChallengeGenerators targetName gens).isPassed = false := by
  unfold evalChallengeGenerators
  cases hEmp : gens.isEmpty with
  | true =>
      have hNil := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      have hIn : f ∈ gens.flatMap (fun x => x.run ()) :=
        flatMap_mem_gen (fun x => x.run ()) gens g f hMem hFind
      cases hAll : gens.flatMap (fun x => x.run ()) with
      | nil => rw [hAll] at hIn; cases hIn
      | cons _ _ => rfl

/-- **Passed Implies Every Generator Returned Zero Findings**. -/
theorem evalChallengeGenerators_passed_implies_all_clean
    (targetName : String) (gens : List ChallengeGenerator)
    (hPass : (evalChallengeGenerators targetName gens).isPassed = true) :
    gens ≠ [] ∧ ∀ g ∈ gens, g.run () = [] := by
  constructor
  · intro hNil; rw [hNil] at hPass; cases hPass
  · intro g hMem
    cases hRun : g.run () with
    | nil => rfl
    | cons f rest =>
        have hF := evalChallengeGenerators_rejects_finding targetName gens g f hMem
          (by rw [hRun]; exact List.mem_cons_self)
        rw [hF] at hPass; cases hPass

/-! ## 2. Generic Translation-Table Divergence & Collision Algebra -/

/-- One abstract numeric constant mapping between a source and target domain. -/
structure ConstMapping where
  constName : String
  sourceVal : Int
  targetVal : Int
  deriving DecidableEq, Repr

/-- Abstract observation of a translation handler extracted by deterministic
engineering tooling (independent of host language syntax). -/
structure TableDivergenceSpec where
  family : String
  filePath : String := "<host>"
  line : Nat := 0
  handlerName : String
  mappings : List ConstMapping
  handledSourceVals : List Int
  handledNames : List String := []
  rawPassthrough : Bool
  failClosedDefault : Bool
  /-- When `true` (e.g. a total value-translator whose default forwards raw
  values), every divergent mapping MUST be explicitly handled even when its
  numeric value does not alias another entry in `mappings`. -/
  requireAllDivergentHandled : Bool := false
  deriving DecidableEq, Repr

/-- Detect raw pass-through collisions and silent aliasing across ANY
source-vs-target numeric constant table. -/
def checkTableDivergence (spec : TableDivergenceSpec) : List GeneratorFinding :=
  let divergent := spec.mappings.filter fun m => m.sourceVal != m.targetVal
  let targetVals := spec.mappings.map ConstMapping.targetVal
  let isHandled (m : ConstMapping) : Bool :=
    spec.handledSourceVals.contains m.sourceVal || spec.handledNames.contains m.constName
  let rawPassFinding :=
    if spec.rawPassthrough && !divergent.isEmpty then
      let unhandled := divergent.filter fun m => !isHandled m
      let sample := String.intercalate ", "
        ((unhandled.take 4).map fun m => s!"{m.constName}({m.sourceVal}->{m.targetVal})")
      [{ generator := "table-divergence"
         severity := "P1"
         filePath := spec.filePath
         line := spec.line
         symbol := spec.handlerName
         kind := "raw-passthrough-divergence"
         detail := s!"handler '{spec.handlerName}' ({spec.family}) forwards raw input despite {divergent.length} divergent constant(s); sample unhandled: {sample}"
         hint := "translate supported constants explicitly and fail closed on unknown values" }]
    else []
  let collisionFindings := divergent.filterMap fun m =>
    if !isHandled m && !spec.failClosedDefault && targetVals.contains m.sourceVal then
      some
        { generator := "table-divergence"
          severity := "P1"
          filePath := spec.filePath
          line := spec.line
          symbol := spec.handlerName
          kind := "numeric-alias-collision"
          detail := s!"source {m.constName}={m.sourceVal} differs from target {m.targetVal} and aliases another target constant without a fail-closed default"
          hint := s!"explicitly handle or reject {m.constName} ({m.sourceVal})" }
    else none
  let missingDivergentFindings :=
    if spec.requireAllDivergentHandled then
      divergent.filterMap fun m =>
        if !isHandled m && !targetVals.contains m.sourceVal then
          some
            { generator := "table-divergence"
              severity := "P2"
              filePath := spec.filePath
              line := spec.line
              symbol := spec.handlerName
              kind := "unhandled-divergent-mapping"
              detail := s!"source {m.constName}={m.sourceVal} differs from target {m.targetVal} and is unhandled by total translator '{spec.handlerName}'"
              hint := s!"explicitly translate {m.constName} ({m.sourceVal} -> {m.targetVal})" }
        else none
    else []
  rawPassFinding ++ collisionFindings ++ missingDivergentFindings

/-- **Collision Detection Theorem**: if a divergent constant's `sourceVal`
aliases another entry's `targetVal` and the handler neither handles it nor has
a fail-closed default, `checkTableDivergence` is guaranteed to emit a finding. -/
theorem checkTableDivergence_catches_collision
    (spec : TableDivergenceSpec) (m m2 : ConstMapping)
    (hMem : m ∈ spec.mappings) (hMem2 : m2 ∈ spec.mappings)
    (hDiv : m.sourceVal ≠ m.targetVal)
    (hAlias : m2.targetVal = m.sourceVal)
    (hNotVal : spec.handledSourceVals.contains m.sourceVal = false)
    (hNotName : spec.handledNames.contains m.constName = false)
    (hNotClosed : spec.failClosedDefault = false) :
    checkTableDivergence spec ≠ [] := by
  intro hNil
  unfold checkTableDivergence at hNil
  have hCollNil := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hNil).1).2
  have hDivMem : m ∈ spec.mappings.filter (fun x => x.sourceVal != x.targetVal) :=
    List.mem_filter.mpr ⟨hMem, bne_iff_ne.mpr hDiv⟩
  have hTargetMem : m.sourceVal ∈ spec.mappings.map ConstMapping.targetVal := by
    rw [← hAlias]; exact List.mem_map_of_mem hMem2
  have hCont : (spec.mappings.map ConstMapping.targetVal).contains m.sourceVal = true :=
    List.contains_iff_mem.mpr hTargetMem
  have hIn :
      ({ generator := "table-divergence"
         severity := "P1"
         filePath := spec.filePath
         line := spec.line
         symbol := spec.handlerName
         kind := "numeric-alias-collision"
         detail := s!"source {m.constName}={m.sourceVal} differs from target {m.targetVal} and aliases another target constant without a fail-closed default"
         hint := s!"explicitly handle or reject {m.constName} ({m.sourceVal})" } : GeneratorFinding)
      ∈ (spec.mappings.filter (fun x => x.sourceVal != x.targetVal)).filterMap
          (fun x =>
            if !(spec.handledSourceVals.contains x.sourceVal || spec.handledNames.contains x.constName) &&
               !spec.failClosedDefault &&
               (spec.mappings.map ConstMapping.targetVal).contains x.sourceVal then
              some
                { generator := "table-divergence"
                  severity := "P1"
                  filePath := spec.filePath
                  line := spec.line
                  symbol := spec.handlerName
                  kind := "numeric-alias-collision"
                  detail := s!"source {x.constName}={x.sourceVal} differs from target {x.targetVal} and aliases another target constant without a fail-closed default"
                  hint := s!"explicitly handle or reject {x.constName} ({x.sourceVal})" }
            else none) := by
    refine List.mem_filterMap.mpr ⟨m, hDivMem, ?_⟩
    simp only [hNotVal, hNotName, hNotClosed, hCont, Bool.false_or, Bool.not_false, Bool.and_true, ite_true]
  rw [hCollNil] at hIn
  cases hIn

/-- **Total-Translator Completeness Theorem**: when `requireAllDivergentHandled = true`,
any unhandled divergent mapping (whether or not it aliases another target value)
causes `checkTableDivergence` to emit at least one finding. -/
theorem checkTableDivergence_catches_unhandled_divergent
    (spec : TableDivergenceSpec) (m : ConstMapping)
    (hMem : m ∈ spec.mappings)
    (hDiv : m.sourceVal ≠ m.targetVal)
    (hNotVal : spec.handledSourceVals.contains m.sourceVal = false)
    (hNotName : spec.handledNames.contains m.constName = false)
    (hNotClosed : spec.failClosedDefault = false)
    (hReqAll : spec.requireAllDivergentHandled = true) :
    checkTableDivergence spec ≠ [] := by
  intro hNil
  unfold checkTableDivergence at hNil
  have hLeft := (List.append_eq_nil_iff.mp hNil).1
  have hCollNil := (List.append_eq_nil_iff.mp hLeft).2
  have hMissNil := (List.append_eq_nil_iff.mp hNil).2
  have hDivMem : m ∈ spec.mappings.filter (fun x => x.sourceVal != x.targetVal) :=
    List.mem_filter.mpr ⟨hMem, bne_iff_ne.mpr hDiv⟩
  cases hCont : (spec.mappings.map ConstMapping.targetVal).contains m.sourceVal with
  | true =>
      have hIn :
          ({ generator := "table-divergence"
             severity := "P1"
             filePath := spec.filePath
             line := spec.line
             symbol := spec.handlerName
             kind := "numeric-alias-collision"
             detail := s!"source {m.constName}={m.sourceVal} differs from target {m.targetVal} and aliases another target constant without a fail-closed default"
             hint := s!"explicitly handle or reject {m.constName} ({m.sourceVal})" } : GeneratorFinding)
          ∈ (spec.mappings.filter (fun x => x.sourceVal != x.targetVal)).filterMap
              (fun x =>
                if !(spec.handledSourceVals.contains x.sourceVal || spec.handledNames.contains x.constName) &&
                   !spec.failClosedDefault &&
                   (spec.mappings.map ConstMapping.targetVal).contains x.sourceVal then
                  some
                    { generator := "table-divergence"
                      severity := "P1"
                      filePath := spec.filePath
                      line := spec.line
                      symbol := spec.handlerName
                      kind := "numeric-alias-collision"
                      detail := s!"source {x.constName}={x.sourceVal} differs from target {x.targetVal} and aliases another target constant without a fail-closed default"
                      hint := s!"explicitly handle or reject {x.constName} ({x.sourceVal})" }
                else none) := by
        refine List.mem_filterMap.mpr ⟨m, hDivMem, ?_⟩
        simp only [hNotVal, hNotName, hNotClosed, hCont, Bool.false_or, Bool.not_false, Bool.and_true, ite_true]
      rw [hCollNil] at hIn
      cases hIn
  | false =>
      simp only [hReqAll, ite_true] at hMissNil
      have hIn :
          ({ generator := "table-divergence"
             severity := "P2"
             filePath := spec.filePath
             line := spec.line
             symbol := spec.handlerName
             kind := "unhandled-divergent-mapping"
             detail := s!"source {m.constName}={m.sourceVal} differs from target {m.targetVal} and is unhandled by total translator '{spec.handlerName}'"
             hint := s!"explicitly translate {m.constName} ({m.sourceVal} -> {m.targetVal})" } : GeneratorFinding)
          ∈ (spec.mappings.filter (fun x => x.sourceVal != x.targetVal)).filterMap
              (fun x =>
                if !(spec.handledSourceVals.contains x.sourceVal || spec.handledNames.contains x.constName) &&
                   !(spec.mappings.map ConstMapping.targetVal).contains x.sourceVal then
                  some
                    { generator := "table-divergence"
                      severity := "P2"
                      filePath := spec.filePath
                      line := spec.line
                      symbol := spec.handlerName
                      kind := "unhandled-divergent-mapping"
                      detail := s!"source {x.constName}={x.sourceVal} differs from target {x.targetVal} and is unhandled by total translator '{spec.handlerName}'"
                      hint := s!"explicitly translate {x.constName} ({x.sourceVal} -> {x.targetVal})" }
                else none) := by
        refine List.mem_filterMap.mpr ⟨m, hDivMem, ?_⟩
        simp only [hNotVal, hNotName, hCont, Bool.false_or, Bool.not_false, Bool.and_true, ite_true]
      rw [hMissNil] at hIn
      cases hIn

/-! ## 2b. Generic Translator Fallback-Passthrough Algebra -/

/-- Abstract audit of a normalizer / translator helper that must reject
out-of-domain inputs rather than returning the untranslated input pointer/value. -/
structure FallbackPassthroughSpec where
  family : String
  filePath : String := "<host>"
  line : Nat := 0
  handlerName : String
  paramName : String
  rawFallbackReturned : Bool
  failsClosedOnUnknown : Bool
  deriving DecidableEq, Repr

def checkFallbackPassthrough (spec : FallbackPassthroughSpec) : List GeneratorFinding :=
  if spec.rawFallbackReturned || !spec.failsClosedOnUnknown then
    [{ generator := "fallback-passthrough"
       severity := "P1"
       filePath := spec.filePath
       line := spec.line
       symbol := spec.handlerName
       kind := "raw-fallback-passthrough"
       detail := s!"translator '{spec.handlerName}' ({spec.family}) falls back to returning untranslated '{spec.paramName}' or lacks a fail-closed rejection path"
       hint := s!"reject unrecognized inputs explicitly instead of returning raw '{spec.paramName}'" }]
  else []

theorem checkFallbackPassthrough_catches_raw_return
    (spec : FallbackPassthroughSpec) (hRaw : spec.rawFallbackReturned = true) :
    checkFallbackPassthrough spec ≠ [] := by
  unfold checkFallbackPassthrough
  simp [hRaw]

/-! ## 3. Generic Bitmask Guard & Field-Mask Parity Algebra -/

/-- Abstract bitmask validation check on a flag-taking handler. -/
structure BitmaskGuardSpec where
  family : String
  filePath : String := "<host>"
  line : Nat := 0
  handlerName : String
  rejectsUnknownBits : Bool
  deriving DecidableEq, Repr

/-- Abstract populated-field vs advertised-mask parity check. -/
structure FieldMaskParitySpec where
  family : String
  filePath : String := "<host>"
  line : Nat := 0
  handlerName : String
  fieldLabel : String
  fieldPopulated : Bool
  maskBitSet : Bool
  deriving DecidableEq, Repr

def checkBitmaskGuard (spec : BitmaskGuardSpec) : List GeneratorFinding :=
  if spec.rejectsUnknownBits then []
  else
    [{ generator := "bitmask-guard"
       severity := "P2"
       filePath := spec.filePath
       line := spec.line
       symbol := spec.handlerName
       kind := "unchecked-flag-bits"
       detail := s!"handler '{spec.handlerName}' ({spec.family}) does not reject unknown flag bits fail-closed"
       hint := "reject any bit outside the allowed mask with an explicit error" }]

theorem checkBitmaskGuard_catches_unchecked
    (spec : BitmaskGuardSpec) (hUnchecked : spec.rejectsUnknownBits = false) :
    checkBitmaskGuard spec ≠ [] := by
  unfold checkBitmaskGuard
  simp [hUnchecked]

/-! ## 3b. Generic Narrowing-Cast Bounds Guard Algebra -/

/-- Abstract audit of a handler that narrows a wide integer parameter (e.g.
64-bit `long` -> 32-bit `int`): without an explicit range check before the
narrowing cast, upper bits silently truncate and alias valid low values. -/
structure NarrowingGuardSpec where
  family : String
  filePath : String := "<host>"
  line : Nat := 0
  handlerName : String
  paramName : String
  hasNarrowingCast : Bool
  hasBoundsCheck : Bool
  deriving DecidableEq, Repr

def checkNarrowingGuard (spec : NarrowingGuardSpec) : List GeneratorFinding :=
  if spec.hasNarrowingCast && !spec.hasBoundsCheck then
    [{ generator := "narrowing-guard"
       severity := "P1"
       filePath := spec.filePath
       line := spec.line
       symbol := spec.handlerName
       kind := "unbounded-narrowing-cast"
       detail := s!"handler '{spec.handlerName}' ({spec.family}) narrows '{spec.paramName}' without checking target integer bounds first"
       hint := s!"validate '{spec.paramName}' is within target bounds before narrowing" }]
  else []

theorem checkNarrowingGuard_catches_unbounded_narrowing
    (spec : NarrowingGuardSpec)
    (hCast : spec.hasNarrowingCast = true)
    (hNoCheck : spec.hasBoundsCheck = false) :
    checkNarrowingGuard spec ≠ [] := by
  unfold checkNarrowingGuard
  simp [hCast, hNoCheck]

/-! ## 3c. Generic Cross-Layer Symbol Parity Algebra -/

/-- Abstract contract verifying that every symbol referenced by a caller layer
is defined by the corresponding callee layer. -/
structure SymbolParitySpec where
  family : String
  callerLabel : String
  calleeLabel : String
  callerSymbols : List String
  calleeSymbols : List String
  deriving DecidableEq, Repr

def checkSymbolParity (spec : SymbolParitySpec) : List GeneratorFinding :=
  spec.callerSymbols.filterMap fun sym =>
    if spec.calleeSymbols.contains sym then none
    else
      some
        { generator := "symbol-parity"
          severity := "P0"
          filePath := spec.callerLabel
          line := 0
          symbol := sym
          kind := "missing-callee-symbol"
          detail := s!"caller '{spec.callerLabel}' references '{sym}' ({spec.family}), which is not defined in '{spec.calleeLabel}'"
          hint := s!"define '{sym}' in '{spec.calleeLabel}' or remove the dangling reference" }

theorem checkSymbolParity_catches_missing_symbol
    (spec : SymbolParitySpec) (sym : String)
    (hCaller : sym ∈ spec.callerSymbols)
    (hMissing : spec.calleeSymbols.contains sym = false) :
    checkSymbolParity spec ≠ [] := by
  intro hNil
  unfold checkSymbolParity at hNil
  have hIn :
      ({ generator := "symbol-parity"
         severity := "P0"
         filePath := spec.callerLabel
         line := 0
         symbol := sym
         kind := "missing-callee-symbol"
         detail := s!"caller '{spec.callerLabel}' references '{sym}' ({spec.family}), which is not defined in '{spec.calleeLabel}'"
         hint := s!"define '{sym}' in '{spec.calleeLabel}' or remove the dangling reference" } : GeneratorFinding)
      ∈ spec.callerSymbols.filterMap
          (fun s =>
            if spec.calleeSymbols.contains s then none
            else
              some
                { generator := "symbol-parity"
                  severity := "P0"
                  filePath := spec.callerLabel
                  line := 0
                  symbol := s
                  kind := "missing-callee-symbol"
                  detail := s!"caller '{spec.callerLabel}' references '{s}' ({spec.family}), which is not defined in '{spec.calleeLabel}'"
                  hint := s!"define '{s}' in '{spec.calleeLabel}' or remove the dangling reference" }) := by
    refine List.mem_filterMap.mpr ⟨sym, hCaller, ?_⟩
    simp only [hMissing, Bool.false_eq_true, ite_false]
  rw [hNil] at hIn
  cases hIn

/-! ## 3d. Generic Cross-Backend Handler Coverage Algebra -/

/-- Abstract reference-vs-target backend coverage contract: every handler
present in `refHandlers` (outside `excluded`) must also be present in
`targetHandlers`. -/
structure BackendCoverageSpec where
  family : String
  refLabel : String
  targetLabel : String
  refHandlers : List String
  targetHandlers : List String
  excluded : List String := []
  deriving DecidableEq, Repr

def checkBackendCoverage (spec : BackendCoverageSpec) : List GeneratorFinding :=
  spec.refHandlers.filterMap fun h =>
    if spec.excluded.contains h || spec.targetHandlers.contains h then none
    else
      some
        { generator := "backend-coverage"
          severity := "P0"
          filePath := spec.targetLabel
          line := 0
          symbol := h
          kind := "missing-backend-handler"
          detail := s!"reference '{spec.refLabel}' handles '{h}' ({spec.family}), which is missing from '{spec.targetLabel}'"
          hint := s!"implement '{h}' in '{spec.targetLabel}' or explicitly document its exclusion" }

theorem checkBackendCoverage_catches_missing_handler
    (spec : BackendCoverageSpec) (h : String)
    (hRef : h ∈ spec.refHandlers)
    (hNotExcl : spec.excluded.contains h = false)
    (hMissing : spec.targetHandlers.contains h = false) :
    checkBackendCoverage spec ≠ [] := by
  intro hNil
  unfold checkBackendCoverage at hNil
  have hIn :
      ({ generator := "backend-coverage"
         severity := "P0"
         filePath := spec.targetLabel
         line := 0
         symbol := h
         kind := "missing-backend-handler"
         detail := s!"reference '{spec.refLabel}' handles '{h}' ({spec.family}), which is missing from '{spec.targetLabel}'"
         hint := s!"implement '{h}' in '{spec.targetLabel}' or explicitly document its exclusion" } : GeneratorFinding)
      ∈ spec.refHandlers.filterMap
          (fun x =>
            if spec.excluded.contains x || spec.targetHandlers.contains x then none
            else
              some
                { generator := "backend-coverage"
                  severity := "P0"
                  filePath := spec.targetLabel
                  line := 0
                  symbol := x
                  kind := "missing-backend-handler"
                  detail := s!"reference '{spec.refLabel}' handles '{x}' ({spec.family}), which is missing from '{spec.targetLabel}'"
                  hint := s!"implement '{x}' in '{spec.targetLabel}' or explicitly document its exclusion" }) := by
    refine List.mem_filterMap.mpr ⟨h, hRef, ?_⟩
    simp only [hNotExcl, hMissing, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [hNil] at hIn
  cases hIn

/-! ## 3e. Generic Low-Level Bridge Register Save/Restore Balance Algebra -/

/-- Abstract ABI register-preservation contract for a low-level bridge:
every `requiredCalleeSaved` register must be saved and restored, every saved
register must be restored, and no `forbiddenRegs` may be touched. -/
structure RegisterBalanceSpec where
  family : String
  filePath : String := "<host>"
  line : Nat := 0
  bridgeName : String
  requiredCalleeSaved : List String
  savedRegs : List String
  restoredRegs : List String
  forbiddenRegs : List String := []
  touchedRegs : List String := []
  deriving DecidableEq, Repr

def checkRegisterBalance (spec : RegisterBalanceSpec) : List GeneratorFinding :=
  let missingSave := spec.requiredCalleeSaved.filterMap fun r =>
    if spec.savedRegs.contains r then none
    else
      some
        { generator := "register-balance"
          severity := "P0"
          filePath := spec.filePath
          line := spec.line
          symbol := spec.bridgeName
          kind := "unsaved-callee-register"
          detail := s!"bridge '{spec.bridgeName}' ({spec.family}) does not save required callee-saved register '{r}'"
          hint := s!"save '{r}' in the prologue of '{spec.bridgeName}'" }
  let missingRestore := (spec.requiredCalleeSaved ++ spec.savedRegs).filterMap fun r =>
    if spec.restoredRegs.contains r then none
    else
      some
        { generator := "register-balance"
          severity := "P0"
          filePath := spec.filePath
          line := spec.line
          symbol := spec.bridgeName
          kind := "unrestored-register"
          detail := s!"bridge '{spec.bridgeName}' ({spec.family}) does not restore saved/required register '{r}'"
          hint := s!"restore '{r}' in the epilogue of '{spec.bridgeName}'" }
  let forbiddenHit := spec.forbiddenRegs.filterMap fun r =>
    if spec.touchedRegs.contains r then
      some
        { generator := "register-balance"
          severity := "P0"
          filePath := spec.filePath
          line := spec.line
          symbol := spec.bridgeName
          kind := "forbidden-register-touched"
          detail := s!"bridge '{spec.bridgeName}' ({spec.family}) touches platform-reserved register '{r}'"
          hint := s!"remove all references to reserved register '{r}' from '{spec.bridgeName}'" }
    else none
  missingSave ++ missingRestore ++ forbiddenHit

theorem checkRegisterBalance_catches_unsaved_callee
    (spec : RegisterBalanceSpec) (r : String)
    (hReq : r ∈ spec.requiredCalleeSaved)
    (hNotSaved : spec.savedRegs.contains r = false) :
    checkRegisterBalance spec ≠ [] := by
  intro hNil
  unfold checkRegisterBalance at hNil
  have hLeft := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hNil).1).1
  have hIn :
      ({ generator := "register-balance"
         severity := "P0"
         filePath := spec.filePath
         line := spec.line
         symbol := spec.bridgeName
         kind := "unsaved-callee-register"
         detail := s!"bridge '{spec.bridgeName}' ({spec.family}) does not save required callee-saved register '{r}'"
         hint := s!"save '{r}' in the prologue of '{spec.bridgeName}'" } : GeneratorFinding)
      ∈ spec.requiredCalleeSaved.filterMap
          (fun x =>
            if spec.savedRegs.contains x then none
            else
              some
                { generator := "register-balance"
                  severity := "P0"
                  filePath := spec.filePath
                  line := spec.line
                  symbol := spec.bridgeName
                  kind := "unsaved-callee-register"
                  detail := s!"bridge '{spec.bridgeName}' ({spec.family}) does not save required callee-saved register '{x}'"
                  hint := s!"save '{x}' in the prologue of '{spec.bridgeName}'" }) := by
    refine List.mem_filterMap.mpr ⟨r, hReq, ?_⟩
    simp only [hNotSaved, Bool.false_eq_true, ite_false]
  rw [hLeft] at hIn
  cases hIn

theorem checkRegisterBalance_catches_unrestored_reg
    (spec : RegisterBalanceSpec) (r : String)
    (hSaved : r ∈ spec.savedRegs)
    (hNotRestored : spec.restoredRegs.contains r = false) :
    checkRegisterBalance spec ≠ [] := by
  intro hNil
  unfold checkRegisterBalance at hNil
  have hMid := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hNil).1).2
  have hMem : r ∈ spec.requiredCalleeSaved ++ spec.savedRegs :=
    List.mem_append_right _ hSaved
  have hIn :
      ({ generator := "register-balance"
         severity := "P0"
         filePath := spec.filePath
         line := spec.line
         symbol := spec.bridgeName
         kind := "unrestored-register"
         detail := s!"bridge '{spec.bridgeName}' ({spec.family}) does not restore saved/required register '{r}'"
         hint := s!"restore '{r}' in the epilogue of '{spec.bridgeName}'" } : GeneratorFinding)
      ∈ (spec.requiredCalleeSaved ++ spec.savedRegs).filterMap
          (fun x =>
            if spec.restoredRegs.contains x then none
            else
              some
                { generator := "register-balance"
                  severity := "P0"
                  filePath := spec.filePath
                  line := spec.line
                  symbol := spec.bridgeName
                  kind := "unrestored-register"
                  detail := s!"bridge '{spec.bridgeName}' ({spec.family}) does not restore saved/required register '{x}'"
                  hint := s!"restore '{x}' in the epilogue of '{spec.bridgeName}'" }) := by
    refine List.mem_filterMap.mpr ⟨r, hMem, ?_⟩
    simp only [hNotRestored, Bool.false_eq_true, ite_false]
  rw [hMid] at hIn
  cases hIn

theorem checkRegisterBalance_catches_forbidden_reg
    (spec : RegisterBalanceSpec) (r : String)
    (hForb : r ∈ spec.forbiddenRegs)
    (hTouched : spec.touchedRegs.contains r = true) :
    checkRegisterBalance spec ≠ [] := by
  intro hNil
  unfold checkRegisterBalance at hNil
  have hRight := (List.append_eq_nil_iff.mp hNil).2
  have hIn :
      ({ generator := "register-balance"
         severity := "P0"
         filePath := spec.filePath
         line := spec.line
         symbol := spec.bridgeName
         kind := "forbidden-register-touched"
         detail := s!"bridge '{spec.bridgeName}' ({spec.family}) touches platform-reserved register '{r}'"
         hint := s!"remove all references to reserved register '{r}' from '{spec.bridgeName}'" } : GeneratorFinding)
      ∈ spec.forbiddenRegs.filterMap
          (fun x =>
            if spec.touchedRegs.contains x then
              some
                { generator := "register-balance"
                  severity := "P0"
                  filePath := spec.filePath
                  line := spec.line
                  symbol := spec.bridgeName
                  kind := "forbidden-register-touched"
                  detail := s!"bridge '{spec.bridgeName}' ({spec.family}) touches platform-reserved register '{x}'"
                  hint := s!"remove all references to reserved register '{x}' from '{spec.bridgeName}'" }
            else none) := by
    refine List.mem_filterMap.mpr ⟨r, hForb, ?_⟩
    simp only [hTouched, ite_true]
  rw [hRight] at hIn
  cases hIn

def checkFieldMaskParity (spec : FieldMaskParitySpec) : List GeneratorFinding :=
  if spec.fieldPopulated && !spec.maskBitSet then
    [{ generator := "field-mask-parity"
       severity := "P2"
       filePath := spec.filePath
       line := spec.line
       symbol := spec.handlerName
       kind := "populated-field-missing-mask-bit"
       detail := s!"handler '{spec.handlerName}' ({spec.family}) populates '{spec.fieldLabel}' without setting its mask bit"
       hint := s!"set the '{spec.fieldLabel}' mask bit whenever populating the field" }]
  else []

/-! ## 4. Generic Structured Constraint Algebra (Forbidden Symbols, Bounds, Alignment, Duplicates) -/

/-- Generic numeric-range constraint on parsed `StructuredNode`s. -/
structure NumericRangeRule where
  ruleName : String
  heads : List String
  argIndex : Nat
  minVal : Int
  maxVal : Int
  /-- Optional extra valid predicate (e.g. shifted immediates). -/
  extraValid : Int → Bool := fun _ => false

/-- Generic modulo alignment constraint on parsed `StructuredNode`s. -/
structure AlignmentRule where
  ruleName : String
  heads : List String
  matchArgsPrefix : List String := []
  argIndex : Nat
  modulus : Nat

private def parseNatCharsAux : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
      if '0' ≤ c && c ≤ '9' then
        parseNatCharsAux rest (acc * 10 + (c.toNat - '0'.toNat))
      else none

/-- Kernel-reducible decimal integer parser (optional leading `-`). -/
def parseSignedInt? (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | '-' :: [] => none
  | '-' :: rest => (parseNatCharsAux rest 0).map fun n => -(Int.ofNat n)
  | cs => (parseNatCharsAux cs 0).map Int.ofNat

/-- Evaluate language-agnostic structural constraints (forbidden symbols, numeric
range rules, alignment rules, and per-scope duplicate definition heads) over an
arbitrary `List StructuredNode`. -/
def checkStructuredConstraints
    (nodes : List StructuredNode)
    (forbiddenSymbols : List String := [])
    (rangeRules : List NumericRangeRule := [])
    (alignRules : List AlignmentRule := [])
    (uniqueDefHeads : List String := []) : List GeneratorFinding :=
  let perNode := nodes.flatMap fun n =>
    let fSym :=
      if forbiddenSymbols.isEmpty then []
      else
        n.args.filterMap fun a =>
          if forbiddenSymbols.contains a then
            some
              { generator := "structured-constraints"
                severity := "P0"
                filePath := n.filePath
                line := n.line
                symbol := n.scope
                kind := "forbidden-symbol"
                detail := s!"node '{n.head}' in '{n.scope}' references forbidden symbol '{a}'"
                hint := s!"remove usage of forbidden symbol '{a}'" }
          else none
    let fRange := rangeRules.filterMap fun r =>
      if r.heads.contains n.head then
        match (n.args[r.argIndex]? : Option String) >>= parseSignedInt? with
        | some v =>
            if (v < r.minVal || v > r.maxVal) && !r.extraValid v then
              some
                { generator := "structured-constraints"
                  severity := "P1"
                  filePath := n.filePath
                  line := n.line
                  symbol := n.scope
                  kind := s!"range-violation:{r.ruleName}"
                  detail := s!"node '{n.head}' arg[{r.argIndex}]={v} violates [{r.minVal}, {r.maxVal}] ({r.ruleName})"
                  hint := s!"ensure operand stays within [{r.minVal}, {r.maxVal}]" }
            else none
        | none => none
      else none
    let fAlign := alignRules.filterMap fun r =>
      if r.heads.contains n.head && r.modulus > 0 &&
         n.args.take r.matchArgsPrefix.length == r.matchArgsPrefix then
        match (n.args[r.argIndex]? : Option String) >>= parseSignedInt? with
        | some v =>
            if v % Int.ofNat r.modulus != 0 then
              some
                { generator := "structured-constraints"
                  severity := "P0"
                  filePath := n.filePath
                  line := n.line
                  symbol := n.scope
                  kind := s!"alignment-violation:{r.ruleName}"
                  detail := s!"node '{n.head}' arg[{r.argIndex}]={v} violates {r.modulus}-byte alignment ({r.ruleName})"
                  hint := s!"align value to a multiple of {r.modulus}" }
            else none
        | none => none
      else none
    fSym ++ fRange ++ fAlign
  let dupDefs :=
    if uniqueDefHeads.isEmpty then []
    else
      let defs := nodes.filterMap fun n =>
        if uniqueDefHeads.contains n.head then
          match (n.args[0]? : Option String) with
          | some lbl => some (n.filePath, n.line, n.scope, lbl)
          | none => none
        else none
      let rec scanDups (seen : List (String × String)) :
          List (String × Nat × String × String) → List GeneratorFinding
        | [] => []
        | (fp, ln, sc, lbl) :: rest =>
            if seen.contains (sc, lbl) then
              { generator := "structured-constraints"
                severity := "P2"
                filePath := fp
                line := ln
                symbol := sc
                kind := "duplicate-scoped-definition"
                detail := s!"duplicate scoped definition '{lbl}' inside '{sc}'"
                hint := "use unique identifiers within the same scope" } ::
              scanDups seen rest
            else
              scanDups ((sc, lbl) :: seen) rest
      scanDups [] defs
  perNode ++ dupDefs

end LeanPoo.Challenge.Generators
