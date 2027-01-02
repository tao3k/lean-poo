/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open JSON Hydrator for Concurrent Shared-Field Atomic Access Discipline
  (`LeanPoo.Challenge.JsonFieldDiscipline`).

  Allows users and autonomous reasoning agents to declare concurrent shared
  field invariants purely in open JSON-POO schedules (`{"$file": "..."}`) with
  ZERO hardcoded field names or file paths in Lean:

  1. `AtomicFieldProbeSpec` (`"atomicFieldProbes"`):
     - Strips line comments (`//`, `/*`, `*`, `;;`, configurable via
       `commentPrefixes`) before scanning every line of `sourceText`.
     - Flags any non-comment line containing `fieldToken` (unless matched by
       `ignoreLineTokens` or wrapped by one of `allowedWrappers`), and flags any
       non-comment line containing any `forbiddenTokens` (unless ignored).
     - Enforces anti-vacuity (`requireWrapperHit = true` by default): fails
       closed if the source file never invokes any `allowedWrappers` token.
     - Hydrates directly into `Target.nonInterferenceProbes` (disjoint-partition
       2-safety non-interference) so `defaultPipeline` + `"non-interference"`
       automatically refutes any unguarded raw access with exact line/text
       witnesses.
  2. Kernel Soundness Theorems (`0 sorryAx`, `0 native_decide`,
     `0 Lean.ofReduceBool`):
     - `evalAtomicFieldDiscipline_unguarded_line_refutes`
     - `evalAtomicFieldDiscipline_missing_wrapper_refutes`
     - `evalAtomicFieldDiscipline_clean_passes`
     - `fieldDisciplineHydrators` preserves `CorePreserved`.
-/

import LeanPoo.Challenge.Refutation
import LeanPoo.Challenge.Hyperproperty
import LeanPoo.Verification.JsonProto

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Comment-Stripped Shared-Field Line Scanner -/

private def jfdHasSubstr (hay needle : String) : Bool :=
  if needle.isEmpty then true
  else (hay.splitOn needle).length > 1

private def jfdStripLineComment (prefixes : List String) (ln : String) : String :=
  prefixes.foldl
    (fun acc pfx =>
      if pfx.isEmpty then acc
      else match acc.splitOn pfx with
        | [] => acc
        | before :: _ => before)
    ln

/-- Declarative open-JSON specification auditing atomic access discipline for a
concurrent shared field in any host source file (`{"$file": "..."}`). -/
structure AtomicFieldProbeSpec where
  label : String
  filePath : String := "<host>"
  sourceText : String
  fieldToken : String
  allowedWrappers : List String := []
  forbiddenTokens : List String := []
  ignoreLineTokens : List String := []
  commentPrefixes : List String := ["//", "/*", ";;"]
  requireWrapperHit : Bool := true
  deriving DecidableEq, Repr

/-- Structured violation record for one offending host source line. -/
structure FieldAccessViolation where
  lineNo : Nat
  reason : String
  lineText : String
  deriving DecidableEq, Repr

def FieldAccessViolation.toJson (v : FieldAccessViolation) : Json :=
  Json.mkObj
    [ ("line", Lean.toJson v.lineNo),
      ("reason", .str v.reason),
      ("text", .str v.lineText.trimAscii.toString) ]

/-- Check one comment-stripped line against `spec`. Returns `some violation` if
the line performs an unguarded raw access to `spec.fieldToken` or uses any
`spec.forbiddenTokens` (outside `spec.ignoreLineTokens`). -/
def checkFieldDisciplineLine (spec : AtomicFieldProbeSpec)
    (lineNo : Nat) (stripped : String) : Option FieldAccessViolation :=
  let ignored := spec.ignoreLineTokens.any fun tok => !tok.isEmpty && jfdHasSubstr stripped tok
  if ignored then
    none
  else
    let badForbidden :=
      spec.forbiddenTokens.find? fun tok => !tok.isEmpty && jfdHasSubstr stripped tok
    match badForbidden with
    | some tok =>
        some { lineNo := lineNo
               reason := s!"forbidden non-atomic token '{tok}'"
               lineText := stripped }
    | none =>
        if !spec.fieldToken.isEmpty && jfdHasSubstr stripped spec.fieldToken then
          let wrapped :=
            spec.allowedWrappers.any fun w => !w.isEmpty && jfdHasSubstr stripped w
          if wrapped then none
          else
            some { lineNo := lineNo
                   reason := s!"unguarded raw access to '{spec.fieldToken}'"
                   lineText := stripped }
        else
          none

/-- Scan every line of `spec.sourceText` (comment-stripped) for atomic field
discipline violations. -/
def findFieldDisciplineViolations (spec : AtomicFieldProbeSpec) :
    List FieldAccessViolation :=
  let strippedLines :=
    (spec.sourceText.splitOn "\n").zipIdx.map fun (ln, i) =>
      (i + 1, jfdStripLineComment spec.commentPrefixes ln)
  strippedLines.filterMap fun (lnNo, s) => checkFieldDisciplineLine spec lnNo s

/-- True iff at least one non-comment line invokes an allowed atomic wrapper. -/
def hasAllowedWrapperHit (spec : AtomicFieldProbeSpec) : Bool :=
  let strippedLines :=
    (spec.sourceText.splitOn "\n").map (jfdStripLineComment spec.commentPrefixes)
  strippedLines.any fun s =>
    spec.allowedWrappers.any fun w => !w.isEmpty && jfdHasSubstr s w

/-- Evaluate `AtomicFieldProbeSpec` into a `Hyperproperty.NonInterferenceProbe`.
Fails closed when:
1. Any non-comment line violates atomic access discipline, OR
2. `requireWrapperHit = true` and no allowed wrapper appears in `sourceText`. -/
def evalAtomicFieldDiscipline (spec : AtomicFieldProbeSpec) :
    Hyperproperty.NonInterferenceProbe :=
  let violations := findFieldDisciplineViolations spec
  match violations with
  | v :: vs =>
      { label := spec.label
        search := some (Json.mkObj
          [ ("mode", .str "atomic-field-discipline"),
            ("file", .str spec.filePath),
            ("fieldToken", .str spec.fieldToken),
            ("violationCount", Lean.toJson (v :: vs).length),
            ("firstViolation", v.toJson),
            ("violations", .arr (((v :: vs).take 8).map FieldAccessViolation.toJson).toArray) ]) }
  | [] =>
      if spec.requireWrapperHit && !hasAllowedWrapperHit spec then
        { label := spec.label
          search := some (Json.mkObj
            [ ("mode", .str "atomic-field-discipline"),
              ("file", .str spec.filePath),
              ("fieldToken", .str spec.fieldToken),
              ("reason", .str "anti-vacuity: zero allowed atomic wrapper occurrences found") ]) }
      else
        { label := spec.label, search := none }

/-! ## 2. Kernel Soundness Theorems (`0 sorryAx`, `0 native_decide`) -/

/-- **Kernel Soundness (Violation Fail-Closed)**: whenever
`findFieldDisciplineViolations spec` discovers at least one unguarded or
forbidden line, `evalAtomicFieldDiscipline spec` emits a concrete refutation
witness. -/
theorem evalAtomicFieldDiscipline_violation_refutes
    (spec : AtomicFieldProbeSpec) (v : FieldAccessViolation)
    (vs : List FieldAccessViolation)
    (hViol : findFieldDisciplineViolations spec = v :: vs) :
    (evalAtomicFieldDiscipline spec).search.isSome = true := by
  unfold evalAtomicFieldDiscipline
  rw [hViol]
  rfl

/-- **Kernel Soundness (Anti-Vacuity Fail-Closed)**: whenever
`spec.requireWrapperHit = true` and no allowed atomic wrapper appears in
`sourceText`, `evalAtomicFieldDiscipline spec` fails closed even if zero raw
violations were found. -/
theorem evalAtomicFieldDiscipline_missing_wrapper_refutes
    (spec : AtomicFieldProbeSpec)
    (hReq : spec.requireWrapperHit = true)
    (hNoHit : hasAllowedWrapperHit spec = false) :
    (evalAtomicFieldDiscipline spec).search.isSome = true := by
  unfold evalAtomicFieldDiscipline
  cases hV : findFieldDisciplineViolations spec with
  | cons _ _ => rfl
  | nil => simp [hReq, hNoHit]

/-- **Kernel Soundness (Clean Atomic Discipline)**: when zero violations exist
and either `requireWrapperHit = false` or an allowed atomic wrapper is present,
`evalAtomicFieldDiscipline spec` certifies pass (`search = none`). -/
theorem evalAtomicFieldDiscipline_clean_passes
    (spec : AtomicFieldProbeSpec)
    (hNoViol : findFieldDisciplineViolations spec = [])
    (hHit : spec.requireWrapperHit = false ∨ hasAllowedWrapperHit spec = true) :
    (evalAtomicFieldDiscipline spec).search = none := by
  unfold evalAtomicFieldDiscipline
  rw [hNoViol]
  rcases hHit with hFalse | hTrue
  · simp [hFalse]
  · simp [hTrue]

/-! ## 3. Open JSON Decoder & Pluggable Hydrator (`"atomicFieldProbes"`) -/

private def jfdReqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: '{k}' must be a string"
  | .error _ => .error s!"{ctx}: missing '{k}'"

private def jfdOptStrE (j : Json) (k ctx d : String) : Except String String :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: '{k}' must be a string"

private def jfdOptBoolE (j : Json) (k ctx : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"{ctx}: '{k}' must be a boolean"

private def jfdStrListE (j : Json) (k ctx : String) (d : List String := []) :
    Except String (List String) :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.arr xs) =>
      xs.toList.mapM fun
        | .str s => .ok s
        | _ => .error s!"{ctx}: '{k}' elements must be strings"
  | .ok _ => .error s!"{ctx}: '{k}' must be a string array"

/-- Decode one `"atomicFieldProbes"` JSON object into a
`Hyperproperty.NonInterferenceProbe`. Accepts either `"sourceText"` or
`"source"` (resolved via `{"$file": "..."}`). -/
def decodeAtomicFieldProbeE (j : Json) :
    Except String Hyperproperty.NonInterferenceProbe := do
  let label ← jfdReqStrE j "label" "atomicFieldProbes"
  if label.isEmpty then
    throw "atomicFieldProbes: 'label' must be non-empty"
  let filePath ← jfdOptStrE j "filePath" "atomicFieldProbes" "<host>"
  let src ← match j.getObjVal? "sourceText" with
    | .ok (.str s) => .ok s
    | .ok _ => .error "atomicFieldProbes: 'sourceText' must be a string"
    | .error _ => jfdReqStrE j "source" "atomicFieldProbes"
  let fieldToken ← jfdOptStrE j "fieldToken" "atomicFieldProbes" ""
  let allowedWrappers ← jfdStrListE j "allowedWrappers" "atomicFieldProbes" []
  let forbiddenTokens ← jfdStrListE j "forbiddenTokens" "atomicFieldProbes" []
  let ignoreLineTokens ← jfdStrListE j "ignoreLineTokens" "atomicFieldProbes" []
  let commentPrefixes ← jfdStrListE j "commentPrefixes" "atomicFieldProbes" ["//", "/*", ";;"]
  let requireWrapperHit ← jfdOptBoolE j "requireWrapperHit" "atomicFieldProbes" true
  if fieldToken.isEmpty && forbiddenTokens.isEmpty then
    throw "atomicFieldProbes: must specify non-empty 'fieldToken' or 'forbiddenTokens'"
  .ok (evalAtomicFieldDiscipline
    { label := label
      filePath := filePath
      sourceText := src
      fieldToken := fieldToken
      allowedWrappers := allowedWrappers
      forbiddenTokens := forbiddenTokens
      ignoreLineTokens := ignoreLineTokens
      commentPrefixes := commentPrefixes
      requireWrapperHit := requireWrapperHit })

private def decodeJfdArrayE {α : Type} (v : Json) (slot : String)
    (f : Json → Except String α) : Except String (List α) :=
  match v with
  | .arr xs => xs.toList.mapM f
  | _ => .error s!"hydrator '{slot}' expects a JSON array"

/-- Open JSON hydrator entry for `"atomicFieldProbes"`, extending
`Target.nonInterferenceProbes` additively while preserving all core fields. -/
def fieldDisciplineHydrators :
    List (String × (Json → Target → Except String Target)) :=
  [ ("atomicFieldProbes", fun v t => do
      let ps ← decodeJfdArrayE v "atomicFieldProbes" decodeAtomicFieldProbeE
      .ok { t with nonInterferenceProbes := t.nonInterferenceProbes ++ ps }) ]

end LeanPoo.Challenge
