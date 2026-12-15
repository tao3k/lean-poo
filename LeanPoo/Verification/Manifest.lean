import Lean.Data.Json
import LeanPoo.Verification.ConformanceModel

/-!
  Strict fail-closed JSON manifest parsers for `LeanPoo.Verification`:
  1. `--refute-suite <manifest.json>`:
     ```json
     {
       "targets": [
         {
           "name": "...",
           "spec": "dev/proofs/quint/...qnt",
           "main": "module_name",
           "traces": 10,
           "maxSteps": 25,
           "sources": ["std/algorithms/foo.ss"],
           "implCmd": "gxi",
           "implArgs": ["t/conformance/foo-itf-conformance.ss"],
           "fault": { "anchor": "...", "mutant": "..." }
         }
       ]
     }
     ```
  2. `--fault-check --manifest <faults.json>`:
     ```json
     {
       "faults": [
         { "case": "testName", "anchor": "...", "mutant": "..." }
       ]
     }
     ```

  Every malformed JSON document, missing/empty field, zero trace/step count,
  identity fault (`anchor == mutant`), empty target/source array, or duplicate
  target name returns `Except.error` (never silently dropped).
-/

namespace LeanPoo.Verification

/-- One declarative target in a `--refute-suite` JSON manifest. -/
structure RefuteSuiteEntry where
  name : String
  specPath : String
  mainMod : String
  traces : Nat
  maxSteps : Nat
  sourceFiles : List String
  implCmd : String
  implArgs : List String
  faultAnchor : String
  faultMutant : String
  batchTraces : Bool := false
  adversarialGoals : List AdversarialGoalSpec := []
  deriving DecidableEq, Repr

private def jsonReqTrimmedStr (j : Lean.Json) (key ctx : String) : Except String String := do
  let s ← (j.getObjValAs? String key).mapError fun e => s!"{ctx}: invalid or missing '{key}' ({e})"
  let t := s.trimAscii.toString
  if t.isEmpty then throw s!"{ctx}: field '{key}' must be non-empty" else pure t

private def jsonReqRawStr (j : Lean.Json) (key ctx : String) : Except String String := do
  let s ← (j.getObjValAs? String key).mapError fun e => s!"{ctx}: invalid or missing '{key}' ({e})"
  if s.isEmpty then throw s!"{ctx}: field '{key}' must be non-empty" else pure s

private def jsonReqPosNat (j : Lean.Json) (key ctx : String) : Except String Nat := do
  let n ← (j.getObjValAs? Nat key).mapError fun e => s!"{ctx}: invalid or missing '{key}' ({e})"
  if n == 0 then throw s!"{ctx}: field '{key}' must be >= 1" else pure n

private def jsonReqStrList (j : Lean.Json) (key ctx : String) (allowEmpty : Bool := false) :
    Except String (List String) := do
  let arr ← (j.getObjValAs? (Array String) key).mapError fun e => s!"{ctx}: invalid or missing '{key}' ({e})"
  let xs := arr.toList.map fun s => s.trimAscii.toString
  if xs.any String.isEmpty then
    throw s!"{ctx}: field '{key}' contains an empty string"
  if !allowEmpty && xs.isEmpty then
    throw s!"{ctx}: field '{key}' must be non-empty"
  pure xs

private def extractJsonArrayField (root : Lean.Json) (fieldName kind : String) :
    Except String (Array Lean.Json) :=
  match root with
  | .arr xs => pure xs
  | .obj _ =>
      match root.getObjVal? fieldName with
      | .ok (.arr xs) => pure xs
      | .ok _ => throw s!"{kind}: field '{fieldName}' must be a JSON array"
      | .error e => throw s!"{kind}: missing top-level '{fieldName}' array ({e})"
  | _ => throw s!"{kind}: expected JSON object with '{fieldName}' array or top-level JSON array"

/-- Validate semantic invariants of one parsed `RefuteSuiteEntry`. -/
def validateRefuteSuiteEntry (e : RefuteSuiteEntry) : Except String RefuteSuiteEntry :=
  if e.name.isEmpty then .error "target name must be non-empty"
  else if e.specPath.isEmpty then .error s!"target '{e.name}': spec must be non-empty"
  else if e.mainMod.isEmpty then .error s!"target '{e.name}': main must be non-empty"
  else if e.traces == 0 then .error s!"target '{e.name}': traces must be >= 1"
  else if e.maxSteps == 0 then .error s!"target '{e.name}': maxSteps must be >= 1"
  else if e.sourceFiles.isEmpty then .error s!"target '{e.name}': sources must be non-empty"
  else if e.implCmd.isEmpty then .error s!"target '{e.name}': implCmd must be non-empty"
  else if e.faultAnchor.isEmpty || e.faultMutant.isEmpty then
    .error s!"target '{e.name}': fault anchor and mutant must be non-empty"
  else if e.faultAnchor == e.faultMutant then
    .error s!"target '{e.name}': fault mutant must differ from anchor"
  else if !(e.adversarialGoals.all AdversarialGoalSpec.valid) then
    .error s!"target '{e.name}': invalid adversarialGoal (empty name/predicate or zero samples/steps)"
  else .ok e

theorem validateRefuteSuiteEntry_rejects_identity_fault (e : RefuteSuiteEntry)
    (hEq : e.faultAnchor = e.faultMutant) :
    (validateRefuteSuiteEntry e).isOk = false := by
  unfold validateRefuteSuiteEntry
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp [hEq, Except.isOk, Except.toBool]

theorem validateRefuteSuiteEntry_rejects_empty_sources (e : RefuteSuiteEntry)
    (hEmpty : e.sourceFiles = []) :
    (validateRefuteSuiteEntry e).isOk = false := by
  unfold validateRefuteSuiteEntry
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp [hEmpty, Except.isOk, Except.toBool]

theorem validateRefuteSuiteEntry_rejects_invalid_goal (e : RefuteSuiteEntry)
    (g : AdversarialGoalSpec) (hMem : g ∈ e.adversarialGoals) (hBad : g.valid = false) :
    (validateRefuteSuiteEntry e).isOk = false := by
  have hAllFalse : e.adversarialGoals.all AdversarialGoalSpec.valid = false := by
    rw [List.all_eq_false]
    exact ⟨g, hMem, by simp [hBad]⟩
  unfold validateRefuteSuiteEntry
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp [hAllFalse, Except.isOk, Except.toBool]

private def parseAdversarialGoalsE (item : Lean.Json) (defaultMaxSteps : Nat) (ctx : String) :
    Except String (List AdversarialGoalSpec) := do
  match item.getObjVal? "adversarialGoals" with
  | .error _ => pure []
  | .ok (.arr arr) =>
      let mut goals : List AdversarialGoalSpec := []
      let mut seen : List String := []
      let mut gIdx : Nat := 0
      for gObj in arr do
        let gCtx := s!"{ctx}.adversarialGoals[{gIdx}]"
        let gName ← jsonReqTrimmedStr gObj "name" gCtx
        if seen.contains gName then
          throw s!"{gCtx}: duplicate adversarial goal name '{gName}'"
        let pred ← jsonReqTrimmedStr gObj "predicate" gCtx
        let mode ←
          match gObj.getObjVal? "mode" with
          | .error _ => pure AdversarialGoalMode.reach
          | .ok (.str "reach") => pure AdversarialGoalMode.reach
          | .ok (.str "refute") => pure AdversarialGoalMode.refute
          | .ok _ => throw s!"{gCtx}: field 'mode' must be \"reach\" or \"refute\""
        let maxSamples ←
          match gObj.getObjVal? "maxSamples" with
          | .error _ => pure 500
          | .ok _ => jsonReqPosNat gObj "maxSamples" gCtx
        let maxSteps ←
          match gObj.getObjVal? "maxSteps" with
          | .error _ => pure defaultMaxSteps
          | .ok _ => jsonReqPosNat gObj "maxSteps" gCtx
        seen := gName :: seen
        goals := goals ++
          [{ name := gName, predicate := pred, mode := mode,
             maxSamples := maxSamples, maxSteps := maxSteps }]
        gIdx := gIdx + 1
      pure goals
  | .ok _ => throw s!"{ctx}: field 'adversarialGoals' must be a JSON array"

/-- Strictly parse a `--refute-suite` JSON manifest, failing closed on any
syntax error, missing/invalid field, identity fault, or duplicate target name. -/
def parseRefuteSuiteManifestE (content : String) : Except String (List RefuteSuiteEntry) := do
  let root ← (Lean.Json.parse content).mapError fun e => s!"refute-suite JSON parse error: {e}"
  let items ← extractJsonArrayField root "targets" "refute-suite"
  if items.isEmpty then
    throw "refute-suite: 'targets' array must be non-empty"
  let mut out : List RefuteSuiteEntry := []
  let mut seenNames : List String := []
  let mut idx : Nat := 0
  for item in items do
    let ctx := s!"targets[{idx}]"
    let name ← jsonReqTrimmedStr item "name" ctx
    if seenNames.contains name then
      throw s!"{ctx}: duplicate target name '{name}'"
    let specPath ← jsonReqTrimmedStr item "spec" ctx
    let mainMod ← jsonReqTrimmedStr item "main" ctx
    let traces ← jsonReqPosNat item "traces" ctx
    let maxSteps ← jsonReqPosNat item "maxSteps" ctx
    let sourceFiles ← jsonReqStrList item "sources" ctx false
    let implCmd ← jsonReqTrimmedStr item "implCmd" ctx
    let implArgs ← jsonReqStrList item "implArgs" ctx true
    let batchTraces ←
      match item.getObjVal? "batchTraces" with
      | .ok (.bool b) => pure b
      | .ok _ => throw s!"{ctx}: field 'batchTraces' must be a JSON boolean"
      | .error _ => pure false
    let faultObj ← (item.getObjVal? "fault").mapError fun e => s!"{ctx}: missing 'fault' object ({e})"
    let faultAnchor ← jsonReqRawStr faultObj "anchor" s!"{ctx}.fault"
    let faultMutant ← jsonReqRawStr faultObj "mutant" s!"{ctx}.fault"
    let adversarialGoals ← parseAdversarialGoalsE item maxSteps ctx
    let entry ← validateRefuteSuiteEntry
      { name := name, specPath := specPath, mainMod := mainMod,
        traces := traces, maxSteps := maxSteps, sourceFiles := sourceFiles,
        implCmd := implCmd, implArgs := implArgs,
        faultAnchor := faultAnchor, faultMutant := faultMutant,
        batchTraces := batchTraces,
        adversarialGoals := adversarialGoals }
    seenNames := name :: seenNames
    out := out ++ [entry]
    idx := idx + 1
  pure out

/-- Convenience projection of `parseRefuteSuiteManifestE` for pure callers. -/
def parseRefuteSuiteManifest (content : String) : List RefuteSuiteEntry :=
  (parseRefuteSuiteManifestE content).toOption.getD []

/-- Strictly parse a `--fault-check` JSON manifest (`{ "faults": [...] }` or array). -/
def parseFaultManifestE (content : String) : Except String (List (String × String × String)) := do
  let root ← (Lean.Json.parse content).mapError fun e => s!"fault-manifest JSON parse error: {e}"
  let items ← extractJsonArrayField root "faults" "fault-manifest"
  if items.isEmpty then
    throw "fault-manifest: 'faults' array must be non-empty"
  let mut out : List (String × String × String) := []
  let mut idx : Nat := 0
  for item in items do
    let ctx := s!"faults[{idx}]"
    let caseName ← jsonReqTrimmedStr item "case" ctx
    let anchor ← jsonReqRawStr item "anchor" ctx
    let mutant ← jsonReqRawStr item "mutant" ctx
    if anchor == mutant then
      throw s!"{ctx}: field 'mutant' must differ from 'anchor'"
    out := out ++ [(caseName, anchor, mutant)]
    idx := idx + 1
  pure out

/-- Convenience projection of `parseFaultManifestE` for pure callers. -/
def parseFaultManifest (content : String) : List (String × String × String) :=
  (parseFaultManifestE content).toOption.getD []

end LeanPoo.Verification
