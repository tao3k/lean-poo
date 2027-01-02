import Lean.Data.Json
import LeanPoo.Verification.ConformanceModel
import LeanPoo.Verification.RefinementPremisesModel
import LeanPoo.Verification.SourceTarget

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

set_option genSizeOf false in
set_option genInjectivity false in
/-- One declarative target in a `--refute-suite` JSON manifest. -/
structure RefuteSuiteEntry where
  name : String
  kind : SuiteTargetKind := .quintItf
  specPath : String
  mainMod : String := ""
  traces : Nat := 1
  maxSteps : Nat := 1
  sourceFiles : List String
  implCmd : String
  implArgs : List String
  oracleFile : Option String := none
  faultAnchor : String := ""
  faultMutant : String := ""
  batchTraces : Bool := false
  adversarialGoals : List AdversarialGoalSpec := []
  attackReplays : List AttackReplaySpec := []
  domains : List String := ["safety"]
  profile? : Option RefutationProfile := none
  overlay : Option OverlayAdapter := none
  overlayAdapters : List (String × OverlayAdapter) := []
  commandAdapters : List (String × OverlayAdapter) := []
  deriving BEq, Repr

/-- Canonical relative path of the oracle/test file hashed into `CodeSubject`:
uses explicit `oracleFile` if declared (e.g., for `cargo test` or `go test`),
otherwise the first non-flag argument in `implArgs` (e.g., `pytest -q tests/foo.py`),
falling back to `implCmd`. -/
def RefuteSuiteEntry.oracleRelPath (e : RefuteSuiteEntry) : String :=
  match e.oracleFile with
  | some p => p
  | none => (e.implArgs.find? fun a => !a.startsWith "-").getD e.implCmd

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

/-- Validate semantic invariants of one parsed `RefuteSuiteEntry`.
Universal invariants (non-empty name, spec, real production sources, test/oracle
command, and valid adversarial goals) apply to EVERY kind; Quint-specific fields
(`main`, `traces`, `maxSteps`, non-identity `fault`) apply strictly to `.quintItf`. -/
def validateRefuteSuiteEntry (e : RefuteSuiteEntry) : Except String RefuteSuiteEntry :=
  if e.name.isEmpty then .error "target name must be non-empty"
  else if e.specPath.isEmpty then .error s!"target '{e.name}': spec must be non-empty"
  else if e.sourceFiles.isEmpty then .error s!"target '{e.name}': sources must be non-empty"
  else if e.implCmd.isEmpty then .error s!"target '{e.name}': implCmd must be non-empty"
  else if !(e.adversarialGoals.all AdversarialGoalSpec.valid) then
    .error s!"target '{e.name}': invalid adversarialGoal (empty name/predicate or zero samples/steps)"
  else if !(e.attackReplays.all AttackReplaySpec.valid) then
    .error s!"target '{e.name}': invalid attackReplay (empty name, traceFile, or cmd)"
  else
    match e.kind with
    | .nativeTest => .ok e
    | .quintItf =>
        if e.mainMod.isEmpty then .error s!"target '{e.name}': main must be non-empty"
        else if e.traces == 0 then .error s!"target '{e.name}': traces must be >= 1"
        else if e.maxSteps == 0 then .error s!"target '{e.name}': maxSteps must be >= 1"
        else if e.faultAnchor.isEmpty || e.faultMutant.isEmpty then
          .error s!"target '{e.name}': fault anchor and mutant must be non-empty"
        else if e.faultAnchor == e.faultMutant then
          .error s!"target '{e.name}': fault mutant must differ from anchor"
        else .ok e

theorem validateRefuteSuiteEntry_rejects_identity_fault (e : RefuteSuiteEntry)
    (hKind : e.kind = .quintItf) (hEq : e.faultAnchor = e.faultMutant) :
    (validateRefuteSuiteEntry e).isOk = false := by
  unfold validateRefuteSuiteEntry
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rw [hKind]
  dsimp only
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
  simp [hAllFalse, Except.isOk, Except.toBool]

theorem validateRefuteSuiteEntry_rejects_invalid_attack_replay (e : RefuteSuiteEntry)
    (a : AttackReplaySpec) (hMem : a ∈ e.attackReplays) (hBad : a.valid = false) :
    (validateRefuteSuiteEntry e).isOk = false := by
  have hAllFalse : e.attackReplays.all AttackReplaySpec.valid = false := by
    rw [List.all_eq_false]
    exact ⟨a, hMem, by simp [hBad]⟩
  unfold validateRefuteSuiteEntry
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp [hAllFalse, Except.isOk, Except.toBool]

/-- A `.nativeTest` entry requires ZERO Quint/fault boilerplate once bound to
non-empty real production sources, spec/proof path, and native test command. -/
theorem validateRefuteSuiteEntry_nativeTest_admits_without_quint (e : RefuteSuiteEntry)
    (hKind : e.kind = .nativeTest)
    (hName : e.name.isEmpty = false)
    (hSpec : e.specPath.isEmpty = false)
    (hSrc : e.sourceFiles.isEmpty = false)
    (hCmd : e.implCmd.isEmpty = false)
    (hGoals : e.adversarialGoals.all AdversarialGoalSpec.valid = true)
    (hAttacks : e.attackReplays.all AttackReplaySpec.valid = true) :
    (validateRefuteSuiteEntry e).isOk = true := by
  unfold validateRefuteSuiteEntry
  simp [hName, hSpec, hSrc, hCmd, hGoals, hAttacks, hKind, Except.isOk, Except.toBool]

private def parseStringKvMapE (j : Lean.Json) (fieldName ctx : String) :
    Except String (List (String × String)) := do
  match j.getObjVal? fieldName with
  | .error _ => pure []
  | .ok (.obj kvs) =>
      let mut out : List (String × String) := []
      for (k, v) in kvs.toList do
        match v with
        | .str s =>
            if k.trimAscii.toString.isEmpty then
              throw s!"{ctx}.{fieldName}: key must be non-empty"
            out := out ++ [(k, s)]
        | _ => throw s!"{ctx}.{fieldName}.{k}: value must be a JSON string"
      pure out
  | .ok _ => throw s!"{ctx}: field '{fieldName}' must be a JSON object"

private def parseOverlayAdapterObjE (obj : Lean.Json) (ctx : String) :
    Except String OverlayAdapter := do
  let buildCmd ←
    match obj.getObjVal? "buildCmd" with
    | .error _ => pure none
    | .ok (.str s) =>
        let t := s.trimAscii.toString
        if t.isEmpty then throw s!"{ctx}: field 'buildCmd' must be non-empty" else pure (some t)
    | .ok _ => throw s!"{ctx}: field 'buildCmd' must be a JSON string"
  let buildArgs ←
    match obj.getObjVal? "buildArgs" with
    | .error _ => pure []
    | .ok _ => jsonReqStrList obj "buildArgs" ctx true
  let runInOverlay ←
    match obj.getObjVal? "runInOverlay" with
    | .error _ => pure false
    | .ok (.bool b) => pure b
    | .ok _ => throw s!"{ctx}: field 'runInOverlay' must be a JSON boolean"
  let envPrepend ← parseStringKvMapE obj "envPrepend" ctx
  let envSet ← parseStringKvMapE obj "envSet" ctx
  let oraclePrefixArgs ←
    match obj.getObjVal? "oraclePrefixArgs" with
    | .error _ => pure []
    | .ok _ => jsonReqStrList obj "oraclePrefixArgs" ctx true
  pure { buildCmd, buildArgs, runInOverlay, envPrepend, envSet, oraclePrefixArgs }

private def parseTopAdapterMapE (root : Lean.Json) (fieldName : String) :
    Except String (List (String × OverlayAdapter)) := do
  match root with
  | .obj _ =>
      match root.getObjVal? fieldName with
      | .error _ => pure []
      | .ok (.obj kvs) =>
          let mut out : List (String × OverlayAdapter) := []
          for (key, v) in kvs.toList do
            if key.trimAscii.toString.isEmpty then
              throw s!"refute-suite.{fieldName}: adapter key must be non-empty"
            let ad ← parseOverlayAdapterObjE v s!"refute-suite.{fieldName}.{key}"
            out := out ++ [(key, ad)]
          pure out
      | .ok _ => throw s!"refute-suite: field '{fieldName}' must be a JSON object"
  | _ => pure []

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
        let tier ← parseVerificationTierE gObj gCtx
        let step ←
          match gObj.getObjVal? "step" with
          | .error _ => pure none
          | .ok (.str s) =>
              let t := s.trimAscii.toString
              if t.isEmpty then throw s!"{gCtx}: field 'step' must be non-empty" else pure (some t)
          | .ok _ => throw s!"{gCtx}: field 'step' must be a JSON string"
        seen := gName :: seen
        goals := goals ++
          [{ name := gName, predicate := pred, mode := mode,
             maxSamples := maxSamples, maxSteps := maxSteps, tier := tier, step := step }]
        gIdx := gIdx + 1
      pure goals
  | .ok _ => throw s!"{ctx}: field 'adversarialGoals' must be a JSON array"

private def parseAttackReplaysE (item : Lean.Json) (ctx : String) :
    Except String (List AttackReplaySpec) := do
  match item.getObjVal? "attackReplays" with
  | .error _ => pure []
  | .ok (.arr arr) =>
      let mut out : List AttackReplaySpec := []
      let mut seen : List String := []
      let mut aIdx : Nat := 0
      for aObj in arr do
        let aCtx := s!"{ctx}.attackReplays[{aIdx}]"
        let aName ← jsonReqTrimmedStr aObj "name" aCtx
        if seen.contains aName then
          throw s!"{aCtx}: duplicate attackReplay name '{aName}'"
        let traceFile ← jsonReqTrimmedStr aObj "traceFile" aCtx
        let cmd ←
          match aObj.getObjVal? "cmd" with
          | .error _ => pure none
          | .ok (.str s) =>
              let t := s.trimAscii.toString
              if t.isEmpty then throw s!"{aCtx}: field 'cmd' must be non-empty" else pure (some t)
          | .ok _ => throw s!"{aCtx}: field 'cmd' must be a JSON string"
        let args ←
          match aObj.getObjVal? "args" with
          | .error _ => pure []
          | .ok _ => jsonReqStrList aObj "args" aCtx true
        let expectRejected ←
          match aObj.getObjVal? "expectRejected" with
          | .error _ => pure true
          | .ok (.bool b) => pure b
          | .ok _ => throw s!"{aCtx}: field 'expectRejected' must be a JSON boolean"
        let tier ← parseVerificationTierE aObj aCtx
        seen := aName :: seen
        out := out ++ [{ name := aName, traceFile := traceFile, cmd := cmd,
                         args := args, expectRejected := expectRejected, tier := tier }]
        aIdx := aIdx + 1
      pure out
  | .ok _ => throw s!"{ctx}: field 'attackReplays' must be a JSON array"

private def parseProfileRefOrObjE (profiles : List RefutationProfile) (val : Lean.Json)
    (fallbackKey ctx : String) : Except String RefutationProfile :=
  match val with
  | .str s =>
      let name := s.trimAscii.toString
      if name.isEmpty then throw s!"{ctx}: profile name must be non-empty"
      else resolveRefutationProfile profiles name
  | .obj _ => parseOneRefutationProfileE fallbackKey val ctx
  | _ => throw s!"{ctx}: 'profile' must be a profile name string or JSON object"

private def parseDomainProfilesMapE (profiles : List RefutationProfile) (root : Lean.Json) :
    Except String (List (String × RefutationProfile)) :=
  match root.getObjVal? "domainProfiles" with
  | .error _ => pure []
  | .ok (.obj m) => do
      let mut out : List (String × RefutationProfile) := []
      for (dom, v) in m.toList do
        let key := dom.trimAscii.toString
        if key.isEmpty then
          throw "refute-suite.domainProfiles: domain name must be non-empty"
        let prof ← parseProfileRefOrObjE profiles v s!"domain:{key}" s!"refute-suite.domainProfiles.{key}"
        out := out ++ [(key, prof)]
      pure out
  | .ok _ => throw "refute-suite: field 'domainProfiles' must be a JSON object"

set_option genSizeOf false in
set_option genInjectivity false in
/-- Optional declarative target/domain selection scope inside a suite or Agent
POO overlay manifest (`"select": { "targets": [...], "domains": [...] }`). -/
structure SuiteSelectSpec where
  targets : List String := []
  domains : List String := []
  deriving BEq, Repr

private def parseSuiteSelectSpecE (root : Lean.Json) : Except String SuiteSelectSpec :=
  match root.getObjVal? "select" with
  | .error _ => pure {}
  | .ok obj =>
      match obj with
      | .obj _ => do
          let ts ←
            match obj.getObjVal? "targets" with
            | .error _ => pure []
            | .ok _ => jsonReqStrList obj "targets" "refute-suite.select" true
          let ds ←
            match obj.getObjVal? "domains" with
            | .error _ => pure []
            | .ok _ => jsonReqStrList obj "domains" "refute-suite.select" true
          pure { targets := ts, domains := ds }
      | _ => throw "refute-suite: field 'select' must be a JSON object"

set_option genSizeOf false in
set_option genInjectivity false in
/-- Parsed `--refute-suite` JSON manifest including declarative `profiles`,
`defaultProfile`, per-domain `domainProfiles`, and optional declarative `select`. -/
structure RefuteSuiteManifest where
  entries : List RefuteSuiteEntry
  profiles : List RefutationProfile := []
  defaultProfile : String := "balanced"
  domainProfiles : List (String × RefutationProfile) := []
  select : SuiteSelectSpec := {}
  premiseRules : List PremiseRuleSpec := []
  sourceTargets : List SourceTargetSpec := []
  premiseTarget? : Option String := none
  premiseRoot? : Option String := none
  requirePremises : Bool := false
  strictAdvisoryPremises : Bool := false
  deriving BEq, Repr

/-- Strictly parse an already-decoded `--refute-suite` `Lean.Json` object with
declarative profiles, failing closed on any invalid profile, missing/invalid
field, identity fault, or duplicate target name. -/
def parseRefuteSuiteManifestJsonE (root : Lean.Json) : Except String RefuteSuiteManifest := do
  let items ← extractJsonArrayField root "targets" "refute-suite"
  if items.isEmpty then
    throw "refute-suite: 'targets' array must be non-empty"
  let topOverlayAdapters ← parseTopAdapterMapE root "overlayAdapters"
  let topCommandAdapters ← parseTopAdapterMapE root "commandAdapters"
  let profiles ← parseProfilesMapE root
  let defaultProfile ←
    match root.getObjVal? "defaultProfile" with
    | .error _ => pure "balanced"
    | .ok _ => jsonReqTrimmedStr root "defaultProfile" "refute-suite"
  let _ ← resolveRefutationProfile profiles defaultProfile
  let domainProfiles ← parseDomainProfilesMapE profiles root
  let selectSpec ← parseSuiteSelectSpecE root
  let mut out : List RefuteSuiteEntry := []
  let mut seenNames : List String := []
  let mut idx : Nat := 0
  for item in items do
    let ctx := s!"targets[{idx}]"
    let name ← jsonReqTrimmedStr item "name" ctx
    if seenNames.contains name then
      throw s!"{ctx}: duplicate target name '{name}'"
    let kind ←
      match item.getObjVal? "kind" with
      | .error _ => pure SuiteTargetKind.quintItf
      | .ok (.str "quint-itf") => pure SuiteTargetKind.quintItf
      | .ok (.str "native-test") => pure SuiteTargetKind.nativeTest
      | .ok _ => throw s!"{ctx}: field 'kind' must be \"quint-itf\" or \"native-test\""
    let specPath ← jsonReqTrimmedStr item "spec" ctx
    let sourceFiles ← jsonReqStrList item "sources" ctx false
    let implCmd ← jsonReqTrimmedStr item "implCmd" ctx
    let implArgs ← jsonReqStrList item "implArgs" ctx true
    let oracleFile ←
      match item.getObjVal? "oracleFile" with
      | .error _ => pure none
      | .ok (.str s) =>
          let t := s.trimAscii.toString
          if t.isEmpty then throw s!"{ctx}: field 'oracleFile' must be non-empty" else pure (some t)
      | .ok _ => throw s!"{ctx}: field 'oracleFile' must be a JSON string"
    let overlay ←
      match item.getObjVal? "overlay" with
      | .error _ => pure none
      | .ok obj => some <$> parseOverlayAdapterObjE obj s!"{ctx}.overlay"
    let batchTraces ←
      match item.getObjVal? "batchTraces" with
      | .ok (.bool b) => pure b
      | .ok _ => throw s!"{ctx}: field 'batchTraces' must be a JSON boolean"
      | .error _ => pure false
    let (mainMod, traces, maxSteps, faultAnchor, faultMutant) ←
      match kind with
      | .nativeTest => do
          let m ←
            match item.getObjVal? "main" with
            | .error _ => pure ""
            | .ok _ => jsonReqTrimmedStr item "main" ctx
          let ms ←
            match item.getObjVal? "maxSteps" with
            | .error _ => pure 25
            | .ok _ => jsonReqPosNat item "maxSteps" ctx
          pure (m, 1, ms, "", "")
      | .quintItf => do
          let m ← jsonReqTrimmedStr item "main" ctx
          let t ← jsonReqPosNat item "traces" ctx
          let ms ← jsonReqPosNat item "maxSteps" ctx
          let fObj ← (item.getObjVal? "fault").mapError fun e => s!"{ctx}: missing 'fault' object ({e})"
          let fa ← jsonReqRawStr fObj "anchor" s!"{ctx}.fault"
          let fm ← jsonReqRawStr fObj "mutant" s!"{ctx}.fault"
          pure (m, t, ms, fa, fm)
    let adversarialGoals ← parseAdversarialGoalsE item maxSteps ctx
    let attackReplays ← parseAttackReplaysE item ctx
    let domains ←
      match item.getObjVal? "domains" with
      | .error _ => pure ["safety"]
      | .ok _ =>
          let ds ← jsonReqStrList item "domains" ctx false
          pure (ds.foldl (fun acc d => if acc.contains d then acc else acc ++ [d]) [])
    let targetProfile? ←
      match item.getObjVal? "profile" with
      | .error _ => pure none
      | .ok pv => some <$> parseProfileRefOrObjE profiles pv s!"target:{name}" s!"{ctx}.profile"
    let entry ← validateRefuteSuiteEntry
      { name := name, kind := kind, specPath := specPath, mainMod := mainMod,
        traces := traces, maxSteps := maxSteps, sourceFiles := sourceFiles,
        implCmd := implCmd, implArgs := implArgs,
        oracleFile := oracleFile,
        faultAnchor := faultAnchor, faultMutant := faultMutant,
        batchTraces := batchTraces,
        adversarialGoals := adversarialGoals,
        attackReplays := attackReplays,
        domains := domains,
        profile? := targetProfile?,
        overlay := overlay,
        overlayAdapters := topOverlayAdapters,
        commandAdapters := topCommandAdapters }
    seenNames := name :: seenNames
    out := out ++ [entry]
    idx := idx + 1
  let requirePremises ←
    match root.getObjVal? "requirePremises" with
    | .error _ => pure false
    | .ok (.bool b) => pure b
    | .ok _ => throw "refute-suite: field 'requirePremises' must be a JSON boolean"
  let strictAdvPremises ←
    match root.getObjVal? "strictAdvisoryPremises" with
    | .error _ => pure false
    | .ok (.bool b) => pure b
    | .ok _ => throw "refute-suite: field 'strictAdvisoryPremises' must be a JSON boolean"
  let sourceTargets ← parseSourceTargetsMapE root
  let premiseTarget? ←
    match root.getObjVal? "premiseTarget" with
    | .error _ => pure none
    | .ok (.str s) =>
        let t := s.trimAscii.toString
        if t.isEmpty then throw "refute-suite: field 'premiseTarget' must be non-empty"
        else if !(sourceTargets.any (fun st => st.name == t)) then
          throw s!"refute-suite: 'premiseTarget' refers to undeclared sourceTarget '{t}'"
        else pure (some t)
    | .ok _ => throw "refute-suite: field 'premiseTarget' must be a JSON string"
  let premiseRoot? ←
    match root.getObjVal? "premiseRoot" with
    | .error _ => pure none
    | .ok (.str s) =>
        let t := s.trimAscii.toString
        if t.isEmpty then throw "refute-suite: field 'premiseRoot' must be non-empty" else pure (some t)
    | .ok _ => throw "refute-suite: field 'premiseRoot' must be a JSON string"
  let premiseRules ←
    match root.getObjVal? "premiseRules" with
    | .error _ => pure []
    | .ok (.arr arr) => parsePremiseRuleListJsonE arr.toList
    | .ok _ => throw "refute-suite: field 'premiseRules' must be a JSON array"
  if requirePremises && premiseRules.isEmpty then
    throw "refute-suite: 'requirePremises' is true but 'premiseRules' is empty"
  pure { entries := out, profiles := profiles, defaultProfile := defaultProfile,
         domainProfiles := domainProfiles, select := selectSpec,
         premiseRules := premiseRules, sourceTargets := sourceTargets,
         premiseTarget? := premiseTarget?, premiseRoot? := premiseRoot?,
         requirePremises := requirePremises, strictAdvisoryPremises := strictAdvPremises }

/-- Strictly parse a `--refute-suite` JSON string with declarative profiles. -/
def parseRefuteSuiteManifestFullE (content : String) : Except String RefuteSuiteManifest := do
  let root ← (Lean.Json.parse content).mapError fun e => s!"refute-suite JSON parse error: {e}"
  parseRefuteSuiteManifestJsonE root

/-- Strictly parse a `--refute-suite` JSON manifest, returning its validated
targets list (backwards-compatible projection of `parseRefuteSuiteManifestFullE`). -/
def parseRefuteSuiteManifestE (content : String) : Except String (List RefuteSuiteEntry) :=
  (parseRefuteSuiteManifestFullE content).map RefuteSuiteManifest.entries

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
