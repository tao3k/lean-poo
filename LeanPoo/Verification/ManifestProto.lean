import LeanPoo.Prototype.Compose
import LeanPoo.Verification.Manifest
import LeanPoo.Verification.JsonProto
import LeanPoo.Verification.JsonProtoIO

/-!
  POO Prototype-Oriented Modular Verification Manifest Engine
  (`LeanPoo.Verification.ManifestProto`).

  Lifts declarative verification JSON manifests directly into `LeanPoo`'s own
  typed prototype algebra (`LeanPoo.Prototype.Proto`, `compose`, `Chain` —
  Jsonnet / POOF semantics):
  - **Manifest & Fragment Composition (`includes` + file-level `extends`)**:
    A minimal root manifest holds shared `profiles`, `overlayAdapters`,
    `commandAdapters`, and `targetTemplates`, while `includes` imports atomic
    single-target files or recursively scans directories of `*.json` fragments
    in deterministic lexicographical order (with fail-closed cycle detection).
  - **Prototype Inheritance (`extends`)**:
    Profiles, `targetTemplates`, and individual targets declare single or
    multiple mixin parents (`"extends": "native-gxtest"` or
    `"extends": ["base", "mixin"]`), composed left-to-right via
    `LeanPoo.Prototype.compose` with recursive object deep-merge and Jsonnet
    additive array slots (`"<field>+"`).
  - **Late-Bound Self References (`${self.<slot>}`)**:
    After prototype composition, top-level string slots of `self` are
    interpolated across nested strings (single-pass, guaranteed termination).
  - **100% Language-Agnostic & Kernel-Checked**:
    Zero language hardcoding; prototype associativity, cycle rejection,
    unknown-parent rejection, and duplicate-target rejection are kernel-proved.
-/

namespace LeanPoo.Verification

open LeanPoo.Prototype

/-! ## 1. Jsonnet / POO Prototype Algebra over `Lean.Json` -/

/-- A POO prototype transforming a `Lean.Json` object with access to final `self`
and the inherited `Lean.Json` state. -/
abbrev JsonProto := Proto Lean.Json Lean.Json Lean.Json

private abbrev jsonObjEntries := jObjEntries
private abbrev jsonLookup? := jLookup?
private abbrev jsonSetKey := jSetKey
private def jsonDropKey (j : Lean.Json) (key : String) : Lean.Json := jDropKeys j [key]
private abbrev stripTrailingPlus? := jStripTrailingPlus?

/-- Recursive Jsonnet/POO deep-merge of JSON values with bounded fuel:
- Object + Object: recursively merges overlapping object slots, appends array
  slots declared with trailing `+` (`"<k>+"`), and lets child override leaf slots.
- Non-object override replaces base completely. -/
def jsonDeepMergeFuel : Nat → Lean.Json → Lean.Json → Lean.Json
  | 0, _, override => override
  | fuel + 1, .obj b, .obj o =>
      let merged :=
        o.toList.foldl (fun acc (k, v) =>
          match stripTrailingPlus? k, v with
          | some baseKey, .arr ovs =>
              match jsonLookup? acc baseKey with
              | some (.arr bvs) => jsonSetKey acc baseKey (.arr (bvs ++ ovs))
              | _ => jsonSetKey acc baseKey (.arr ovs)
          | _, _ =>
              match jsonLookup? acc k, v with
              | some (.obj bv), .obj ov =>
                  jsonSetKey acc k (jsonDeepMergeFuel fuel (.obj bv) (.obj ov))
              | _, _ => jsonSetKey acc k v) b.toList
      Lean.Json.mkObj merged
  | _ + 1, _, override => override

/-- Canonical POO deep-merge of two JSON objects (depth cap 64). -/
def jsonDeepMerge (base override : Lean.Json) : Lean.Json :=
  jsonDeepMergeFuel 64 base override

/-- Lift a JSON patch object into a `LeanPoo.Prototype.Proto` (`JsonProto`). -/
def jsonPatchProto (patch : Lean.Json) : JsonProto :=
  fun _self inherited => jsonDeepMerge inherited patch

/-- Build a `LeanPoo.Prototype.Chain` from a base-to-child list of JSON patches
and evaluate it via `LeanPoo.Prototype.Chain.toProto`. Later entries in `layers`
have higher precedence (override earlier entries). -/
def jsonLayersToChain : List Lean.Json → Chain Lean.Json Lean.Json Lean.Json
  | [] => .nil
  | layer :: rest => (jsonLayersToChain rest).append (.cons (jsonPatchProto layer) .nil)

/-- Materialize a base-to-child list of JSON prototype layers through
`LeanPoo.Prototype.Chain.toProto`. -/
def composeJsonLayers (layers : List Lean.Json) : Lean.Json :=
  let empty := Lean.Json.mkObj []
  (jsonLayersToChain layers).toProto empty empty

/-- Associativity of JSON prototype composition inherited directly from
`LeanPoo.Prototype.compose_assoc`. -/
theorem jsonPatchProto_compose_assoc (a b c : Lean.Json) :
    compose (compose (jsonPatchProto a) (jsonPatchProto b)) (jsonPatchProto c) =
      compose (jsonPatchProto a) (compose (jsonPatchProto b) (jsonPatchProto c)) :=
  LeanPoo.Prototype.compose_assoc (jsonPatchProto a) (jsonPatchProto b) (jsonPatchProto c)

/-- Empty layer list composes to the empty JSON object. -/
theorem composeJsonLayers_nil :
    composeJsonLayers [] = Lean.Json.mkObj [] := rfl

/-! ## 2. Late-Bound `${self.<slot>}` Interpolation -/

private def selfStringSlots (obj : Lean.Json) : List (String × String) :=
  (jsonObjEntries obj).filterMap fun (k, v) =>
    match v with
    | .str s => some (k, s)
    | _ => none

private def substSelfString (slots : List (String × String)) (s : String) : String :=
  slots.foldl (fun acc (k, v) => acc.replace ("${self." ++ k ++ "}") v) s

private def resolveSelfRefsFuel : Nat → List (String × String) → Lean.Json → Lean.Json
  | 0, _, j => j
  | _, _, .null => .null
  | _, _, .bool b => .bool b
  | _, _, .num n => .num n
  | _, slots, .str s => .str (substSelfString slots s)
  | fuel + 1, slots, .arr xs => .arr (xs.map (resolveSelfRefsFuel fuel slots))
  | fuel + 1, slots, .obj m =>
      Lean.Json.mkObj (m.toList.map fun (k, v) => (k, resolveSelfRefsFuel fuel slots v))

/-- Interpolate `${self.<slot>}` placeholders across all nested string fields
of `obj` using the top-level string slots of `obj` (single-pass, total). -/
def resolveSelfRefs (obj : Lean.Json) : Lean.Json :=
  let slots := selfStringSlots obj
  if slots.isEmpty then obj else resolveSelfRefsFuel 32 slots obj

/-! ## 3. Named Prototype Environment & `extends` Resolution -/

/-- Parse optional `"extends"` field as a list of non-empty parent names
(accepts either a single JSON string or a JSON array of strings). -/
abbrev parseExtendsListE := parseProtoExtendsE

/-- Pure, structurally-terminating prototype resolver over a named prototype
environment `env`. Rejects cyclic `extends` chains and unknown parent prototypes
fail-closed, composing parent prototypes left-to-right under child via
`LeanPoo.Prototype.compose`. -/
def resolveNamedProtoE (env : List (String × Lean.Json)) (ctx : String) :
    Nat → List String → String → Except String Lean.Json
  | 0, _, name =>
      .error s!"{ctx}: prototype inheritance depth exceeded while resolving '{name}'"
  | fuel + 1, visiting, name =>
      if visiting.contains name then
        .error s!"{ctx}: circular 'extends' reference involving '{name}'"
      else
        match jsonLookup? env name with
        | none =>
            .error s!"{ctx}: unknown prototype '{name}'"
        | some raw => do
            let parents ← parseExtendsListE raw s!"{ctx}.{name}"
            let resolvedParents ←
              parents.mapM fun p => resolveNamedProtoE env ctx fuel (name :: visiting) p
            let own := jsonDropKey raw "extends"
            pure (composeJsonLayers (resolvedParents ++ [own]))

/-- Cycle-rejection theorem: any prototype already in `visiting` fails closed. -/
theorem resolveNamedProtoE_rejects_cycle (env : List (String × Lean.Json))
    (ctx : String) (fuel : Nat) (visiting : List String) (name : String)
    (hMem : visiting.contains name = true) :
    (resolveNamedProtoE env ctx (fuel + 1) visiting name).isOk = false := by
  unfold resolveNamedProtoE
  rw [hMem]
  rfl

/-- Unknown-parent theorem: requesting a prototype absent from `env` fails closed. -/
theorem resolveNamedProtoE_rejects_unknown (env : List (String × Lean.Json))
    (ctx : String) (fuel : Nat) (visiting : List String) (name : String)
    (hNotVis : visiting.contains name = false)
    (hNone : jsonLookup? env name = none) :
    (resolveNamedProtoE env ctx (fuel + 1) visiting name).isOk = false := by
  unfold resolveNamedProtoE
  rw [hNotVis, hNone]
  rfl

/-- Resolve every user-declared prototype in `userEnv` against a combined
environment `baseEnv ++ userEnv` (user definitions shadow built-in bases only
when named identically, while still inheriting from other base names). -/
def resolveProtoMapE (baseEnv userEnv : List (String × Lean.Json)) (ctx : String) :
    Except String (List (String × Lean.Json)) := do
  let fullEnv := userEnv ++ baseEnv
  let fuel := fullEnv.length + 2
  userEnv.mapM fun (k, _) => do
    let v ← resolveNamedProtoE fullEnv ctx fuel [] k
    pure (k, v)

/-- Built-in `RefutationProfile` presets encoded as JSON base prototypes so
custom profiles can write `"extends": "aggressive"` or `"extends": "balanced"`. -/
def builtinProfileProtosJson : List (String × Lean.Json) :=
  builtinRefutationProfiles.map fun p =>
    (p.name, Lean.Json.mkObj
      [ ("mutantsPerFile", Lean.Json.num p.mutantsPerFile),
        ("blockingMutantsPerFile", Lean.Json.num p.blockingMutantsPerFile),
        ("traceScalePct", Lean.Json.num p.traceScalePct),
        ("goalSampleScalePct", Lean.Json.num p.goalSampleScalePct),
        ("goalStepScalePct", Lean.Json.num p.goalStepScalePct),
        ("quintSimSamples", Lean.Json.num p.quintSimSamples),
        ("quintMutantSamples", Lean.Json.num p.quintMutantSamples),
        ("includeExploratory", Lean.Json.bool p.includeExploratory),
        ("noisePolicy", Lean.Json.str p.noisePolicy.tag) ])

/-- Expand a single target JSON prototype against materialized `templates`,
applying `extends` via `LeanPoo.Prototype.compose` and interpolating
`${self.<slot>}` late bindings. Fails closed on unknown template names. -/
def expandTargetProtoE (templates : List (String × Lean.Json)) (rawTarget : Lean.Json)
    (ctx : String) : Except String Lean.Json := do
  let parents ← parseExtendsListE rawTarget ctx
  let parentObjs ← parents.mapM fun p =>
    match jsonLookup? templates p with
    | some tpl => pure tpl
    | none => throw s!"{ctx}: unknown target template '{p}'"
  let own := jsonDropKey rawTarget "extends"
  let composed := composeJsonLayers (parentObjs ++ [own])
  pure (resolveSelfRefs composed)

/-- Unknown-template theorem: a target referencing an absent template fails closed. -/
theorem expandTargetProtoE_rejects_unknown_template (templates : List (String × Lean.Json))
    (rawTarget : Lean.Json) (ctx parent : String)
    (hExt : parseExtendsListE rawTarget ctx = .ok [parent])
    (hMissing : jsonLookup? templates parent = none) :
    (expandTargetProtoE templates rawTarget ctx).isOk = false := by
  unfold expandTargetProtoE
  rw [hExt]
  simp [List.mapM, List.mapM.loop, hMissing, bind, Except.bind,
        throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

/-- Materialize an inline `"profile"` value (either a profile name string or an
inline JSON object that may itself use POO `"extends"` against `profileEnv`). -/
def materializeInlineProfileFieldE (profileEnv : List (String × Lean.Json))
    (val : Lean.Json) (ctx : String) : Except String Lean.Json :=
  match val with
  | .str _ => pure val
  | .obj _ => do
      let parents ← parseExtendsListE val ctx
      let parentObjs ← parents.mapM fun p =>
        match jsonLookup? profileEnv p with
        | some po => pure po
        | none => throw s!"{ctx}: unknown parent profile '{p}'"
      let own := jsonDropKey val "extends"
      let composed := composeJsonLayers (parentObjs ++ [own])
      match composed.getObjVal? "name" with
      | .ok _ => pure composed
      | .error _ =>
          if parents.isEmpty then pure composed
          else
            let autoName := s!"{String.intercalate "+" parents}+custom"
            pure (Lean.Json.mkObj (jsonSetKey (jsonObjEntries composed) "name" (Lean.Json.str autoName)))
  | _ => throw s!"{ctx}: 'profile' must be a profile name string or JSON object"

private def targetNameOfJson (j : Lean.Json) : Option String :=
  match j.getObjVal? "name" with
  | .ok (.str s) => some s.trimAscii.toString
  | _ => none

/-- Apply declarative `"targetOverrides"` POO patches onto expanded target JSON
objects, failing closed if any override references an unknown target name. -/
def applyTargetOverridesE (overrides : List (String × Lean.Json))
    (targets : List Lean.Json) : Except String (List Lean.Json) :=
  if overrides.isEmpty then
    .ok targets
  else
    let knownNames := targets.filterMap targetNameOfJson
    let unknown := (overrides.map Prod.fst).filter fun n => !knownNames.contains n
    if !unknown.isEmpty then
      .error s!"refute-suite.targetOverrides: unknown target(s): {String.intercalate ", " unknown}"
    else
      .ok <| targets.map fun t =>
        match targetNameOfJson t with
        | some nm =>
            match jsonLookup? overrides nm with
            | some patch => resolveSelfRefs (jsonDeepMerge t patch)
            | none => t
        | none => t

/-- Fail-closed override theorem: any target override referencing an unknown
target name fails closed. -/
theorem applyTargetOverridesE_rejects_unknown (overrides : List (String × Lean.Json))
    (targets : List Lean.Json) (nm : String) (patch : Lean.Json)
    (hMem : (nm, patch) ∈ overrides)
    (hMissing : (targets.filterMap targetNameOfJson).contains nm = false) :
    (applyTargetOverridesE overrides targets).isOk = false := by
  have hNe : overrides.isEmpty = false := by
    cases overrides with
    | nil => cases hMem
    | cons _ _ => rfl
  unfold applyTargetOverridesE
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  have hNmMem : nm ∈ overrides.map Prod.fst := List.mem_map.mpr ⟨(nm, patch), hMem, rfl⟩
  have hUnkMem : nm ∈ (overrides.map Prod.fst).filter (fun n => !(targets.filterMap targetNameOfJson).contains n) :=
    List.mem_filter.mpr ⟨hNmMem, by rw [hMissing]; rfl⟩
  have hUnkNe : ((overrides.map Prod.fst).filter (fun n => !(targets.filterMap targetNameOfJson).contains n)).isEmpty = false := by
    cases hEq : (overrides.map Prod.fst).filter (fun n => !(targets.filterMap targetNameOfJson).contains n) with
    | nil => rw [hEq] at hUnkMem; cases hUnkMem
    | cons _ _ => rfl
  rw [hUnkNe]
  rfl

/-- Expand all POO prototype features (`profiles`, `domainProfiles`,
`targetTemplates`, `ruleTemplates`, `$variants`, `${super.*}`, `${self.*}`,
`targetOverrides`, `ruleOverrides`, inline `"profile"`). When `stripMeta = false`,
preserves `$`-meta keys so IO loaders can resolve cross-file `$import` nodes
before final `$each`/`$required` validation. -/
def expandSuiteProtoJsonE (root : Lean.Json) (stripMeta : Bool) : Except String Lean.Json := do
  let (resolvedProfilesObj?, fullProfileEnv) ←
    match root.getObjVal? "profiles" with
    | .error _ => pure (none, builtinProfileProtosJson)
    | .ok (.obj kvs) =>
        let resolved ← resolveProtoMapE builtinProfileProtosJson kvs.toList "refute-suite.profiles"
        pure (some (Lean.Json.mkObj resolved), resolved ++ builtinProfileProtosJson)
    | .ok _ => throw "refute-suite: field 'profiles' must be a JSON object"
  let resolvedDomProfilesObj? ←
    match root.getObjVal? "domainProfiles" with
    | .error _ => pure none
    | .ok (.obj kvs) => do
        let resolved ← kvs.toList.mapM fun (dom, v) => do
          let mv ← materializeInlineProfileFieldE fullProfileEnv v s!"refute-suite.domainProfiles.{dom}"
          pure (dom, mv)
        pure (some (Lean.Json.mkObj resolved))
    | .ok _ => throw "refute-suite: field 'domainProfiles' must be a JSON object"
  let templates ←
    match root.getObjVal? "targetTemplates" with
    | .error _ => pure []
    | .ok (.obj kvs) => do
        let _ ← resolveLinearizedProtoMapE [] kvs.toList "refute-suite.targetTemplates"
        pure kvs.toList
    | .ok _ => throw "refute-suite: field 'targetTemplates' must be a JSON object"
  let rawTargets ←
    match root.getObjVal? "targets" with
    | .ok (.arr arr) => pure arr.toList
    | .ok _ => throw "refute-suite: field 'targets' must be a JSON array"
    | .error _ => throw "refute-suite: missing required field 'targets' (or 'includes')"
  let mut expandedTargets : List Lean.Json := []
  let mut idx : Nat := 0
  for t in rawTargets do
    let ets ← expandProtoWithVariantsE templates t s!"targets[{idx}]" (stripMeta := false)
    expandedTargets := expandedTargets ++ ets
    idx := idx + 1
  let overrides ←
    match root.getObjVal? "targetOverrides" with
    | .error _ => pure []
    | .ok (.obj kvs) => pure kvs.toList
    | .ok _ => throw "refute-suite: field 'targetOverrides' must be a JSON object"
  let patchedTargets ← applyCheckedOverridesE overrides expandedTargets "refute-suite.targetOverrides" stripMeta
  let ruleTemplates ←
    match root.getObjVal? "ruleTemplates" with
    | .error _ => pure []
    | .ok (.obj kvs) => do
        let _ ← resolveLinearizedProtoMapE [] kvs.toList "refute-suite.ruleTemplates"
        pure kvs.toList
    | .ok _ => throw "refute-suite: field 'ruleTemplates' must be a JSON object"
  let rawPremises ←
    match root.getObjVal? "premiseRules" with
    | .error _ => pure []
    | .ok (.arr arr) => pure arr.toList
    | .ok _ => throw "refute-suite: field 'premiseRules' must be a JSON array"
  let mut expandedPremises : List Lean.Json := []
  let mut prIdx : Nat := 0
  for pr in rawPremises do
    let eps ← expandProtoWithVariantsE ruleTemplates pr s!"premiseRules[{prIdx}]" (stripMeta := false)
    expandedPremises := expandedPremises ++ eps
    prIdx := prIdx + 1
  let ruleOverrides ←
    match root.getObjVal? "ruleOverrides" with
    | .error _ => pure []
    | .ok (.obj kvs) => pure kvs.toList
    | .ok _ => throw "refute-suite: field 'ruleOverrides' must be a JSON object"
  let finalPremises ← applyCheckedOverridesE ruleOverrides expandedPremises "refute-suite.ruleOverrides" stripMeta
  let mut finalTargets : List Lean.Json := []
  let mut pIdx : Nat := 0
  for t in patchedTargets do
    match t.getObjVal? "profile" with
    | .error _ => finalTargets := finalTargets ++ [t]
    | .ok pv =>
        let mpv ← materializeInlineProfileFieldE fullProfileEnv pv s!"targets[{pIdx}].profile"
        finalTargets := finalTargets ++ [Lean.Json.mkObj (jsonSetKey (jsonObjEntries t) "profile" mpv)]
    pIdx := pIdx + 1
  let mut finalEntries :=
    (jsonObjEntries root).filter fun kv =>
      kv.1 != "includes" && kv.1 != "extends" && kv.1 != "targetTemplates" &&
      kv.1 != "targetOverrides" && kv.1 != "targets" && kv.1 != "ruleTemplates" &&
      kv.1 != "ruleOverrides" && kv.1 != "premiseRules" && !kv.1.startsWith "$"
  if let some profObj := resolvedProfilesObj? then
    finalEntries := jsonSetKey finalEntries "profiles" profObj
  if let some dpObj := resolvedDomProfilesObj? then
    finalEntries := jsonSetKey finalEntries "domainProfiles" dpObj
  finalEntries := jsonSetKey finalEntries "targets" (.arr finalTargets.toArray)
  if !finalPremises.isEmpty then
    finalEntries := jsonSetKey finalEntries "premiseRules" (.arr finalPremises.toArray)
  pure (Lean.Json.mkObj finalEntries)

private def finalizeSuiteResolvedJsonE (resolved : Lean.Json) : Except String RefuteSuiteManifest := do
  let targets ←
    match resolved.getObjVal? "targets" with
    | .ok (.arr arr) =>
        let mut out : List Lean.Json := []
        let mut idx : Nat := 0
        for t in arr.toList do
          let ft ← finalizeProtoInstanceE t s!"targets[{idx}]" true
          out := out ++ [ft]
          idx := idx + 1
        pure out
    | _ => throw "refute-suite: internal missing 'targets' array"
  let premises ←
    match resolved.getObjVal? "premiseRules" with
    | .error _ => pure []
    | .ok (.arr arr) =>
        let mut out : List Lean.Json := []
        let mut idx : Nat := 0
        for p in arr.toList do
          let fp ← finalizeProtoInstanceE p s!"premiseRules[{idx}]" true
          out := out ++ [fp]
          idx := idx + 1
        pure out
    | _ => throw "refute-suite: internal invalid 'premiseRules' array"
  let mut entries := jsonSetKey (jsonObjEntries resolved) "targets" (.arr targets.toArray)
  if !premises.isEmpty then
    entries := jsonSetKey entries "premiseRules" (.arr premises.toArray)
  parseRefuteSuiteManifestJsonE (Lean.Json.mkObj entries)

/-- Materialize all POO prototype features on an already-composed suite JSON object,
then decode via `parseRefuteSuiteManifestJsonE`. -/
def materializeSuiteProtoJsonE (root : Lean.Json) : Except String RefuteSuiteManifest := do
  let expanded ← expandSuiteProtoJsonE root true
  parseRefuteSuiteManifestJsonE expanded

/-- Pure string entrypoint parsing a POO prototype verification manifest. -/
def parseRefuteSuiteManifestProtoE (content : String) : Except String RefuteSuiteManifest := do
  let root ← (Lean.Json.parse content).mapError fun e => s!"refute-suite JSON parse error: {e}"
  materializeSuiteProtoJsonE root

/-! ## 4. Modular Multi-File & Directory Fragment Loader (`includes` + `extends` + `$import`) -/

private def isSingleTargetFragment (j : Lean.Json) : Bool :=
  match j.getObjVal? "name", j.getObjVal? "targets", j.getObjVal? "includes" with
  | .ok (.str _), .error _, .error _ => true
  | _, _, _ => false

private def mergeSharedSuiteSlotsE (base frag : Lean.Json) (ctx : String) :
    Except String Lean.Json :=
  let sharedKeys :=
    [ "defaultProfile", "profiles", "domainProfiles", "targetTemplates",
      "targetOverrides", "select", "overlayAdapters", "commandAdapters",
      "ruleTemplates", "ruleOverrides", "sourceTargets", "premiseTarget",
      "premiseRoot", "requirePremises",
      "strictAdvisoryPremises", "$sealed", "$appendOnly", "$required", "$min" ]
  let fragShared := Lean.Json.mkObj ((jsonObjEntries frag).filter fun kv => sharedKeys.contains kv.1)
  jsonCheckedMergeE base fragShared ctx

private partial def loadSuiteFragmentRec (root : System.FilePath) (filePath : System.FilePath)
    (visiting : List String) : IO (Except String (Lean.Json × List Lean.Json × List Lean.Json)) := do
  let key := filePath.toString
  if visiting.contains key then
    return .error s!"refute-suite: circular manifest include/extends involving '{key}'"
  if !(← filePath.pathExists) then
    return .error s!"refute-suite: manifest file not found: '{key}'"
  let content ← IO.FS.readFile filePath
  let raw ←
    match Lean.Json.parse content with
    | .ok j => pure j
    | .error err => return .error s!"refute-suite JSON parse error in '{key}': {err}"
  if isSingleTargetFragment raw then
    return .ok (Lean.Json.mkObj [], [raw], [])
  let curDir := filePath.parent.getD root
  let nextVisiting := key :: visiting
  -- 1. Resolve file-level `"extends"` (parent manifest files composed before this file)
  let extPaths ←
    match parseExtendsListE raw key with
    | .ok xs => pure xs
    | .error err => return .error err
  let mut composedShared := Lean.Json.mkObj []
  let mut collectedTargets : List Lean.Json := []
  let mut collectedPremises : List Lean.Json := []
  for ep in extPaths do
    let parentFp := resolveProtoFilePath root curDir ep
    match ← loadSuiteFragmentRec root parentFp nextVisiting with
    | .error err => return .error err
    | .ok (pShared, pTargets, pPremises) =>
        match mergeSharedSuiteSlotsE composedShared pShared key with
        | .error err => return .error err
        | .ok m => composedShared := m
        collectedTargets := collectedTargets ++ pTargets
        collectedPremises := collectedPremises ++ pPremises
  -- 2. Apply this file's own shared slots (enforcing C4 `$sealed`/`$appendOnly`/`$min`)
  match mergeSharedSuiteSlotsE composedShared raw key with
  | .error err => return .error err
  | .ok m => composedShared := m
  -- 3. Collect inline `"targets"` and `"premiseRules"` if present
  match raw.getObjVal? "targets" with
  | .ok (.arr arr) => collectedTargets := collectedTargets ++ arr.toList
  | .ok _ => return .error s!"{key}: field 'targets' must be a JSON array"
  | .error _ => pure ()
  match raw.getObjVal? "premiseRules" with
  | .ok (.arr arr) => collectedPremises := collectedPremises ++ arr.toList
  | .ok _ => return .error s!"{key}: field 'premiseRules' must be a JSON array"
  | .error _ => pure ()
  -- 4. Recursively resolve `"includes"` (files or directories sorted lexicographically)
  let incPaths ←
    match extractProtoIncludesE raw key with
    | .ok xs => pure xs
    | .error err => return .error err
  for ip in incPaths do
    let incFp := resolveProtoFilePath root curDir ip
    if !(← incFp.pathExists) then
      return .error s!"{key}: included path not found: '{ip}' ({incFp})"
    let files ←
      if ← incFp.isDir then
        collectProtoJsonFilesSorted incFp key
      else
        pure [incFp]
    for f in files do
      match ← loadSuiteFragmentRec root f nextVisiting with
      | .error err => return .error err
      | .ok (fShared, fTargets, fPremises) =>
          match mergeSharedSuiteSlotsE composedShared fShared f.toString with
          | .error err => return .error err
          | .ok m => composedShared := m
          collectedTargets := collectedTargets ++ fTargets
          collectedPremises := collectedPremises ++ fPremises
  pure (.ok (composedShared, collectedTargets, collectedPremises))

/-- Load and materialize a modular POO prototype verification manifest from disk
(`includes`, directory scanning, file-level `extends`, `profiles` inheritance,
`targetTemplates`, `ruleTemplates`, `$variants`, `$each`, `$ref`, cross-file
`$import`, C4 `$sealed`/`$appendOnly`/`$min`/`$required`, and unified `premiseRules`). -/
def loadRefuteSuiteManifestProtoIO (root : System.FilePath) (manifestPath : String)
    (overrides : SourceBindingOverrides := {}) :
    IO (Except String RefuteSuiteManifest) := do
  let fp :=
    let p := System.FilePath.mk manifestPath
    if p.isAbsolute then p else root / p
  let curDir := fp.parent.getD root
  match ← loadSuiteFragmentRec root fp [] with
  | .error err => pure (.error err)
  | .ok (sharedObj, allTargets, allPremises) =>
      let bindings ←
        match ← resolveAllSourceTargetsFromJsonIO root sharedObj overrides with
        | .error err => return .error err
        | .ok bs => pure bs
      let mut entries := jsonSetKey (jsonObjEntries sharedObj) "targets" (.arr allTargets.toArray)
      if !allPremises.isEmpty then
        entries := jsonSetKey entries "premiseRules" (.arr allPremises.toArray)
      let assembled :=
        if bindings.isEmpty then Lean.Json.mkObj entries
        else substituteSourcePlaceholdersJson bindings (Lean.Json.mkObj entries)
      match expandSuiteProtoJsonE assembled false with
      | .error err => pure (.error err)
      | .ok preJson =>
          match ← resolveJsonImportsIO root curDir [] preJson "refute-suite" with
          | .error err => pure (.error err)
          | .ok resolvedJson => pure (finalizeSuiteResolvedJsonE resolvedJson)

/-! ## 5. Declarative Suite Introspection (`--inspect-suite`) -/

private def suiteTargetKindLabel : SuiteTargetKind → String
  | .quintItf => "quint-itf"
  | .nativeTest => "native-test"

private def noisePolicyLabel : NoisePolicy → String
  | .strict => "strict"
  | .quarantineExploratory => "quarantine-exploratory"

private def goalModeLabel : AdversarialGoalMode → String
  | .reach => "reach"
  | .refute => "refute"

private def profileToInspectJson (p : RefutationProfile) : Lean.Json :=
  Lean.Json.mkObj
    [ ("name", Lean.Json.str p.name)
    , ("mutantsPerFile", Lean.Json.num p.mutantsPerFile)
    , ("blockingMutantsPerFile", Lean.Json.num p.blockingMutantsPerFile)
    , ("traceScalePct", Lean.Json.num p.traceScalePct)
    , ("goalSampleScalePct", Lean.Json.num p.goalSampleScalePct)
    , ("goalStepScalePct", Lean.Json.num p.goalStepScalePct)
    , ("quintSimSamples", Lean.Json.num p.quintSimSamples)
    , ("quintMutantSamples", Lean.Json.num p.quintMutantSamples)
    , ("includeExploratory", Lean.Json.bool p.includeExploratory)
    , ("noisePolicy", Lean.Json.str (noisePolicyLabel p.noisePolicy))
    ]

private def entryToInspectJson (effProf : RefutationProfile) (e : RefuteSuiteEntry) : Lean.Json :=
  let goalsJson :=
    e.adversarialGoals.map fun g =>
      let base :=
        [ ("name", Lean.Json.str g.name)
        , ("mode", Lean.Json.str (goalModeLabel g.mode))
        , ("maxSamples", Lean.Json.num g.maxSamples)
        , ("maxSteps", Lean.Json.num g.maxSteps)
        ]
      let withStep :=
        match g.step with
        | some st => base ++ [("step", Lean.Json.str st)]
        | none => base
      Lean.Json.mkObj withStep
  let replaysJson :=
    e.attackReplays.map fun r =>
      Lean.Json.mkObj
        [ ("name", Lean.Json.str r.name)
        , ("traceFile", Lean.Json.str r.traceFile)
        , ("expectRejected", Lean.Json.bool r.expectRejected)
        ]
  Lean.Json.mkObj
    [ ("name", Lean.Json.str e.name)
    , ("kind", Lean.Json.str (suiteTargetKindLabel e.kind))
    , ("domains", Lean.Json.arr (e.domains.map Lean.Json.str).toArray)
    , ("effectiveProfile", Lean.Json.str effProf.name)
    , ("effectiveMutantsPerFile", Lean.Json.num effProf.mutantsPerFile)
    , ("effectiveNoisePolicy", Lean.Json.str (noisePolicyLabel effProf.noisePolicy))
    , ("spec", Lean.Json.str e.specPath)
    , ("main", Lean.Json.str e.mainMod)
    , ("sources", Lean.Json.arr (e.sourceFiles.map Lean.Json.str).toArray)
    , ("implCmd", Lean.Json.str e.implCmd)
    , ("implArgs", Lean.Json.arr (e.implArgs.map Lean.Json.str).toArray)
    , ("oracleFile", Lean.Json.str e.oracleRelPath)
    , ("hasFaultCheck", Lean.Json.bool (!e.faultAnchor.isEmpty))
    , ("adversarialGoals", Lean.Json.arr goalsJson.toArray)
    , ("attackReplays", Lean.Json.arr replaysJson.toArray)
    ]

private def countDomainsJson (entries : List RefuteSuiteEntry) : Lean.Json :=
  let allDoms := entries.flatMap RefuteSuiteEntry.domains
  let unique := allDoms.foldl (fun acc d => if acc.contains d then acc else acc ++ [d]) []
  let sorted := unique.mergeSort (fun a b => a <= b)
  Lean.Json.mkObj <| sorted.map fun d =>
    (d, Lean.Json.num (entries.filter (fun e => e.domains.contains d)).length)

/-- Pure, language-agnostic materialized suite inspection projection for AI agents
and tooling: resolves per-target effective `RefutationProfile` (honoring
`domainProfiles`, target-level `profile`, and POO `targetOverrides`), validates
declarative `select` + CLI `--target`/`--domain` filters fail-closed, and emits
a compact structured `Lean.Json` summary without executing any Quint or mutation jobs. -/
def inspectRefuteSuiteJsonE (manifest : RefuteSuiteManifest)
    (profileName? : Option String := none) (targetFilters : List String := [])
    (domainFilters : List String := []) :
    Except String Lean.Json := do
  let defaultProf ← resolveRefutationProfile manifest.profiles manifest.defaultProfile
  let cliOverride? ←
    match profileName? with
    | none => pure none
    | some pName => some <$> resolveRefutationProfile manifest.profiles pName
  let profile := cliOverride?.getD defaultProf
  let effTargets := if targetFilters.isEmpty then manifest.select.targets else targetFilters
  let effDomains := if domainFilters.isEmpty then manifest.select.domains else domainFilters
  let byName ← selectTargetsByNames RefuteSuiteEntry.name effTargets manifest.entries
  let selected ← selectTargetsByDomains RefuteSuiteEntry.domains effDomains byName
  let totalSources : Nat := selected.foldl (fun acc e => acc + e.sourceFiles.length) 0
  let totalGoals : Nat := selected.foldl (fun acc e => acc + e.adversarialGoals.length) 0
  let totalReplays : Nat := selected.foldl (fun acc e => acc + e.attackReplays.length) 0
  let availableProfiles :=
    (builtinRefutationProfiles.map RefutationProfile.name) ++
    (manifest.profiles.map RefutationProfile.name).filter
      (fun n => !(builtinRefutationProfiles.map RefutationProfile.name).contains n)
  let domProfsJson := Lean.Json.mkObj <| manifest.domainProfiles.map fun (d, p) =>
    (d, Lean.Json.str p.name)
  let targetsJson := selected.map fun e =>
    let effP := resolveTargetEffectiveProfile defaultProf manifest.domainProfiles e.domains e.profile? cliOverride?
    entryToInspectJson effP e
  pure <| Lean.Json.mkObj
    [ ("schema", Lean.Json.str "lean-poo.suite-inspect.v1")
    , ("defaultProfile", Lean.Json.str manifest.defaultProfile)
    , ("availableProfiles", Lean.Json.arr (availableProfiles.map Lean.Json.str).toArray)
    , ("domainProfiles", domProfsJson)
    , ("effectiveProfile", profileToInspectJson profile)
    , ("filtered", Lean.Json.bool (!effTargets.isEmpty || !effDomains.isEmpty))
    , ("totalManifestTargets", Lean.Json.num manifest.entries.length)
    , ("selectedTargets", Lean.Json.num selected.length)
    , ("domainCounts", countDomainsJson selected)
    , ("totalSources", Lean.Json.num totalSources)
    , ("totalAdversarialGoals", Lean.Json.num totalGoals)
    , ("totalAttackReplays", Lean.Json.num totalReplays)
    , ("requirePremises", Lean.Json.bool manifest.requirePremises)
    , ("premiseRulesCount", Lean.Json.num manifest.premiseRules.length)
    , ("premiseRules", Lean.Json.arr (manifest.premiseRules.map (fun r => Lean.Json.str r.name)).toArray)
    , ("targets", Lean.Json.arr targetsJson.toArray)
    ]

/-- Fail-closed profile resolution on suite inspection: any unknown profile error
propagates unchanged. -/
theorem inspectRefuteSuiteJsonE_rejects_unknown_profile (manifest : RefuteSuiteManifest)
    (pName : String) (filters : List String) (defP : RefutationProfile) (err : String)
    (hDef : resolveRefutationProfile manifest.profiles manifest.defaultProfile = .ok defP)
    (hErr : resolveRefutationProfile manifest.profiles pName = .error err) :
    inspectRefuteSuiteJsonE manifest (some pName) filters = .error err := by
  unfold inspectRefuteSuiteJsonE
  simp only [hDef, hErr, bind, Except.bind, Functor.map, Except.map]

/-- Fail-closed target filtering on suite inspection: any unknown target filter
is rejected with `.isOk = false`. -/
theorem inspectRefuteSuiteJsonE_rejects_unknown_target (manifest : RefuteSuiteManifest)
    (pName : Option String) (filters : List String) (defP p : RefutationProfile) (f : String)
    (hDef : resolveRefutationProfile manifest.profiles manifest.defaultProfile = .ok defP)
    (hProf : resolveRefutationProfile manifest.profiles (pName.getD manifest.defaultProfile) = .ok p)
    (hF : f ∈ filters)
    (hNotKnown : (manifest.entries.map RefuteSuiteEntry.name).contains f = false) :
    (inspectRefuteSuiteJsonE manifest pName filters).isOk = false := by
  have hNe : filters.isEmpty = false := by
    cases filters with | nil => cases hF | cons _ _ => rfl
  have hSel : (selectTargetsByNames RefuteSuiteEntry.name filters manifest.entries).isOk = false :=
    selectTargetsByNames_rejects_unknown RefuteSuiteEntry.name filters manifest.entries f hF hNotKnown
  unfold inspectRefuteSuiteJsonE
  cases pName with
  | none =>
      simp only [hDef, hNe, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      cases h : selectTargetsByNames RefuteSuiteEntry.name filters manifest.entries with
      | ok _ => rw [h] at hSel; cases hSel
      | error _ => rfl
  | some nm =>
      simp only [Option.getD_some] at hProf
      simp only [hDef, hProf, hNe, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
      cases h : selectTargetsByNames RefuteSuiteEntry.name filters manifest.entries with
      | ok _ => rw [h] at hSel; cases hSel
      | error _ => rfl

/-- Fail-closed domain filtering on suite inspection: any unknown domain filter
is rejected with `.isOk = false`. -/
theorem inspectRefuteSuiteJsonE_rejects_unknown_domain (manifest : RefuteSuiteManifest)
    (pName : Option String) (doms : List String) (defP p : RefutationProfile) (d : String)
    (hDef : resolveRefutationProfile manifest.profiles manifest.defaultProfile = .ok defP)
    (hProf : resolveRefutationProfile manifest.profiles (pName.getD manifest.defaultProfile) = .ok p)
    (hD : d ∈ doms)
    (hNotKnown : (manifest.entries.flatMap RefuteSuiteEntry.domains).contains d = false) :
    (inspectRefuteSuiteJsonE manifest pName [] doms).isOk = false := by
  have hDNe : doms.isEmpty = false := by
    cases doms with | nil => cases hD | cons _ _ => rfl
  have hSubDomainReject : ∀ byName,
      selectTargetsByNames RefuteSuiteEntry.name manifest.select.targets manifest.entries = .ok byName →
      (selectTargetsByDomains RefuteSuiteEntry.domains doms byName).isOk = false := by
    intro byName hBy
    apply selectTargetsByDomains_rejects_unknown RefuteSuiteEntry.domains doms byName d hD
    cases hC : (byName.flatMap RefuteSuiteEntry.domains).contains d with
    | false => rfl
    | true =>
        have hMemFlat : d ∈ byName.flatMap RefuteSuiteEntry.domains := List.contains_iff_mem.mp hC
        rcases List.mem_flatMap.mp hMemFlat with ⟨e, heBy, hdE⟩
        have heAll : e ∈ manifest.entries :=
          selectTargetsByNames_subset RefuteSuiteEntry.name manifest.select.targets manifest.entries byName hBy e heBy
        have hMemAll : d ∈ manifest.entries.flatMap RefuteSuiteEntry.domains :=
          List.mem_flatMap.mpr ⟨e, heAll, hdE⟩
        have hTrue : (manifest.entries.flatMap RefuteSuiteEntry.domains).contains d = true :=
          List.contains_iff_mem.mpr hMemAll
        rw [hNotKnown] at hTrue
        cases hTrue
  unfold inspectRefuteSuiteJsonE
  cases pName with
  | none =>
      simp only [hDef, List.isEmpty_nil, ↓reduceIte, hDNe, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
      cases hBy : selectTargetsByNames RefuteSuiteEntry.name manifest.select.targets manifest.entries with
      | error _ => rfl
      | ok byName =>
          have hDom := hSubDomainReject byName hBy
          cases hSelD : selectTargetsByDomains RefuteSuiteEntry.domains doms byName with
          | ok _ => rw [hSelD] at hDom; cases hDom
          | error _ => simp [hSelD]; rfl
  | some nm =>
      simp only [Option.getD_some] at hProf
      simp only [hDef, hProf, List.isEmpty_nil, ↓reduceIte, hDNe, Bool.false_eq_true, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
      cases hBy : selectTargetsByNames RefuteSuiteEntry.name manifest.select.targets manifest.entries with
      | error _ => rfl
      | ok byName =>
          have hDom := hSubDomainReject byName hBy
          cases hSelD : selectTargetsByDomains RefuteSuiteEntry.domains doms byName with
          | ok _ => rw [hSelD] at hDom; cases hDom
          | error _ => simp [hSelD]; rfl

/-- CLI entrypoint for `--inspect-suite <manifest.json> [--root <dir>] [--profile <name>] [--target <name>...] [--domain <name>...]`.
Materializes the modular POO prototype suite and prints structured JSON to stdout. -/
def runInspectSuiteCli (args : List String) : IO UInt32 := do
  let rec parse (manifestPath : String) (rootDir : System.FilePath)
      (profileName? : Option String) (targetFilters domainFilters : List String) :
      List String → IO (String × System.FilePath × Option String × List String × List String)
    | [] => pure (manifestPath, rootDir, profileName?, targetFilters.reverse, domainFilters.reverse)
    | "--inspect-suite" :: v :: rest => parse v rootDir profileName? targetFilters domainFilters rest
    | "--root" :: v :: rest => parse manifestPath (System.FilePath.mk v) profileName? targetFilters domainFilters rest
    | "--profile" :: v :: rest => parse manifestPath rootDir (some v) targetFilters domainFilters rest
    | "--target" :: v :: rest => parse manifestPath rootDir profileName? (v :: targetFilters) domainFilters rest
    | "--domain" :: v :: rest => parse manifestPath rootDir profileName? targetFilters (v :: domainFilters) rest
    | other :: _ => throw (IO.userError s!"Unknown inspect-suite CLI flag: {other}")
  let (manifestPath, rootDir, profileName?, targetFilters, domainFilters) ←
    parse "" (System.FilePath.mk ".") none [] [] args
  if manifestPath.isEmpty then
    IO.eprintln "Usage: leanpoo-verify --inspect-suite <manifest.json> [--root <dir>] [--profile <name>] [--target <name>...] [--domain <name>...]"
    return 2
  match ← loadRefuteSuiteManifestProtoIO rootDir manifestPath with
  | .error err =>
      IO.eprintln s!"[INSPECT-SUITE-ERROR] {err}"
      return 2
  | .ok manifest =>
      match inspectRefuteSuiteJsonE manifest profileName? targetFilters domainFilters with
      | .error err =>
          IO.eprintln s!"[INSPECT-SUITE-ERROR] {err}"
          return 2
      | .ok j =>
          IO.println (j.pretty 2)
          return 0

end LeanPoo.Verification
