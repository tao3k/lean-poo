import LeanPoo.Prototype.Compose
import LeanPoo.Verification.Manifest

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

private def jsonObjEntries (j : Lean.Json) : List (String × Lean.Json) :=
  match j with
  | .obj m => m.toList
  | _ => []

private def jsonLookup? (kvs : List (String × Lean.Json)) (k : String) : Option Lean.Json :=
  match kvs.find? fun kv => kv.1 == k with
  | some (_, v) => some v
  | none => none

private def jsonSetKey (kvs : List (String × Lean.Json)) (k : String) (v : Lean.Json) :
    List (String × Lean.Json) :=
  let rec go : List (String × Lean.Json) → List (String × Lean.Json)
    | [] => [(k, v)]
    | (k', v') :: rest =>
        if k' == k then (k, v) :: rest else (k', v') :: go rest
  go kvs

private def jsonDropKey (j : Lean.Json) (key : String) : Lean.Json :=
  match j with
  | .obj m => Lean.Json.mkObj (m.toList.filter fun kv => kv.1 != key)
  | other => other

private def stripTrailingPlus? (k : String) : Option String :=
  if k.endsWith "+" && k.length > 1 then
    some (String.ofList k.toList.dropLast)
  else
    none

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
def parseExtendsListE (obj : Lean.Json) (ctx : String) : Except String (List String) :=
  match obj.getObjVal? "extends" with
  | .error _ => pure []
  | .ok (.str s) =>
      let t := s.trimAscii.toString
      if t.isEmpty then throw s!"{ctx}: 'extends' must be non-empty" else pure [t]
  | .ok (.arr xs) => do
      let mut out : List String := []
      for x in xs do
        match x with
        | .str s =>
            let t := s.trimAscii.toString
            if t.isEmpty then throw s!"{ctx}: 'extends' entries must be non-empty"
            out := out ++ [t]
        | _ => throw s!"{ctx}: 'extends' array must contain JSON strings"
      pure out
  | .ok _ => throw s!"{ctx}: 'extends' must be a JSON string or array of strings"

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

/-- Materialize all POO prototype features (`profiles` inheritance,
`targetTemplates` inheritance, target `extends` + `${self.<slot>}`) on an
already-composed suite JSON object, then decode via `parseRefuteSuiteManifestJsonE`. -/
def materializeSuiteProtoJsonE (root : Lean.Json) : Except String RefuteSuiteManifest := do
  -- 1. Resolve `"profiles"` with built-in POO base prototypes (`conservative`/`balanced`/`aggressive`)
  let resolvedProfilesObj? ←
    match root.getObjVal? "profiles" with
    | .error _ => pure none
    | .ok (.obj kvs) =>
        let resolved ← resolveProtoMapE builtinProfileProtosJson kvs.toList "refute-suite.profiles"
        pure (some (Lean.Json.mkObj resolved))
    | .ok _ => throw "refute-suite: field 'profiles' must be a JSON object"
  -- 2. Resolve `"targetTemplates"` prototype hierarchy
  let templates ←
    match root.getObjVal? "targetTemplates" with
    | .error _ => pure []
    | .ok (.obj kvs) => resolveProtoMapE [] kvs.toList "refute-suite.targetTemplates"
    | .ok _ => throw "refute-suite: field 'targetTemplates' must be a JSON object"
  -- 3. Expand every target against `templates` + `${self.<slot>}`
  let rawTargets ←
    match root.getObjVal? "targets" with
    | .ok (.arr arr) => pure arr.toList
    | .ok _ => throw "refute-suite: field 'targets' must be a JSON array"
    | .error _ => throw "refute-suite: missing required field 'targets' (or 'includes')"
  let mut expandedTargets : List Lean.Json := []
  let mut idx : Nat := 0
  for t in rawTargets do
    let et ← expandTargetProtoE templates t s!"targets[{idx}]"
    expandedTargets := expandedTargets ++ [et]
    idx := idx + 1
  let mut finalEntries :=
    (jsonObjEntries root).filter fun kv =>
      kv.1 != "includes" && kv.1 != "extends" && kv.1 != "targetTemplates" && kv.1 != "targets"
  if let some profObj := resolvedProfilesObj? then
    finalEntries := jsonSetKey finalEntries "profiles" profObj
  finalEntries := jsonSetKey finalEntries "targets" (.arr expandedTargets.toArray)
  parseRefuteSuiteManifestJsonE (Lean.Json.mkObj finalEntries)

/-- Pure string entrypoint parsing a POO prototype verification manifest. -/
def parseRefuteSuiteManifestProtoE (content : String) : Except String RefuteSuiteManifest := do
  let root ← (Lean.Json.parse content).mapError fun e => s!"refute-suite JSON parse error: {e}"
  materializeSuiteProtoJsonE root

/-! ## 4. Modular Multi-File & Directory Fragment Loader (`includes` + `extends`) -/

private def resolveProtoPath (root currentDir : System.FilePath) (spec : String) :
    System.FilePath :=
  if spec.startsWith "/" then
    System.FilePath.mk spec
  else if spec.startsWith "./" || spec.startsWith "../" then
    currentDir / System.FilePath.mk spec
  else
    root / System.FilePath.mk spec

private partial def collectJsonFilesSorted (dir : System.FilePath) (skipPath : String) :
    IO (List System.FilePath) := do
  let entries ← dir.readDir
  let sorted := entries.toList.mergeSort fun a b => a.fileName <= b.fileName
  let mut out : List System.FilePath := []
  for entry in sorted do
    if entry.fileName.startsWith "." then
      continue
    let p := entry.path
    if ← p.isDir then
      let sub ← collectJsonFilesSorted p skipPath
      out := out ++ sub
    else if entry.fileName.endsWith ".json" && p.toString != skipPath then
      out := out ++ [p]
  pure out

private def isSingleTargetFragment (j : Lean.Json) : Bool :=
  match j.getObjVal? "name", j.getObjVal? "targets", j.getObjVal? "includes" with
  | .ok (.str _), .error _, .error _ => true
  | _, _, _ => false

private def extractIncludesListE (j : Lean.Json) (ctx : String) : Except String (List String) :=
  match j.getObjVal? "includes" with
  | .error _ => pure []
  | .ok (.arr xs) => do
      let mut out : List String := []
      for x in xs do
        match x with
        | .str s =>
            let t := s.trimAscii.toString
            if t.isEmpty then throw s!"{ctx}: 'includes' entries must be non-empty"
            out := out ++ [t]
        | _ => throw s!"{ctx}: 'includes' must be an array of JSON strings"
      pure out
  | .ok _ => throw s!"{ctx}: field 'includes' must be a JSON array"

private def mergeSharedSuiteSlots (base frag : Lean.Json) : Lean.Json :=
  let sharedKeys := ["defaultProfile", "profiles", "targetTemplates", "overlayAdapters", "commandAdapters"]
  let fragShared := Lean.Json.mkObj ((jsonObjEntries frag).filter fun kv => sharedKeys.contains kv.1)
  jsonDeepMerge base fragShared

private partial def loadSuiteFragmentRec (root : System.FilePath) (filePath : System.FilePath)
    (visiting : List String) : IO (Except String (Lean.Json × List Lean.Json)) := do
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
    return .ok (Lean.Json.mkObj [], [raw])
  let curDir := filePath.parent.getD root
  let nextVisiting := key :: visiting
  -- 1. Resolve file-level `"extends"` (parent manifest files composed before this file)
  let extPaths ←
    match parseExtendsListE raw key with
    | .ok xs => pure xs
    | .error err => return .error err
  let mut composedShared := Lean.Json.mkObj []
  let mut collectedTargets : List Lean.Json := []
  for ep in extPaths do
    let parentFp := resolveProtoPath root curDir ep
    match ← loadSuiteFragmentRec root parentFp nextVisiting with
    | .error err => return .error err
    | .ok (pShared, pTargets) =>
        composedShared := mergeSharedSuiteSlots composedShared pShared
        collectedTargets := collectedTargets ++ pTargets
  -- 2. Apply this file's own shared slots (child overrides parent via POO deep-merge)
  composedShared := mergeSharedSuiteSlots composedShared raw
  -- 3. Collect inline `"targets"` if present
  match raw.getObjVal? "targets" with
  | .ok (.arr arr) => collectedTargets := collectedTargets ++ arr.toList
  | .ok _ => return .error s!"{key}: field 'targets' must be a JSON array"
  | .error _ => pure ()
  -- 4. Recursively resolve `"includes"` (files or directories sorted lexicographically)
  let incPaths ←
    match extractIncludesListE raw key with
    | .ok xs => pure xs
    | .error err => return .error err
  for ip in incPaths do
    let incFp := resolveProtoPath root curDir ip
    if !(← incFp.pathExists) then
      return .error s!"{key}: included path not found: '{ip}' ({incFp})"
    let files ←
      if ← incFp.isDir then
        collectJsonFilesSorted incFp key
      else
        pure [incFp]
    for f in files do
      match ← loadSuiteFragmentRec root f nextVisiting with
      | .error err => return .error err
      | .ok (fShared, fTargets) =>
          composedShared := mergeSharedSuiteSlots composedShared fShared
          collectedTargets := collectedTargets ++ fTargets
  pure (.ok (composedShared, collectedTargets))

/-- Load and materialize a modular POO prototype verification manifest from disk
(`includes`, directory scanning, file-level `extends`, `profiles` inheritance,
`targetTemplates`, target `extends`, and `${self.<slot>}` late binding). -/
def loadRefuteSuiteManifestProtoIO (root : System.FilePath) (manifestPath : String) :
    IO (Except String RefuteSuiteManifest) := do
  let fp :=
    let p := System.FilePath.mk manifestPath
    if p.isAbsolute then p else root / p
  match ← loadSuiteFragmentRec root fp [] with
  | .error err => pure (.error err)
  | .ok (sharedObj, allTargets) =>
      let combined := Lean.Json.mkObj
        (jsonSetKey (jsonObjEntries sharedObj) "targets" (.arr allTargets.toArray))
      pure (materializeSuiteProtoJsonE combined)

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

private def entryToInspectJson (e : RefuteSuiteEntry) : Lean.Json :=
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
and tooling: resolves the effective `RefutationProfile`, validates `--target` and
`--domain` filters fail-closed, and emits a compact structured `Lean.Json` summary
without executing any Quint or mutation jobs. -/
def inspectRefuteSuiteJsonE (manifest : RefuteSuiteManifest)
    (profileName? : Option String := none) (targetFilters : List String := [])
    (domainFilters : List String := []) :
    Except String Lean.Json := do
  let effProfileName := profileName?.getD manifest.defaultProfile
  let profile ← resolveRefutationProfile manifest.profiles effProfileName
  let byName ← selectTargetsByNames RefuteSuiteEntry.name targetFilters manifest.entries
  let selected ← selectTargetsByDomains RefuteSuiteEntry.domains domainFilters byName
  let totalSources : Nat := selected.foldl (fun acc e => acc + e.sourceFiles.length) 0
  let totalGoals : Nat := selected.foldl (fun acc e => acc + e.adversarialGoals.length) 0
  let totalReplays : Nat := selected.foldl (fun acc e => acc + e.attackReplays.length) 0
  let availableProfiles :=
    (builtinRefutationProfiles.map RefutationProfile.name) ++
    (manifest.profiles.map RefutationProfile.name).filter
      (fun n => !(builtinRefutationProfiles.map RefutationProfile.name).contains n)
  pure <| Lean.Json.mkObj
    [ ("schema", Lean.Json.str "lean-poo.suite-inspect.v1")
    , ("defaultProfile", Lean.Json.str manifest.defaultProfile)
    , ("availableProfiles", Lean.Json.arr (availableProfiles.map Lean.Json.str).toArray)
    , ("effectiveProfile", profileToInspectJson profile)
    , ("filtered", Lean.Json.bool (!targetFilters.isEmpty || !domainFilters.isEmpty))
    , ("totalManifestTargets", Lean.Json.num manifest.entries.length)
    , ("selectedTargets", Lean.Json.num selected.length)
    , ("domainCounts", countDomainsJson selected)
    , ("totalSources", Lean.Json.num totalSources)
    , ("totalAdversarialGoals", Lean.Json.num totalGoals)
    , ("totalAttackReplays", Lean.Json.num totalReplays)
    , ("targets", Lean.Json.arr (selected.map entryToInspectJson).toArray)
    ]

/-- Fail-closed profile resolution on suite inspection: any unknown profile error
propagates unchanged. -/
theorem inspectRefuteSuiteJsonE_rejects_unknown_profile (manifest : RefuteSuiteManifest)
    (pName : String) (filters : List String) (err : String)
    (hErr : resolveRefutationProfile manifest.profiles pName = .error err) :
    inspectRefuteSuiteJsonE manifest (some pName) filters = .error err := by
  unfold inspectRefuteSuiteJsonE
  simp only [Option.getD_some, bind, Except.bind, hErr]

/-- Fail-closed target filtering on suite inspection: any unknown target filter
is rejected with `.isOk = false`. -/
theorem inspectRefuteSuiteJsonE_rejects_unknown_target (manifest : RefuteSuiteManifest)
    (pName : Option String) (filters : List String) (p : RefutationProfile) (f : String)
    (hProf : resolveRefutationProfile manifest.profiles (pName.getD manifest.defaultProfile) = .ok p)
    (hF : f ∈ filters)
    (hNotKnown : (manifest.entries.map RefuteSuiteEntry.name).contains f = false) :
    (inspectRefuteSuiteJsonE manifest pName filters).isOk = false := by
  have hSel : (selectTargetsByNames RefuteSuiteEntry.name filters manifest.entries).isOk = false :=
    selectTargetsByNames_rejects_unknown RefuteSuiteEntry.name filters manifest.entries f hF hNotKnown
  unfold inspectRefuteSuiteJsonE
  simp only [bind, Except.bind, hProf]
  cases h : selectTargetsByNames RefuteSuiteEntry.name filters manifest.entries with
  | ok _ => rw [h] at hSel; cases hSel
  | error _ => rfl

/-- Fail-closed domain filtering on suite inspection: any unknown domain filter
is rejected with `.isOk = false`. -/
theorem inspectRefuteSuiteJsonE_rejects_unknown_domain (manifest : RefuteSuiteManifest)
    (pName : Option String) (doms : List String) (p : RefutationProfile) (d : String)
    (hProf : resolveRefutationProfile manifest.profiles (pName.getD manifest.defaultProfile) = .ok p)
    (hD : d ∈ doms)
    (hNotKnown : (manifest.entries.flatMap RefuteSuiteEntry.domains).contains d = false) :
    (inspectRefuteSuiteJsonE manifest pName [] doms).isOk = false := by
  have hSel : (selectTargetsByDomains RefuteSuiteEntry.domains doms manifest.entries).isOk = false :=
    selectTargetsByDomains_rejects_unknown RefuteSuiteEntry.domains doms manifest.entries d hD hNotKnown
  unfold inspectRefuteSuiteJsonE
  simp only [bind, Except.bind, hProf, selectTargetsByNames_empty]
  cases h : selectTargetsByDomains RefuteSuiteEntry.domains doms manifest.entries with
  | ok _ => rw [h] at hSel; cases hSel
  | error _ => rfl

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
