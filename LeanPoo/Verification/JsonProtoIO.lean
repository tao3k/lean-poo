import LeanPoo.Verification.JsonProto

/-!
  Universal POO Prototype JSON Disk Loader & Cross-File `$import` Engine
  (`LeanPoo.Verification.JsonProtoIO`).

  Extends the pure `LeanPoo.Verification.JsonProto` engine to load ANY JSON
  document (code-binding domain manifests, verification suites, premise
  registries, or AI-agent overlays) through one unified, non-bypassable
  prototype contract:
  - File-level `"extends"` (single parent or array) composed under C4
    `$sealed` / `$appendOnly` / `$min` / `$required` and `${super.<path>}`
  - File-level `"includes"` (files or recursively sorted directories)
  - Cross-file structured `{"$import": "path/to/doc.json#dotted.path", ...}`
    where imported files are THEMSELVES loaded and C4-validated through
    `loadProtoJsonFileIO` (with cycle detection)
  - Finalization via `finalizeProtoInstanceE` (`${self.<path>}`, `$ref`,
    `$each`, `$required` validation, meta-key stripping).
-/

namespace LeanPoo.Verification

/-! ## 1. Pure Cross-File `$import` Specification & Projection -/

/-- Parsed specification of a declarative cross-file POO import node:
`{"$import": "path/to/doc.json#dotted.path", "prefix": "...", "suffix": "...",
  "append": [...], "dedup": true}`. -/
structure JsonImportSpec where
  filePath : String
  dottedPath? : Option String := none
  prefixStr : String := ""
  suffixStr : String := ""
  appendItems : List Lean.Json := []
  dedup : Bool := false

/-- Recognize and parse a `{"$import": ...}` JSON object. Returns `none` for
ordinary JSON values/objects that do not carry `"$import"`, or `some (Except ...)`
failing closed on malformed import specifications. -/
def parseJsonImportSpec? (j : Lean.Json) (ctx : String) :
    Option (Except String JsonImportSpec) :=
  match j with
  | .obj m =>
      match jLookup? m.toList "$import" with
      | none => none
      | some (.str rawSpec) =>
          some <| do
            let trimmed := rawSpec.trimAscii.toString
            if trimmed.isEmpty then
              throw s!"{ctx}: '$import' path must be non-empty"
            let (filePath, dottedPath?) ←
              match trimmed.splitOn "#" with
              | [fp] => pure (fp.trimAscii.toString, none)
              | [fp, dp] =>
                  let fpT := fp.trimAscii.toString
                  let dpT := dp.trimAscii.toString
                  if fpT.isEmpty || dpT.isEmpty then
                    throw s!"{ctx}: invalid '$import' reference '{trimmed}'"
                  pure (fpT, some dpT)
              | _ => throw s!"{ctx}: '$import' may contain at most one '#' fragment: '{trimmed}'"
            let pfx ←
              match jLookup? m.toList "prefix" with
              | none => pure ""
              | some (.str s) => pure s
              | some _ => throw s!"{ctx}: '$import' 'prefix' must be a JSON string"
            let sfx ←
              match jLookup? m.toList "suffix" with
              | none => pure ""
              | some (.str s) => pure s
              | some _ => throw s!"{ctx}: '$import' 'suffix' must be a JSON string"
            let app ←
              match jLookup? m.toList "append" with
              | none => pure []
              | some (.arr xs) => pure xs.toList
              | some _ => throw s!"{ctx}: '$import' 'append' must be a JSON array"
            let dedup ←
              match jLookup? m.toList "dedup" with
              | none => pure false
              | some (.bool b) => pure b
              | some _ => throw s!"{ctx}: '$import' 'dedup' must be a JSON boolean"
            pure { filePath := filePath, dottedPath? := dottedPath?,
                   prefixStr := pfx, suffixStr := sfx,
                   appendItems := app, dedup := dedup }
      | some _ => some (.error s!"{ctx}: '$import' must be a JSON string")
  | _ => none

private def dedupJsonList (xs : List Lean.Json) : List Lean.Json :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Apply a parsed `JsonImportSpec` projection (`#dotted.path`, `prefix`/`suffix`,
`append`, `dedup`) to an already-loaded JSON document. Fails closed on missing
fragment paths or type mismatches. -/
def applyJsonImportProjectionE (spec : JsonImportSpec) (importedDoc : Lean.Json)
    (ctx : String) : Except String Lean.Json :=
  let selectedE : Except String Lean.Json :=
    match spec.dottedPath? with
    | none => .ok importedDoc
    | some dp =>
        match jGetDottedPath? importedDoc dp with
        | some v => .ok v
        | none => .error s!"{ctx}: imported path '{spec.filePath}#{dp}' not found"
  match selectedE with
  | .error err => .error err
  | .ok selected =>
      let transformedE : Except String Lean.Json :=
        if spec.prefixStr.isEmpty && spec.suffixStr.isEmpty then
          .ok selected
        else
          match selected with
          | .str s => .ok (.str (spec.prefixStr ++ s ++ spec.suffixStr))
          | .arr xs => do
              let mapped ← xs.toList.mapM fun el =>
                match el with
                | .str s => pure (.str (spec.prefixStr ++ s ++ spec.suffixStr))
                | _ => throw s!"{ctx}: '$import' prefix/suffix requires string array elements"
              pure (.arr mapped.toArray)
          | _ => .error s!"{ctx}: '$import' prefix/suffix requires a string or string array"
      match transformedE with
      | .error err => .error err
      | .ok transformed =>
          let combinedE : Except String Lean.Json :=
            if spec.appendItems.isEmpty then
              .ok transformed
            else
              match transformed with
              | .arr xs => .ok (.arr (xs.toList ++ spec.appendItems).toArray)
              | _ => .error s!"{ctx}: '$import' 'append' requires an imported JSON array"
          match combinedE with
          | .error err => .error err
          | .ok combined =>
              if spec.dedup then
                match combined with
                | .arr xs => .ok (.arr (dedupJsonList xs.toList).toArray)
                | other => .ok other
              else
                .ok combined

/-- Cross-File `$import` Fail-Closed Theorem: importing a `#dotted.path` that
does not exist in the target document ALWAYS fails closed. -/
theorem applyJsonImportProjectionE_rejects_missing_path (spec : JsonImportSpec)
    (doc : Lean.Json) (ctx dp : String)
    (hPath : spec.dottedPath? = some dp)
    (hMiss : jGetDottedPath? doc dp = none) :
    (applyJsonImportProjectionE spec doc ctx).isOk = false := by
  unfold applyJsonImportProjectionE
  simp [hPath, hMiss, Except.isOk, Except.toBool]

/-- Cross-File `$import` Prefix Preservation Theorem: importing a string slot
with `prefix`/`suffix` and empty `append` returns the exact prefixed string. -/
theorem applyJsonImportProjectionE_preserves_prefix_str (spec : JsonImportSpec)
    (doc : Lean.Json) (ctx dp val : String)
    (hPath : spec.dottedPath? = some dp)
    (hFound : jGetDottedPath? doc dp = some (.str val))
    (hApp : spec.appendItems = [])
    (hNoDedup : spec.dedup = false) :
    applyJsonImportProjectionE spec doc ctx =
      .ok (.str (spec.prefixStr ++ val ++ spec.suffixStr)) := by
  unfold applyJsonImportProjectionE
  by_cases hEmp : (spec.prefixStr.isEmpty && spec.suffixStr.isEmpty) = true
  · have hP : spec.prefixStr = "" :=
      String.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp hEmp).1
    have hS : spec.suffixStr = "" :=
      String.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp hEmp).2
    simp [hPath, hFound, hApp, hNoDedup, hP, hS]
  · simp [hPath, hFound, hApp, hNoDedup, hEmp]

/-! ## 2. Disk Loader, Recursive `$import`, and C4-Checked Overlay Engine -/

/-- Resolve a relative (`./`, `../`), absolute (`/`), or root-relative path
against `root` and the current fragment's directory `currentDir`. -/
def resolveProtoFilePath (root currentDir : System.FilePath) (spec : String) :
    System.FilePath :=
  if spec.startsWith "/" then
    System.FilePath.mk spec
  else if spec.startsWith "./" || spec.startsWith "../" then
    currentDir / System.FilePath.mk spec
  else
    root / System.FilePath.mk spec

/-- Recursively collect all `*.json` files under `dir` in deterministic
lexicographical order (skipping hidden dot-entries and `skipPath`). -/
partial def collectProtoJsonFilesSorted (dir : System.FilePath) (skipPath : String) :
    IO (List System.FilePath) := do
  let entries ← dir.readDir
  let sorted := entries.toList.mergeSort fun a b => a.fileName <= b.fileName
  let mut out : List System.FilePath := []
  for entry in sorted do
    if entry.fileName.startsWith "." then
      continue
    let p := entry.path
    if ← p.isDir then
      let sub ← collectProtoJsonFilesSorted p skipPath
      out := out ++ sub
    else if entry.fileName.endsWith ".json" && p.toString != skipPath then
      out := out ++ [p]
  pure out

/-- Parse an optional `"includes"` string array from a JSON fragment. -/
def extractProtoIncludesE (j : Lean.Json) (ctx : String) : Except String (List String) :=
  match j.getObjVal? "includes" with
  | .error _ => .ok []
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
  | .ok _ => .error s!"{ctx}: field 'includes' must be a JSON array"

private def canonicalKeyIO (fp : System.FilePath) : IO String := do
  let p ← try IO.FS.realPath fp catch _ => pure fp
  pure p.toString

mutual

/-- Walk a JSON tree and resolve every `{"$import": "path/to/file.json#dotted.path", ...}`
node by loading the target document through `loadProtoJsonFileRec` (enforcing
cycle detection and all of the target document's C4 prototype contracts). -/
partial def resolveJsonImportsIO (root currentDir : System.FilePath)
    (visiting : List String) (j : Lean.Json) (ctx : String) :
    IO (Except String Lean.Json) := do
  match parseJsonImportSpec? j ctx with
  | some (.error err) => return .error err
  | some (.ok spec) =>
      let targetFp := resolveProtoFilePath root currentDir spec.filePath
      match ← loadProtoJsonFileRec root targetFp visiting with
      | .error err => return .error s!"{ctx}: {err}"
      | .ok importedDoc =>
          return applyJsonImportProjectionE spec importedDoc ctx
  | none =>
      match j with
      | .arr xs =>
          let mut out : List Lean.Json := []
          let mut idx : Nat := 0
          for el in xs.toList do
            match ← resolveJsonImportsIO root currentDir visiting el s!"{ctx}[{idx}]" with
            | .error err => return .error err
            | .ok v => out := out ++ [v]
            idx := idx + 1
          return .ok (.arr out.toArray)
      | .obj m =>
          let mut out : List (String × Lean.Json) := []
          for (k, v) in m.toList do
            match ← resolveJsonImportsIO root currentDir visiting v s!"{ctx}.{k}" with
            | .error err => return .error err
            | .ok rv => out := out ++ [(k, rv)]
          return .ok (Lean.Json.mkObj out)
      | scalar => return .ok scalar

/-- Internal recursive loader for arbitrary POO prototype JSON documents
(`extends`, `includes`, C4 `$sealed`/`$appendOnly`/`$min`/`$required`,
`${super.*}`, `${self.*}`, `$ref`, `$each`, and cross-file `$import`). -/
partial def loadProtoJsonFileRec (root filePath : System.FilePath)
    (visiting : List String) : IO (Except String Lean.Json) := do
  if !(← filePath.pathExists) then
    return .error s!"proto-json: file not found: '{filePath}'"
  let key ← canonicalKeyIO filePath
  if visiting.contains key then
    return .error s!"proto-json: circular extends/includes/$import involving '{key}'"
  let content ← IO.FS.readFile filePath
  let raw ←
    match Lean.Json.parse content with
    | .ok j => pure j
    | .error err => return .error s!"proto-json: JSON parse error in '{key}': {err}"
  match raw with
  | .obj _ =>
      let curDir := filePath.parent.getD root
      let nextVisiting := key :: visiting
      -- 1. Compose file-level `"extends"` parents in order under C4 policies
      let extPaths ←
        match parseProtoExtendsE raw key with
        | .ok xs => pure xs
        | .error err => return .error err
      let mut composed := Lean.Json.mkObj []
      for ep in extPaths do
        let parentFp := resolveProtoFilePath root curDir ep
        match ← loadProtoJsonRawRec root parentFp nextVisiting with
        | .error err => return .error err
        | .ok parentObj =>
            match jsonCheckedMergeE composed parentObj key with
            | .error err => return .error err
            | .ok m => composed := m
      -- 2. Apply this file's own slots (dropping `"extends"` and `"includes"`)
      let own := jDropKeys raw ["extends", "includes"]
      match jsonCheckedMergeE composed own key with
      | .error err => return .error err
      | .ok m => composed := m
      -- 3. Merge `"includes"` fragments under C4 policies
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
          match ← loadProtoJsonRawRec root f nextVisiting with
          | .error err => return .error err
          | .ok fragObj =>
              match jsonCheckedMergeE composed fragObj f.toString with
              | .error err => return .error err
              | .ok m => composed := m
      -- 4. Interpolate `${self.*}` before resolving `$import`, then finalize
      let preInterp := interpolateProtoPaths "self" composed composed
      let resolved ←
        match ← resolveJsonImportsIO root curDir nextVisiting preInterp key with
        | .error err => return .error err
        | .ok j => pure j
      return finalizeProtoInstanceE resolved key true
  | other => return .ok other

/-- Load a parent/included POO prototype JSON document WITHOUT stripping C4
meta-slots (`$sealed`/`$appendOnly`/`$min`/`$required`/`$each`) so base
contracts propagate monotonically to every child document. -/
partial def loadProtoJsonRawRec (root filePath : System.FilePath)
    (visiting : List String) : IO (Except String Lean.Json) := do
  if !(← filePath.pathExists) then
    return .error s!"proto-json: file not found: '{filePath}'"
  let key ← canonicalKeyIO filePath
  if visiting.contains key then
    return .error s!"proto-json: circular extends/includes involving '{key}'"
  let content ← IO.FS.readFile filePath
  let raw ←
    match Lean.Json.parse content with
    | .ok j => pure j
    | .error err => return .error s!"proto-json: JSON parse error in '{key}': {err}"
  match raw with
  | .obj _ =>
      let curDir := filePath.parent.getD root
      let nextVisiting := key :: visiting
      let extPaths ←
        match parseProtoExtendsE raw key with
        | .ok xs => pure xs
        | .error err => return .error err
      let own := jDropKeys raw ["extends", "includes"]
      let mut composed :=
        if extPaths.isEmpty then own
        else Lean.Json.mkObj []
      if !extPaths.isEmpty then
        for ep in extPaths do
          let parentFp := resolveProtoFilePath root curDir ep
          match ← loadProtoJsonRawRec root parentFp nextVisiting with
          | .error err => return .error err
          | .ok parentObj =>
              match jsonCheckedMergeE composed parentObj key with
              | .error err => return .error err
              | .ok m => composed := m
        match jsonCheckedMergeE composed own key with
        | .error err => return .error err
        | .ok m => composed := m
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
          match ← loadProtoJsonRawRec root f nextVisiting with
          | .error err => return .error err
          | .ok fragObj =>
              match jsonCheckedMergeE composed fragObj f.toString with
              | .error err => return .error err
              | .ok m => composed := m
      return .ok composed
  | other => return .ok other

end

/-- Universal POO Prototype JSON loader for ANY JSON file (domain code-binding
manifests, registries, verification configs, or overlays). Enforces file-level
`extends`/`includes`, C4 `$sealed`/`$appendOnly`/`$min`/`$max`/`$required`, `${super.*}`,
`${self.*}`, `$ref`, `$each`, and cross-file `$import` fail-closed. -/
def loadProtoJsonFileIO (root : System.FilePath) (path : String) :
    IO (Except String Lean.Json) := do
  let fp :=
    let p := System.FilePath.mk path
    if p.isAbsolute then p else root / p
  loadProtoJsonFileRec root fp []

/-- Load a base POO Prototype JSON document and layer zero or more external
overlay files (`overlayPaths`) and inline JSON fragments (`inlineOverlays`) on
top of its RAW unstripped C4 contract state (`$sealed`/`$appendOnly`/`$min`/`$max`),
then interpolate `${self.*}`, resolve cross-file `$import`s, and finalize.
Guarantees AI-agent overlays can adaptively tune unlocked slots while NEVER
bypassing parent C4 seals, append-only lists, `$min` floors, or `$max` ceilings. -/
def loadProtoJsonWithOverlaysIO (root : System.FilePath) (basePath : String)
    (overlayPaths : List String := []) (inlineOverlays : List String := [])
    (stripMeta : Bool := true) :
    IO (Except String Lean.Json) := do
  let baseFp :=
    let p := System.FilePath.mk basePath
    if p.isAbsolute then p else root / p
  let baseKey ← canonicalKeyIO baseFp
  let baseDir := baseFp.parent.getD root
  let mut composed ←
    match ← loadProtoJsonRawRec root baseFp [] with
    | .error err => return .error err
    | .ok j => pure j
  for ovPath in overlayPaths do
    let ovFp :=
      let p := System.FilePath.mk ovPath
      if p.isAbsolute then p else root / p
    match ← loadProtoJsonRawRec root ovFp [] with
    | .error err => return .error err
    | .ok ovRaw =>
        match jsonCheckedMergeE composed ovRaw ovFp.toString with
        | .error err => return .error err
        | .ok m => composed := m
  let mut idx : Nat := 0
  for inlineJson in inlineOverlays do
    match Lean.Json.parse inlineJson with
    | .error err => return .error s!"proto-json: inline overlay[{idx}] JSON parse error: {err}"
    | .ok ovRaw =>
        match jsonCheckedMergeE composed ovRaw s!"inline-overlay[{idx}]" with
        | .error err => return .error err
        | .ok m => composed := m
    idx := idx + 1
  let preInterp := interpolateProtoPaths "self" composed composed
  let resolved ←
    match ← resolveJsonImportsIO root baseDir [baseKey] preInterp baseKey with
    | .error err => return .error err
    | .ok j => pure j
  return finalizeProtoInstanceE resolved baseKey stripMeta

end LeanPoo.Verification
