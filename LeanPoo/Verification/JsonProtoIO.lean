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
      let mut composed := Lean.Json.mkObj []
      for ep in extPaths do
        let parentFp := resolveProtoFilePath root curDir ep
        match ← loadProtoJsonRawRec root parentFp nextVisiting with
        | .error err => return .error err
        | .ok parentObj =>
            match jsonCheckedMergeE composed parentObj key with
            | .error err => return .error err
            | .ok m => composed := m
      let own := jDropKeys raw ["extends", "includes"]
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
`extends`/`includes`, C4 `$sealed`/`$appendOnly`/`$min`/`$required`, `${super.*}`,
`${self.*}`, `$ref`, `$each`, and cross-file `$import` fail-closed. -/
def loadProtoJsonFileIO (root : System.FilePath) (path : String) :
    IO (Except String Lean.Json) := do
  let fp :=
    let p := System.FilePath.mk path
    if p.isAbsolute then p else root / p
  loadProtoJsonFileRec root fp []

end LeanPoo.Verification
