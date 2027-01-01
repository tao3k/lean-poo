import Lean.Data.Json

/-!
  Portable, Zero-Local-Path Source Target Binding (`LeanPoo.Verification.SourceTarget`).

  Separates **version-controlled source identity contracts** (committed inside
  `manifest.json`) from **ephemeral developer workspace paths** (never committed):

  - Committed `manifest.json` declares `sourceTargets`:
    ```json
    "sourceTargets": {
      "gambit": {
        "repo": "https://github.com/tao3k/gambit.git",
        "branch": "modern-design",
        "envVar": "GAMBIT_SOURCE_ROOT",
        "markerFiles": ["lib/mem.c", "lib/_mem/gc-policy-controller.inc"]
      }
    },
    "premiseTarget": "gambit"
    ```
    Any forbidden local path key (`defaultRoot`, `localPath`, `worktreePath`) is
    **rejected fail-closed** during JSON parsing so private disk layouts can never
    leak into shared formal repositories.

  - Runtime resolution precedence (kernel-proved in this module):
    1. Explicit CLI override (`--source-root [name=]<path>`)
    2. Target-declared environment variable (`spec.envVar`)
    3. User-chosen temporary/ignored binding JSON file (`--source-binding-file <path>`
       or `LEANPOO_SOURCE_BINDING_FILE`; never hardcodes a fixed filename)
    4. Zero-config portable auto-discovery (workspace root, sibling `../<name>`,
       or `git worktree list --porcelain` entry matching `spec.branch` + `markerFiles`)

  - Fail-closed validation: verifies directory existence, all `markerFiles`, and
    Git branch parity (`git rev-parse --abbrev-ref HEAD`, honoring `GITHUB_HEAD_REF`
    for detached CI PR checkouts unless `--allow-branch-mismatch` is passed).
-/

namespace LeanPoo.Verification

/-- Portable source identity contract (strictly forbids local filesystem paths). -/
structure SourceTargetSpec where
  name : String
  repo : String := ""
  branch : String := ""
  envVar : String := ""
  markerFiles : List String := []
  deriving DecidableEq, Repr

/-- Ephemeral caller/CLI overrides for resolving `SourceTargetSpec`s. -/
structure SourceBindingOverrides where
  cliRoots : List (String × String) := []
  defaultCliRoot? : Option String := none
  bindingFile? : Option String := none
  allowBranchMismatch : Bool := false
  deriving DecidableEq, Repr

/-- Provenance of a resolved source target directory. -/
inductive SourceResolutionOrigin where
  | cliOverride
  | envVar
  | bindingFile
  | autoDiscovered
  deriving DecidableEq, Repr

def SourceResolutionOrigin.tag : SourceResolutionOrigin → String
  | .cliOverride => "cli"
  | .envVar => "env"
  | .bindingFile => "binding-file"
  | .autoDiscovered => "auto-discovered"

/-- Verified resolved source target ready for premise scanning or CBMC `-I` injection. -/
structure ResolvedSourceTarget where
  name : String
  rootPath : System.FilePath
  origin : SourceResolutionOrigin
  expectedBranch : String
  actualBranch : String
  deriving Repr

/-! ## 1. Pure Precedence & Branch-Parity Model (Kernel-Proved, 0 `sorryAx`) -/

/-- Pure 4-tier candidate selection enforcing `CLI > Env > TempBindingFile > Auto`. -/
def selectCandidatePath (cli? env? file? auto? : Option String) :
    Option (SourceResolutionOrigin × String) :=
  match cli? with
  | some p => some (.cliOverride, p)
  | none =>
      match env? with
      | some p => some (.envVar, p)
      | none =>
          match file? with
          | some p => some (.bindingFile, p)
          | none =>
              match auto? with
              | some p => some (.autoDiscovered, p)
              | none => none

theorem selectCandidatePath_cli_wins (p : String) (env? file? auto? : Option String) :
    selectCandidatePath (some p) env? file? auto? = some (.cliOverride, p) := by
  rfl

theorem selectCandidatePath_env_beats_file_and_auto (p : String) (file? auto? : Option String) :
    selectCandidatePath none (some p) file? auto? = some (.envVar, p) := by
  rfl

theorem selectCandidatePath_file_beats_auto (p : String) (auto? : Option String) :
    selectCandidatePath none none (some p) auto? = some (.bindingFile, p) := by
  rfl

theorem selectCandidatePath_none_fail_closed :
    selectCandidatePath none none none none = none := by
  rfl

/-- Pure fail-closed branch match predicate. -/
def branchMatchesExpected (expected actual : String) (allowMismatch : Bool) : Bool :=
  if allowMismatch || expected == "" then true
  else actual == expected

theorem branchMatchesExpected_rejects_mismatch (expected actual : String)
    (hNe : expected ≠ "") (hDiff : actual ≠ expected) :
    branchMatchesExpected expected actual false = false := by
  simp [branchMatchesExpected, hNe, hDiff]

theorem branchMatchesExpected_accepts_exact (expected : String) (allowMismatch : Bool) :
    branchMatchesExpected expected expected allowMismatch = true := by
  unfold branchMatchesExpected
  cases allowMismatch <;> simp

/-- Parse `--source-root` value: `"name=/path"` binds target `name`; bare `"/path"` sets default CLI root. -/
def applySourceRootArg (ov : SourceBindingOverrides) (raw : String) : SourceBindingOverrides :=
  match raw.splitOn "=" with
  | [k, v] =>
      let tk := k.trimAscii.toString
      let tv := v.trimAscii.toString
      if tk.isEmpty || tv.isEmpty then ov
      else { ov with cliRoots := (tk, tv) :: ov.cliRoots }
  | _ =>
      let tv := raw.trimAscii.toString
      if tv.isEmpty then ov
      else { ov with defaultCliRoot? := some tv }

/-- Look up a target name in a `(name, path)` association list. -/
def lookupBinding (entries : List (String × String)) (name : String) : Option String :=
  (entries.find? (fun kv => kv.1 == name)).map Prod.snd

/-! ## 2. Fail-Closed JSON Parsers (`sourceTargets` & User Temporary Binding File) -/

private def nonEmptyStr? (j : Lean.Json) : Option String :=
  match j with
  | .str s =>
      let t := s.trimAscii.toString
      if t.isEmpty then none else some t
  | _ => none

private def forbiddenLocalPathKeys : List String :=
  ["defaultRoot", "localPath", "localRoot", "worktreePath", "absolutePath"]

private def parseMarkerFilesE (obj : Lean.Json) (ctx : String) : Except String (List String) :=
  match obj.getObjVal? "markerFiles" with
  | .error _ => pure []
  | .ok (.arr arr) =>
      arr.toList.mapM fun item =>
        match nonEmptyStr? item with
        | some s => pure s
        | none => throw s!"{ctx}.markerFiles: every entry must be a non-empty string"
  | .ok _ => throw s!"{ctx}.markerFiles: must be a JSON array of strings"

/-- Parse top-level `"sourceTargets": { "<name>": { repo, branch, envVar, markerFiles } }`.
Strictly rejects any embedded local filesystem path keys (`defaultRoot`, `localPath`, etc.). -/
def parseSourceTargetsMapE (root : Lean.Json) : Except String (List SourceTargetSpec) := do
  match root.getObjVal? "sourceTargets" with
  | .error _ => pure []
  | .ok (.obj m) =>
      let mut out : List SourceTargetSpec := []
      for (k, v) in m.toList do
        let name := k.trimAscii.toString
        if name.isEmpty then
          throw "refute-suite.sourceTargets: target name must be non-empty"
        let ctx := s!"refute-suite.sourceTargets.{name}"
        match v with
        | .obj _ =>
            for fk in forbiddenLocalPathKeys do
              match v.getObjVal? fk with
              | .ok _ =>
                  throw s!"{ctx}: forbidden local-path field '{fk}'; local paths must stay outside committed manifests (use --source-root, envVar, or --source-binding-file)"
              | .error _ => pure ()
            let repo := match v.getObjVal? "repo" with | .ok j => (nonEmptyStr? j).getD "" | .error _ => ""
            let branch := match v.getObjVal? "branch" with | .ok j => (nonEmptyStr? j).getD "" | .error _ => ""
            let envVar := match v.getObjVal? "envVar" with | .ok j => (nonEmptyStr? j).getD "" | .error _ => ""
            let markers ← parseMarkerFilesE v ctx
            out := out ++ [{ name := name, repo := repo, branch := branch, envVar := envVar, markerFiles := markers }]
        | _ => throw s!"{ctx}: must be a JSON object"
      pure out
  | .ok _ => throw "refute-suite: field 'sourceTargets' must be a JSON object"

/-- Parse a user-chosen temporary/ignored JSON binding file.
Accepts either `{ "sourceRoots": { "<name>": "<path>", ... } }` or flat `{ "<name>": "<path>", ... }`. -/
def parseTempBindingFileJsonE (raw : String) : Except String (List (String × String)) := do
  let j ← (Lean.Json.parse raw).mapError fun e => s!"source-binding-file JSON parse error: {e}"
  let obj ←
    match j.getObjVal? "sourceRoots" with
    | .ok sr => pure sr
    | .error _ => pure j
  match obj with
  | .obj m =>
      let mut out : List (String × String) := []
      for (k, v) in m.toList do
        match nonEmptyStr? v with
        | some p => out := out ++ [(k.trimAscii.toString, p)]
        | none => throw s!"source-binding-file: entry '{k}' must be a non-empty string path"
      pure out
  | _ => throw "source-binding-file: root (or 'sourceRoots') must be a JSON object"

/-- Pure parser for `git worktree list --porcelain`, returning `(path, branchShortName)` pairs. -/
def parseGitWorktreePorcelain (output : String) : List (String × String) :=
  let lines := output.splitOn "\n"
  let flush (curPath? : Option String) (curBranch : String) (acc : List (String × String)) :=
    match curPath? with
    | some p => acc ++ [(p, curBranch)]
    | none => acc
  let rec go (ls : List String) (curPath? : Option String) (curBranch : String)
      (acc : List (String × String)) : List (String × String) :=
    match ls with
    | [] => flush curPath? curBranch acc
    | rawLine :: rest =>
        let line := rawLine.trimAscii.toString
        if line.isEmpty then
          go rest none "" (flush curPath? curBranch acc)
        else if line.startsWith "worktree " then
          let p := (line.drop 9).toString.trimAscii.toString
          go rest (some p) "" (flush curPath? curBranch acc)
        else if line.startsWith "branch refs/heads/" then
          let b := (line.drop 18).toString.trimAscii.toString
          go rest curPath? b acc
        else if line.startsWith "branch " then
          let b := (line.drop 7).toString.trimAscii.toString
          go rest curPath? b acc
        else
          go rest curPath? curBranch acc
  go lines none "" []

/-! ## 3. IO Resolution, Marker Validation & Fail-Closed Branch Parity -/

private def hasAllMarkersIO (dir : System.FilePath) (markers : List String) : IO Bool := do
  if !(← dir.pathExists) then
    return false
  for m in markers do
    if !(← (dir / m).pathExists) then
      return false
  return true

private def missingMarkersIO (dir : System.FilePath) (markers : List String) : IO (List String) := do
  let mut missing : List String := []
  for m in markers do
    if !(← (dir / m).pathExists) then
      missing := missing ++ [m]
  return missing

private def runGitStdoutIO (dir : System.FilePath) (args : Array String) : IO (Option String) := do
  try
    let out ← IO.Process.output { cmd := "git", args := #["-C", dir.toString] ++ args }
    if out.exitCode == 0 then
      return some out.stdout.trimAscii.toString
    return none
  catch _ =>
    return none

private def readTempBindingFileIO (workspaceRoot : System.FilePath) (filePath : String) :
    IO (Except String (List (String × String))) := do
  let fp :=
    let p := System.FilePath.mk filePath
    if p.isAbsolute then p else workspaceRoot / p
  if !(← fp.pathExists) then
    return .error s!"source-binding-file not found: '{fp}'"
  let raw ← IO.FS.readFile fp
  return parseTempBindingFileJsonE raw

private def findMatchingWorktreeIO (gitRepo : System.FilePath) (spec : SourceTargetSpec) :
    IO (Option String) := do
  match ← runGitStdoutIO gitRepo #["worktree", "list", "--porcelain"] with
  | some porcelain =>
      let wts := parseGitWorktreePorcelain porcelain
      for (wtPath, wtBranch) in wts do
        if !spec.branch.isEmpty && wtBranch == spec.branch then
          if ← hasAllMarkersIO (System.FilePath.mk wtPath) spec.markerFiles then
            return some wtPath
      if spec.branch.isEmpty && !spec.markerFiles.isEmpty then
        for (wtPath, _) in wts do
          if ← hasAllMarkersIO (System.FilePath.mk wtPath) spec.markerFiles then
            return some wtPath
      return none
  | none => return none

private def discoverGitSubmodulePathsIO (gitRepo : System.FilePath) : IO (List System.FilePath) := do
  let gm := gitRepo / ".gitmodules"
  if !(← gm.pathExists) then
    return []
  match ← runGitStdoutIO gitRepo #["config", "--file", ".gitmodules", "--get-regexp", "^submodule\\..*\\.path$"] with
  | none => return []
  | some out =>
      let mut res : List System.FilePath := []
      for raw in out.splitOn "\n" do
        let line := raw.trimAscii.toString
        match line.splitOn " " with
        | _ :: rest =>
            let rel := (String.intercalate " " rest).trimAscii.toString
            if !rel.isEmpty then
              res := res ++ [gitRepo / rel]
        | _ => pure ()
      return res

private def autoDiscoverSourceRootIO (workspaceRoot : System.FilePath) (spec : SourceTargetSpec) :
    IO (Option String) := do
  -- 1. Workspace root itself (embedded / submodule layout)
  if !spec.markerFiles.isEmpty && (← hasAllMarkersIO workspaceRoot spec.markerFiles) then
    let b? ← runGitStdoutIO workspaceRoot #["rev-parse", "--abbrev-ref", "HEAD"]
    if spec.branch.isEmpty || b? == some spec.branch then
      return some workspaceRoot.toString
  -- 2. Standard sibling directory `../<name>`
  let sibling := workspaceRoot / ".." / spec.name
  if !spec.markerFiles.isEmpty && (← hasAllMarkersIO sibling spec.markerFiles) then
    let b? ← runGitStdoutIO sibling #["rev-parse", "--abbrev-ref", "HEAD"]
    if spec.branch.isEmpty || b? == some spec.branch then
      return some sibling.toString
  -- 3. Any local git worktree of workspaceRoot (`git worktree list --porcelain`)
  if let some wt ← findMatchingWorktreeIO workspaceRoot spec then
    return some wt
  -- 4. Any declared git submodule (via standard `.gitmodules`) and its worktrees
  let subs ← discoverGitSubmodulePathsIO workspaceRoot
  for sub in subs do
    if ← sub.pathExists then
      if !spec.markerFiles.isEmpty && (← hasAllMarkersIO sub spec.markerFiles) then
        let b? ← runGitStdoutIO sub #["rev-parse", "--abbrev-ref", "HEAD"]
        if spec.branch.isEmpty || b? == some spec.branch then
          return some sub.toString
      if let some wt ← findMatchingWorktreeIO sub spec then
        return some wt
  return none

/-- Resolve and validate one `SourceTargetSpec` using the 4-tier portable binding chain. -/
def resolveSourceTargetIO (workspaceRoot : System.FilePath) (spec : SourceTargetSpec)
    (overrides : SourceBindingOverrides := {}) : IO (Except String ResolvedSourceTarget) := do
  let cli? :=
    match lookupBinding overrides.cliRoots spec.name with
    | some p => some p
    | none => overrides.defaultCliRoot?
  let env? ←
    if spec.envVar.isEmpty then pure none
    else
      match ← IO.getEnv spec.envVar with
      | some v =>
          let t := v.trimAscii.toString
          pure (if t.isEmpty then none else some t)
      | none => pure none
  let bindingFilePath? ←
    match overrides.bindingFile? with
    | some f => pure (some f)
    | none =>
        match ← IO.getEnv "LEANPOO_SOURCE_BINDING_FILE" with
        | some v =>
            let t := v.trimAscii.toString
            pure (if t.isEmpty then none else some t)
        | none => pure none
  let file? ←
    match bindingFilePath? with
    | none => pure none
    | some f =>
        match ← readTempBindingFileIO workspaceRoot f with
        | .error err => return .error err
        | .ok entries => pure (lookupBinding entries spec.name)
  let auto? ←
    if cli?.isSome || env?.isSome || file?.isSome then pure none
    else autoDiscoverSourceRootIO workspaceRoot spec
  match selectCandidatePath cli? env? file? auto? with
  | none =>
      let envHint := if spec.envVar.isEmpty then "" else s!", set {spec.envVar}=<dir>"
      let branchHint := if spec.branch.isEmpty then "" else s!" (branch '{spec.branch}')"
      return .error s!"Unable to resolve source target '{spec.name}'{branchHint}. Pass --source-root {spec.name}=<dir>{envHint}, or pass --source-binding-file <tmp.json>."
  | some (origin, rawPath) =>
      let candidateFp :=
        let p := System.FilePath.mk rawPath
        if p.isAbsolute then p else workspaceRoot / p
      if !(← candidateFp.pathExists) then
        return .error s!"Resolved source target '{spec.name}' ({origin.tag}) does not exist: '{candidateFp}'"
      let canonicalFp ← try IO.FS.realPath candidateFp catch _ => pure candidateFp
      let missing ← missingMarkersIO canonicalFp spec.markerFiles
      if !missing.isEmpty then
        return .error s!"Source target '{spec.name}' at '{canonicalFp}' is missing required marker file(s): {String.intercalate ", " missing}"
      let mut actualBranch := ""
      match ← runGitStdoutIO canonicalFp #["rev-parse", "--abbrev-ref", "HEAD"] with
      | some b =>
          if b == "HEAD" then
            -- Detached HEAD (common in GitHub Actions PR checkouts): honor GITHUB_HEAD_REF if present
            match ← IO.getEnv "GITHUB_HEAD_REF" with
            | some ghRef =>
                let t := ghRef.trimAscii.toString
                actualBranch := if t.isEmpty then b else t
            | none => actualBranch := b
          else
            actualBranch := b
      | none => actualBranch := ""
      if !branchMatchesExpected spec.branch actualBranch overrides.allowBranchMismatch then
        return .error s!"Source target '{spec.name}' at '{canonicalFp}' is on branch '{actualBranch}', expected '{spec.branch}' (pass --allow-branch-mismatch to override)"
      return .ok
        { name := spec.name
          rootPath := canonicalFp
          origin := origin
          expectedBranch := spec.branch
          actualBranch := actualBranch }

/-- Look up and resolve a named target declared in `manifest.sourceTargets`. -/
def resolveNamedSourceTargetIO (workspaceRoot : System.FilePath) (targets : List SourceTargetSpec)
    (targetName : String) (overrides : SourceBindingOverrides := {}) :
    IO (Except String ResolvedSourceTarget) := do
  match targets.find? (fun t => t.name == targetName) with
  | none =>
      return .error s!"Unknown source target '{targetName}' (not declared in manifest 'sourceTargets')"
  | some spec =>
      resolveSourceTargetIO workspaceRoot spec overrides

/-- Substitute `${source.<name>}` placeholders across all string nodes of a `Lean.Json` value. -/
partial def substituteSourcePlaceholdersJson (bindings : List (String × String)) : Lean.Json → Lean.Json
  | .str s =>
      let replaced := bindings.foldl (fun acc (k, v) => acc.replace ("${source." ++ k ++ "}") v) s
      .str replaced
  | .arr xs => .arr (xs.map (substituteSourcePlaceholdersJson bindings))
  | .obj m =>
      .obj (m.foldl (fun acc k v => acc.insert k (substituteSourcePlaceholdersJson bindings v)) (Std.TreeMap.Raw.empty))
  | other => other

/-- Resolve all declared `sourceTargets` in a JSON object and return `(name, canonicalRootPath)` pairs. -/
def resolveAllSourceTargetsFromJsonIO (workspaceRoot : System.FilePath) (rootJson : Lean.Json)
    (overrides : SourceBindingOverrides := {}) :
    IO (Except String (List (String × String))) := do
  match parseSourceTargetsMapE rootJson with
  | .error err => return .error err
  | .ok specs =>
      let mut out : List (String × String) := []
      for spec in specs do
        match ← resolveSourceTargetIO workspaceRoot spec overrides with
        | .error err => return .error err
        | .ok res => out := out ++ [(spec.name, res.rootPath.toString)]
      return .ok out

/-- Serialize a `ResolvedSourceTarget` to canonical JSON for external tools (CBMC / CI / scripts). -/
def resolvedSourceTargetToJson (r : ResolvedSourceTarget) : Lean.Json :=
  Lean.Json.mkObj
    [ ("name", Lean.Json.str r.name)
    , ("rootPath", Lean.Json.str r.rootPath.toString)
    , ("origin", Lean.Json.str r.origin.tag)
    , ("expectedBranch", Lean.Json.str r.expectedBranch)
    , ("actualBranch", Lean.Json.str r.actualBranch)
    ]

end LeanPoo.Verification
