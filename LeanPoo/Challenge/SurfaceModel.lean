/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Host Effect-Surface Exhaustiveness, Cross-Table Metadata Consistency &
  Cartesian Flag-Matrix Parity Probes (`LeanPoo.Challenge.SurfaceModel`).

  Closes four structural blindspots that escape isolated per-function proofs:
  1. **Omitted-sibling effect surface (`SurfaceCoverageProbe`)**: scans real
     host source text for every definition or mutation site in an effect family
     (e.g., header-mutation macros, allocation entrypoints, sibling collector
     flag writers) and fails closed if any discovered site is absent from
     `modeledSites` or if the pattern vacuously matches zero sites.
  2. **Cross-table metadata drift (`CrossTableProbe`)**: checks relational
     consistency between two independent declaration/registration tables (e.g.,
     compiler primitive side-effect tables vs backend inliner registration
     tables) and fails closed on missing entries or disallowed pairs.
  3. **Incomplete flag-bit matrix & parity drift (`MatrixParityProbe`)**:
     enforces complete coverage over the exact Cartesian product of finite
     configuration/flag axes (no omitted bit combinations or operand-order
     shapes) and fails closed on any missing or failing cell.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Challenge.Contract
import LeanPoo.Verification.RefinementPremisesModel

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Host Effect-Surface Exhaustiveness (`SurfaceCoverageProbe`) -/

/-- Declarative scanner verifying that EVERY host site belonging to an effect
family is accounted for in `modeledSites` (preventing omitted-sibling blindspots). -/
structure SurfaceCoverageProbe where
  label : String
  filePath : String := "<host>"
  sourceText : String
  lineMustContain : List String
  excludeSubstrings : List String := []
  commentPrefixes : List String := ["//", "/*", "*", ";;"]
  extractPrefix : String := ""
  stopChars : String := "(),;[]{}:=\"' "
  keepPrefix : Bool := false
  modeledSites : List String
  requireNonEmptyDiscovery : Bool := true
  deriving DecidableEq, Repr

private def dedupList (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- True iff `line` matches `p`'s inclusion/exclusion filters and is not a
comment line. Fails closed when `lineMustContain` is empty. -/
def SurfaceCoverageProbe.lineMatches (p : SurfaceCoverageProbe) (line : String) : Bool :=
  !p.lineMustContain.isEmpty &&
  !isCommentLine p.commentPrefixes line &&
  p.lineMustContain.all (fun tok => premiseHasSubstr line tok) &&
  !p.excludeSubstrings.any (fun ex => premiseHasSubstr line ex)

/-- Discover all matching host sites from `p.sourceText` in deterministic order. -/
def discoverSurfaceSites (p : SurfaceCoverageProbe) : List String :=
  let raw :=
    (numberedLines p.sourceText).flatMap fun (lineNo, line) =>
      if p.lineMatches line then
        if p.extractPrefix.isEmpty then
          [s!"{p.filePath}:{lineNo}"]
        else
          (extractSymbolsFromLine p.extractPrefix p.stopChars line).map fun sym =>
            if p.keepPrefix then p.extractPrefix ++ sym else sym
      else
        []
  dedupList raw

/-- Discovered host sites missing from `p.modeledSites`. -/
def unmodeledSurfaceSites (p : SurfaceCoverageProbe) : List String :=
  (discoverSurfaceSites p).filter fun site => !p.modeledSites.contains site

/-- Load a live host source file from disk into a `SurfaceCoverageProbe`. -/
def SurfaceCoverageProbe.ofFileIO
    (label : String)
    (path : System.FilePath)
    (lineMustContain : List String)
    (modeledSites : List String)
    (excludeSubstrings : List String := [])
    (extractPrefix : String := "")
    (stopChars : String := "(),;[]{}:=\"' ")
    (keepPrefix : Bool := false)
    (commentPrefixes : List String := ["//", "/*", "*", ";;"])
    (requireNonEmptyDiscovery : Bool := true) :
    IO (Except String SurfaceCoverageProbe) := do
  try
    let text ← IO.FS.readFile path
    pure (.ok
      { label := label
        filePath := path.toString
        sourceText := text
        lineMustContain := lineMustContain
        excludeSubstrings := excludeSubstrings
        commentPrefixes := commentPrefixes
        extractPrefix := extractPrefix
        stopChars := stopChars
        keepPrefix := keepPrefix
        modeledSites := modeledSites
        requireNonEmptyDiscovery := requireNonEmptyDiscovery })
  catch e =>
    pure (.error s!"failed to load surface coverage file '{path}': {e}")

/-- Format one unmodeled-site gap tag deterministically. -/
def formatSurfaceGap (p : SurfaceCoverageProbe) (site : String) : String :=
  s!"surface-unmodeled:{p.label}:{p.filePath}:{site}"

/-- Evaluate a list of `SurfaceCoverageProbe`s fail-closed:
1. Empty probe list -> `.vacuous`.
2. Any probe with `requireNonEmptyDiscovery = true` discovering zero sites -> `.vacuous`.
3. Any discovered host site omitted from `modeledSites` -> `.openGap`. -/
def evalSurfaceCoverageProbes (targetName : String)
    (probes : List SurfaceCoverageProbe) : Verdict :=
  if probes.isEmpty then
    .vacuous s!"target '{targetName}' declares zero surface-coverage probes"
  else
    let rec go : List SurfaceCoverageProbe → List String → List Json → Verdict
      | [], gaps, summaries =>
          match gaps with
          | [] =>
              .passed (Json.mkObj
                [ ("probeCount", Lean.toJson probes.length),
                  ("probes", .arr summaries.toArray) ])
          | g :: rest =>
              .openGap (g :: rest)
      | p :: rest, gaps, summaries =>
          let discovered := discoverSurfaceSites p
          if p.requireNonEmptyDiscovery && discovered.isEmpty then
            .vacuous s!"surface probe '{p.label}' ({p.filePath}) discovered zero matching host sites"
          else
            let missing := unmodeledSurfaceSites p
            let newGaps := missing.map (formatSurfaceGap p)
            let summary := Json.mkObj
              [ ("label", .str p.label),
                ("filePath", .str p.filePath),
                ("discoveredCount", Lean.toJson discovered.length),
                ("modeledCount", Lean.toJson p.modeledSites.length),
                ("unmodeledCount", Lean.toJson missing.length),
                ("discoveredSites", .arr (discovered.map Json.str).toArray) ]
            go rest (gaps ++ newGaps) (summaries ++ [summary])
    go probes [] []

/-! ## 2. Cross-Table Metadata Consistency (`CrossTableProbe`) -/

/-- Relational consistency check between two independent host tables
(e.g., primitive side-effect declarations vs C-backend inliner registrations). -/
structure CrossTableProbe where
  label : String
  leftTableName : String
  rightTableName : String
  leftEntries : List (String × String)
  rightEntries : List (String × String)
  allowedPairs : List (String × String)
  requireRightPresence : Bool := true
  deriving DecidableEq, Repr

/-- Lookup the first tag associated with `key` in a `(key, tag)` table. -/
def lookupTag? (entries : List (String × String)) (key : String) : Option String :=
  match entries.find? fun kv => kv.1 == key with
  | some (_, v) => some v
  | none => none

/-- Extract `(key, tag)` bindings from raw host source text by locating each
`key` line and inspecting a bounded line window `[lineNo, lineNo + windowLines]`
for the first matching `(tag, token)` classifier. -/
def extractKeyWindowTags
    (sourceText : String)
    (keys : List String)
    (classifiers : List (String × String))
    (windowLines : Nat := 2)
    (defaultTag : String := "unclassified") : List (String × String) :=
  let lines := numberedLines sourceText
  keys.filterMap fun k =>
    match lines.find? fun (_, l) => premiseHasSubstr l k with
    | none => none
    | some (startNo, _) =>
        let win := lines.filter fun (ln, _) => startNo ≤ ln && ln ≤ startNo + windowLines
        let matched? := classifiers.find? fun (_, tok) =>
          win.any fun (_, l) => premiseHasSubstr l tok
        let tag := match matched? with
          | some (t, _) => t
          | none => defaultTag
        some (k, tag)

/-- Build a `CrossTableProbe` directly from two live host source files on disk. -/
def CrossTableProbe.ofFilesIO
    (label : String)
    (leftPath rightPath : System.FilePath)
    (keys : List String)
    (leftClassifiers rightClassifiers : List (String × String))
    (allowedPairs : List (String × String))
    (leftWindowLines rightWindowLines : Nat := 2)
    (requireRightPresence : Bool := true) :
    IO (Except String CrossTableProbe) := do
  try
    let leftText ← IO.FS.readFile leftPath
    let rightText ← IO.FS.readFile rightPath
    let leftEntries := extractKeyWindowTags leftText keys leftClassifiers leftWindowLines
    let rightEntries := extractKeyWindowTags rightText keys rightClassifiers rightWindowLines
    pure (.ok
      { label := label
        leftTableName := leftPath.toString
        rightTableName := rightPath.toString
        leftEntries := leftEntries
        rightEntries := rightEntries
        allowedPairs := allowedPairs
        requireRightPresence := requireRightPresence })
  catch e =>
    pure (.error s!"failed to load cross-table files '{leftPath}' / '{rightPath}': {e}")

/-- Collect all relational violations for a single `CrossTableProbe`. -/
def findCrossTableViolations (p : CrossTableProbe) : List Json :=
  p.leftEntries.filterMap fun (k, lv) =>
    match lookupTag? p.rightEntries k with
    | none =>
        if p.requireRightPresence then
          some (Json.mkObj
            [ ("kind", .str "missing-right-key"),
              ("probe", .str p.label),
              ("key", .str k),
              ("leftTable", .str p.leftTableName),
              ("leftValue", .str lv),
              ("rightTable", .str p.rightTableName) ])
        else
          none
    | some rv =>
        if p.allowedPairs.contains (lv, rv) then
          none
        else
          some (Json.mkObj
            [ ("kind", .str "disallowed-pair"),
              ("probe", .str p.label),
              ("key", .str k),
              ("leftTable", .str p.leftTableName),
              ("leftValue", .str lv),
              ("rightTable", .str p.rightTableName),
              ("rightValue", .str rv) ])

/-! ## 3. Cartesian Flag-Matrix & Parity Completeness (`MatrixParityProbe`) -/

/-- One evaluated cell of a finite multi-axis flag/configuration matrix. -/
structure MatrixCell where
  assignment : List (String × String)
  passed : Bool
  detail : String := ""
  deriving DecidableEq, Repr

/-- Exhaustive Cartesian-product check across named finite axes (e.g., GC hash
table flag bits `{WEAK_KEYS, MEM_ALLOC_KEYS, SCHEME_INDEX}` or native backend
eligibility-vs-lowering operand shapes). -/
structure MatrixParityProbe where
  label : String
  axes : List (String × List String)
  cells : List MatrixCell
  deriving DecidableEq, Repr

/-- Compute the exact Cartesian product of named finite axes. -/
def cartesianAssignments : List (String × List String) → List (List (String × String))
  | [] => [[]]
  | (axisName, vals) :: rest =>
      let tail := cartesianAssignments rest
      vals.flatMap fun v =>
        tail.map fun row => (axisName, v) :: row

/-- Construct a `MatrixParityProbe` directly from a pure Lean parity evaluator
over the full Cartesian product of `axes`. -/
def MatrixParityProbe.ofEvaluator
    (label : String)
    (axes : List (String × List String))
    (evalCell : List (String × String) → Except String Unit) : MatrixParityProbe :=
  let coords := cartesianAssignments axes
  let cells := coords.map fun c =>
    match evalCell c with
    | .ok () => { assignment := c, passed := true, detail := "ok" }
    | .error msg => { assignment := c, passed := false, detail := msg }
  { label := label, axes := axes, cells := cells }

/-- Format an assignment tuple as a deterministic string key. -/
def formatAssignment (a : List (String × String)) : String :=
  String.intercalate "," (a.map fun (k, v) => s!"{k}={v}")

/-- Cartesian coordinates required by `p.axes` that are missing from `p.cells`. -/
def missingMatrixCoords (p : MatrixParityProbe) : List (List (String × String)) :=
  (cartesianAssignments p.axes).filter fun coord =>
    !(p.cells.any fun cell => cell.assignment == coord)

/-- Failing cells recorded in `p.cells`. -/
def failingMatrixCells (p : MatrixParityProbe) : List MatrixCell :=
  p.cells.filter fun cell => !cell.passed

/-- Evaluate a single `MatrixParityProbe` fail-closed. -/
def evalMatrixParityProbe (p : MatrixParityProbe) : Verdict :=
  if p.axes.isEmpty then
    .vacuous s!"matrix probe '{p.label}' declares zero axes"
  else if p.axes.any (fun ax => ax.2.length < 2) then
    .vacuous s!"matrix probe '{p.label}' has a degenerate axis with fewer than 2 values"
  else
    let missing := missingMatrixCoords p
    match missing with
    | m :: rest =>
        .openGap ((m :: rest).map fun c => s!"matrix-missing-cell:{p.label}:{formatAssignment c}")
    | [] =>
        match failingMatrixCells p with
        | bad :: _ =>
            .refuted s!"matrix-parity:{p.label}"
              (Json.mkObj
                [ ("probe", .str p.label),
                  ("assignment", .str (formatAssignment bad.assignment)),
                  ("detail", .str bad.detail) ])
        | [] =>
            .passed (Json.mkObj
              [ ("probe", .str p.label),
                ("axisCount", Lean.toJson p.axes.length),
                ("cellCount", Lean.toJson p.cells.length) ])

/-- Combined evaluator for `CrossTableProbe`s and `MatrixParityProbe`s:
fails closed on empty probe sets, vacuous tables/axes, missing right-table keys,
disallowed cross-table pairs, incomplete Cartesian coverage, and failing parity
cells. -/
def evalCrossTableAndMatrix (targetName : String)
    (ctProbes : List CrossTableProbe)
    (mxProbes : List MatrixParityProbe) : Verdict :=
  if ctProbes.isEmpty && mxProbes.isEmpty then
    .vacuous s!"target '{targetName}' declares neither crossTableProbes nor matrixProbes"
  else
    let rec checkCT : List CrossTableProbe → Nat → Verdict
      | [], checkedKeys =>
          let rec checkMX : List MatrixParityProbe → Nat → Verdict
            | [], checkedCells =>
                .passed (Json.mkObj
                  [ ("crossTableCount", Lean.toJson ctProbes.length),
                    ("crossTableKeysChecked", Lean.toJson checkedKeys),
                    ("matrixProbeCount", Lean.toJson mxProbes.length),
                    ("matrixCellsChecked", Lean.toJson checkedCells) ])
            | mp :: mrest, checkedCells =>
                match evalMatrixParityProbe mp with
                | .passed _ => checkMX mrest (checkedCells + mp.cells.length)
                | failV => failV
          checkMX mxProbes 0
      | cp :: crest, checkedKeys =>
          if cp.leftEntries.isEmpty then
            .vacuous s!"cross-table probe '{cp.label}' has zero left-table entries"
          else
            match findCrossTableViolations cp with
            | v :: vs =>
                .refuted s!"cross-table:{cp.label}"
                  (Json.mkObj
                    [ ("probe", .str cp.label),
                      ("violationCount", Lean.toJson (1 + vs.length)),
                      ("violations", .arr (v :: vs).toArray) ])
            | [] =>
                checkCT crest (checkedKeys + cp.leftEntries.length)
    checkCT ctProbes 0

/-! ## 4. Kernel-Proved Exhaustiveness & Anti-Drift Metatheory -/

theorem evalSurfaceCoverageProbes_rejects_empty (targetName : String) :
    (evalSurfaceCoverageProbes targetName []).isPassed = false := by
  simp [evalSurfaceCoverageProbes, Verdict.isPassed]

private theorem evalSurfaceCoverageProbes_go_rejects_nonempty_gaps
    (probes : List SurfaceCoverageProbe) :
    ∀ (rem : List SurfaceCoverageProbe) (gaps : List String) (sums : List Json),
      gaps ≠ [] →
      (evalSurfaceCoverageProbes.go probes rem gaps sums).isPassed = false
  | [], [], _, hNe => False.elim (hNe rfl)
  | [], _ :: _, _, _ => rfl
  | p :: rest, gaps, sums, hNe => by
      unfold evalSurfaceCoverageProbes.go
      dsimp only
      split
      · rfl
      · exact evalSurfaceCoverageProbes_go_rejects_nonempty_gaps probes rest
          (gaps ++ (unmodeledSurfaceSites p).map (formatSurfaceGap p))
          _
          (by
            intro hApp
            cases gaps with
            | nil => exact hNe rfl
            | cons _ _ => cases hApp)

private theorem evalSurfaceCoverageProbes_go_rejects_mem_vacuous
    (probes : List SurfaceCoverageProbe) :
    ∀ (rem : List SurfaceCoverageProbe) (gaps : List String) (sums : List Json)
      (p : SurfaceCoverageProbe),
      p ∈ rem →
      p.requireNonEmptyDiscovery = true →
      discoverSurfaceSites p = [] →
      (evalSurfaceCoverageProbes.go probes rem gaps sums).isPassed = false
  | [], _, _, _, hMem, _, _ => by cases hMem
  | hd :: rest, gaps, sums, p, hMem, hReq, hDisc => by
      unfold evalSurfaceCoverageProbes.go
      dsimp only
      cases List.mem_cons.mp hMem with
      | inl hEq =>
          subst hEq
          simp [hReq, hDisc, Verdict.isPassed]
      | inr hTail =>
          split
          · rfl
          · exact evalSurfaceCoverageProbes_go_rejects_mem_vacuous probes rest _ _ p hTail hReq hDisc

private theorem evalSurfaceCoverageProbes_go_rejects_mem_unmodeled
    (probes : List SurfaceCoverageProbe) :
    ∀ (rem : List SurfaceCoverageProbe) (gaps : List String) (sums : List Json)
      (p : SurfaceCoverageProbe) (site : String),
      p ∈ rem →
      site ∈ unmodeledSurfaceSites p →
      (evalSurfaceCoverageProbes.go probes rem gaps sums).isPassed = false
  | [], _, _, _, _, hMem, _ => by cases hMem
  | hd :: rest, gaps, sums, p, site, hMem, hSite => by
      unfold evalSurfaceCoverageProbes.go
      dsimp only
      cases List.mem_cons.mp hMem with
      | inl hEq =>
          subst hEq
          split
          · rfl
          · apply evalSurfaceCoverageProbes_go_rejects_nonempty_gaps probes rest
            intro hEmpty
            have hMap : formatSurfaceGap p site ∈
                (gaps ++ (unmodeledSurfaceSites p).map (formatSurfaceGap p)) :=
              List.mem_append_right _ (List.mem_map_of_mem hSite)
            rw [hEmpty] at hMap
            cases hMap
      | inr hTail =>
          split
          · rfl
          · exact evalSurfaceCoverageProbes_go_rejects_mem_unmodeled probes rest _ _ p site hTail hSite

/-- **Anti-Vacuity Discovery Theorem**: if ANY probe in `probes` requires
non-empty discovery and discovers zero host sites, `evalSurfaceCoverageProbes`
fails closed. -/
theorem evalSurfaceCoverageProbes_rejects_vacuous_discovery
    (targetName : String) (probes : List SurfaceCoverageProbe)
    (p : SurfaceCoverageProbe) (hMem : p ∈ probes)
    (hReq : p.requireNonEmptyDiscovery = true)
    (hDisc : discoverSurfaceSites p = []) :
    (evalSurfaceCoverageProbes targetName probes).isPassed = false := by
  unfold evalSurfaceCoverageProbes
  cases hEmp : probes.isEmpty with
  | true => rfl
  | false =>
      exact evalSurfaceCoverageProbes_go_rejects_mem_vacuous probes probes [] [] p hMem hReq hDisc

/-- **Omitted-Sibling Detection Theorem**: if ANY discovered host site in ANY
probe is absent from `p.modeledSites`, `evalSurfaceCoverageProbes` fails closed. -/
theorem evalSurfaceCoverageProbes_rejects_unmodeled_sibling
    (targetName : String) (probes : List SurfaceCoverageProbe)
    (p : SurfaceCoverageProbe) (site : String)
    (hMem : p ∈ probes)
    (hDisc : site ∈ discoverSurfaceSites p)
    (hNotMod : p.modeledSites.contains site = false) :
    (evalSurfaceCoverageProbes targetName probes).isPassed = false := by
  have hUnmod : site ∈ unmodeledSurfaceSites p := by
    unfold unmodeledSurfaceSites
    rw [List.mem_filter]
    exact ⟨hDisc, by rw [hNotMod]; rfl⟩
  unfold evalSurfaceCoverageProbes
  cases hEmp : probes.isEmpty with
  | true => rfl
  | false =>
      exact evalSurfaceCoverageProbes_go_rejects_mem_unmodeled probes probes [] [] p site hMem hUnmod

theorem findCrossTableViolations_nonempty_of_disallowed
    (p : CrossTableProbe) (k lv rv : String)
    (hLeft : (k, lv) ∈ p.leftEntries)
    (hRight : lookupTag? p.rightEntries k = some rv)
    (hBad : p.allowedPairs.contains (lv, rv) = false) :
    findCrossTableViolations p ≠ [] := by
  intro hEmpty
  have hMem :
      Json.mkObj
        [ ("kind", .str "disallowed-pair"),
          ("probe", .str p.label),
          ("key", .str k),
          ("leftTable", .str p.leftTableName),
          ("leftValue", .str lv),
          ("rightTable", .str p.rightTableName),
          ("rightValue", .str rv) ] ∈ findCrossTableViolations p := by
    unfold findCrossTableViolations
    rw [List.mem_filterMap]
    exact ⟨(k, lv), hLeft, by dsimp only; rw [hRight]; dsimp only; rw [hBad]; rfl⟩
  rw [hEmpty] at hMem
  cases hMem

theorem findCrossTableViolations_nonempty_of_missing_right
    (p : CrossTableProbe) (k lv : String)
    (hLeft : (k, lv) ∈ p.leftEntries)
    (hRight : lookupTag? p.rightEntries k = none)
    (hReq : p.requireRightPresence = true) :
    findCrossTableViolations p ≠ [] := by
  intro hEmpty
  have hMem :
      Json.mkObj
        [ ("kind", .str "missing-right-key"),
          ("probe", .str p.label),
          ("key", .str k),
          ("leftTable", .str p.leftTableName),
          ("leftValue", .str lv),
          ("rightTable", .str p.rightTableName) ] ∈ findCrossTableViolations p := by
    unfold findCrossTableViolations
    rw [List.mem_filterMap]
    exact ⟨(k, lv), hLeft, by simp [hRight, hReq]⟩
  rw [hEmpty] at hMem
  cases hMem

theorem evalMatrixParityProbe_rejects_missing_coord
    (p : MatrixParityProbe) (coord : List (String × String))
    (hCoord : coord ∈ cartesianAssignments p.axes)
    (hMissing : (p.cells.any fun cell => cell.assignment == coord) = false) :
    (evalMatrixParityProbe p).isPassed = false := by
  have hMissMem : coord ∈ missingMatrixCoords p :=
    List.mem_filter.mpr ⟨hCoord, by simp [hMissing]⟩
  unfold evalMatrixParityProbe
  cases p.axes.isEmpty with
  | true => rfl
  | false =>
      cases p.axes.any (fun ax => ax.2.length < 2) with
      | true => rfl
      | false =>
          cases hM : missingMatrixCoords p with
          | nil => rw [hM] at hMissMem; cases hMissMem
          | cons _ _ => rfl

theorem evalMatrixParityProbe_rejects_failing_cell
    (p : MatrixParityProbe) (cell : MatrixCell)
    (hCell : cell ∈ p.cells) (hFail : cell.passed = false) :
    (evalMatrixParityProbe p).isPassed = false := by
  have hBadMem : cell ∈ failingMatrixCells p :=
    List.mem_filter.mpr ⟨hCell, by simp [hFail]⟩
  unfold evalMatrixParityProbe
  cases p.axes.isEmpty with
  | true => rfl
  | false =>
      cases p.axes.any (fun ax => ax.2.length < 2) with
      | true => rfl
      | false =>
          cases missingMatrixCoords p with
          | cons _ _ => rfl
          | nil =>
              cases hF : failingMatrixCells p with
              | nil => rw [hF] at hBadMem; cases hBadMem
              | cons _ _ => rfl

theorem evalCrossTableAndMatrix_rejects_empty (targetName : String) :
    (evalCrossTableAndMatrix targetName [] []).isPassed = false := by
  simp [evalCrossTableAndMatrix, Verdict.isPassed]

private theorem evalCrossTableAndMatrix_checkMX_rejects_mem_fail
    (ctProbes : List CrossTableProbe) (mxProbes : List MatrixParityProbe)
    (checkedKeys : Nat) :
    ∀ (rem : List MatrixParityProbe) (acc : Nat) (mp : MatrixParityProbe),
      mp ∈ rem →
      (evalMatrixParityProbe mp).isPassed = false →
      (evalCrossTableAndMatrix.checkCT.checkMX ctProbes mxProbes checkedKeys rem acc).isPassed = false
  | [], _, _, hMem, _ => by cases hMem
  | hd :: rest, acc, mp, hMem, hFail => by
      unfold evalCrossTableAndMatrix.checkCT.checkMX
      cases List.mem_cons.mp hMem with
      | inl hEq =>
          subst hEq
          cases hV : evalMatrixParityProbe mp with
          | passed _ => rw [hV] at hFail; cases hFail
          | refuted _ _ => rfl
          | vacuous _ => rfl
          | translatorTrap _ _ => rfl
          | openGap _ => rfl
          | rejected _ _ _ => rfl
      | inr hTail =>
          cases evalMatrixParityProbe hd with
          | passed _ =>
              exact evalCrossTableAndMatrix_checkMX_rejects_mem_fail ctProbes mxProbes
                checkedKeys rest (acc + hd.cells.length) mp hTail hFail
          | refuted _ _ => rfl
          | vacuous _ => rfl
          | translatorTrap _ _ => rfl
          | openGap _ => rfl
          | rejected _ _ _ => rfl

private theorem evalCrossTableAndMatrix_checkCT_rejects_mem_violation
    (ctProbes : List CrossTableProbe) (mxProbes : List MatrixParityProbe) :
    ∀ (rem : List CrossTableProbe) (acc : Nat) (cp : CrossTableProbe),
      cp ∈ rem →
      findCrossTableViolations cp ≠ [] →
      (evalCrossTableAndMatrix.checkCT ctProbes mxProbes rem acc).isPassed = false
  | [], _, _, hMem, _ => by cases hMem
  | hd :: rest, acc, cp, hMem, hViol => by
      unfold evalCrossTableAndMatrix.checkCT
      cases List.mem_cons.mp hMem with
      | inl hEq =>
          subst hEq
          cases cp.leftEntries.isEmpty with
          | true => rfl
          | false =>
              cases hV : findCrossTableViolations cp with
              | nil => exact False.elim (hViol hV)
              | cons _ _ => rfl
      | inr hTail =>
          cases hd.leftEntries.isEmpty with
          | true => rfl
          | false =>
              cases findCrossTableViolations hd with
              | cons _ _ => rfl
              | nil =>
                  exact evalCrossTableAndMatrix_checkCT_rejects_mem_violation
                    ctProbes mxProbes rest (acc + hd.leftEntries.length) cp hTail hViol

private theorem evalCrossTableAndMatrix_checkCT_rejects_mx_fail
    (ctProbes : List CrossTableProbe) (mxProbes : List MatrixParityProbe) :
    ∀ (rem : List CrossTableProbe) (acc : Nat) (mp : MatrixParityProbe),
      mp ∈ mxProbes →
      (evalMatrixParityProbe mp).isPassed = false →
      (evalCrossTableAndMatrix.checkCT ctProbes mxProbes rem acc).isPassed = false
  | [], acc, mp, hMem, hFail =>
      evalCrossTableAndMatrix_checkMX_rejects_mem_fail ctProbes mxProbes acc mxProbes 0 mp hMem hFail
  | hd :: rest, acc, mp, hMem, hFail => by
      unfold evalCrossTableAndMatrix.checkCT
      cases hd.leftEntries.isEmpty with
      | true => rfl
      | false =>
          cases findCrossTableViolations hd with
          | cons _ _ => rfl
          | nil =>
              exact evalCrossTableAndMatrix_checkCT_rejects_mx_fail
                ctProbes mxProbes rest (acc + hd.leftEntries.length) mp hMem hFail

/-- **Cross-Table Drift Detection Theorem**: any disallowed `(leftVal, rightVal)`
pair in any `CrossTableProbe` fails closed. -/
theorem evalCrossTableAndMatrix_rejects_disallowed_pair
    (targetName : String)
    (ctProbes : List CrossTableProbe) (mxProbes : List MatrixParityProbe)
    (cp : CrossTableProbe) (k lv rv : String)
    (hMem : cp ∈ ctProbes)
    (hLeft : (k, lv) ∈ cp.leftEntries)
    (hRight : lookupTag? cp.rightEntries k = some rv)
    (hBad : cp.allowedPairs.contains (lv, rv) = false) :
    (evalCrossTableAndMatrix targetName ctProbes mxProbes).isPassed = false := by
  unfold evalCrossTableAndMatrix
  cases hEmp : (ctProbes.isEmpty && mxProbes.isEmpty) with
  | true => rfl
  | false =>
      exact evalCrossTableAndMatrix_checkCT_rejects_mem_violation ctProbes mxProbes
        ctProbes 0 cp hMem
        (findCrossTableViolations_nonempty_of_disallowed cp k lv rv hLeft hRight hBad)

/-- **Cartesian Completeness Theorem**: any omitted flag/configuration coordinate
in any `MatrixParityProbe` fails closed. -/
theorem evalCrossTableAndMatrix_rejects_incomplete_cartesian
    (targetName : String)
    (ctProbes : List CrossTableProbe) (mxProbes : List MatrixParityProbe)
    (mp : MatrixParityProbe) (coord : List (String × String))
    (hMem : mp ∈ mxProbes)
    (hCoord : coord ∈ cartesianAssignments mp.axes)
    (hMissing : (mp.cells.any fun cell => cell.assignment == coord) = false) :
    (evalCrossTableAndMatrix targetName ctProbes mxProbes).isPassed = false := by
  unfold evalCrossTableAndMatrix
  cases hEmp : (ctProbes.isEmpty && mxProbes.isEmpty) with
  | true => rfl
  | false =>
      exact evalCrossTableAndMatrix_checkCT_rejects_mx_fail ctProbes mxProbes
        ctProbes 0 mp hMem
        (evalMatrixParityProbe_rejects_missing_coord mp coord hCoord hMissing)

/-- **Matrix Parity Disproof Theorem**: any failing cell in any
`MatrixParityProbe` fails closed. -/
theorem evalCrossTableAndMatrix_rejects_failing_matrix_cell
    (targetName : String)
    (ctProbes : List CrossTableProbe) (mxProbes : List MatrixParityProbe)
    (mp : MatrixParityProbe) (cell : MatrixCell)
    (hMem : mp ∈ mxProbes)
    (hCell : cell ∈ mp.cells) (hFail : cell.passed = false) :
    (evalCrossTableAndMatrix targetName ctProbes mxProbes).isPassed = false := by
  unfold evalCrossTableAndMatrix
  cases hEmp : (ctProbes.isEmpty && mxProbes.isEmpty) with
  | true => rfl
  | false =>
      exact evalCrossTableAndMatrix_checkCT_rejects_mx_fail ctProbes mxProbes
        ctProbes 0 mp hMem
        (evalMatrixParityProbe_rejects_failing_cell mp cell hCell hFail)

end LeanPoo.Challenge
