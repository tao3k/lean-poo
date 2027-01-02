import LeanPoo.Verification.Conformance
import LeanPoo.Verification.SourceMutation
import LeanPoo.Verification.ProbeAttestation
import LeanPoo.Functional.EmpiricalRefutation

/-!
  Real-Code Receipt Bridge & Bidirectional Lean ↔ Suite Cross-Audit
  (`LeanPoo.Verification.ReceiptBridge`).

  Closes the last gap between Lean 4 real-code contracts (`CodeSubject`,
  `RefutationReceipt`, `ObjectContract.refineWithCodeRefutation`) and live
  executable verification (`leanpoo-verify --refute-suite`):

  1. **Lean `code_subject` & `def_live_receipt` Parser (`parseLeanCodeSubjects`)**:
     Deterministically parses real `code_subject ...` and `def_live_receipt ...`
     declarations from any Lean 4 source file while ignoring line and block
     comments.
  2. **Bidirectional Cross-Audit (`auditDeclaredSubjects`)**:
     Mechanically verifies with kernel-proved soundness theorems (`0 sorryAx`,
     `0 native_decide`) that:
     - Every Lean `code_subject` / `def_live_receipt` maps to a live entry in
       `refutation-suite.json` and vice versa (zero paper-only subjects, zero
       uncertified suite targets).
     - Every production source file matches bidirectionally between Lean and
       the live suite manifest.
     - Every declared source file, `.qnt` spec, and executable oracle exists on
       disk with a non-empty content hash.
     - In strict digest mode (default), placeholder strings (`"live-sha"`,
       `"placeholder"`, `"todo"`, etc.) and stale/drifted digests are rejected.
  3. **Deterministic Live Receipt Emission (`renderLiveReceiptsModule`)**:
     Emits a compact, Scheme-styled, kernel-verifiable Lean 4 receipt module
     using `def_live_receipt` populated with exact live 128-bit content digests
     from disk and O(1)-memory compositional admission theorems — written
     atomically only when changed so `.olean` caches stay warm across runs.
-/

namespace LeanPoo.Verification

open LeanPoo.Quint
open LeanPoo.Functional.EmpiricalRefutation

/-! ## 1. Pure Lexer & Parser for Scheme-Style Lean `code_subject` Declarations -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- A `code_subject` declaration extracted from a Lean 4 source file. -/
structure DeclaredCodeSubject where
  moduleId : String
  sourceFiles : List (String × String)
  specFile : String × String
  oracleFile : String × String
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
private inductive BridgeTok where
  | str (val : String)
  | word (val : String)
  | lbracket
  | rbracket
  | lparen
  | rparen
  | comma

private def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == ':' || c == '@' || c == '-' || c == '.'

private partial def skipLineComment : List Char → List Char
  | [] => []
  | '\n' :: rest => rest
  | _ :: rest => skipLineComment rest

private partial def skipBlockComment (depth : Nat) : List Char → List Char
  | [] => []
  | '/' :: '-' :: rest => skipBlockComment (depth + 1) rest
  | '-' :: '/' :: rest =>
      if depth <= 1 then rest else skipBlockComment (depth - 1) rest
  | _ :: rest => skipBlockComment depth rest

private partial def lexStringLit (acc : List Char) : List Char → String × List Char
  | [] => (String.ofList acc.reverse, [])
  | '\\' :: '"' :: rest => lexStringLit ('"' :: acc) rest
  | '\\' :: '\\' :: rest => lexStringLit ('\\' :: acc) rest
  | '\\' :: 'n' :: rest => lexStringLit ('\n' :: acc) rest
  | '\\' :: 't' :: rest => lexStringLit ('\t' :: acc) rest
  | '"' :: rest => (String.ofList acc.reverse, rest)
  | c :: rest => lexStringLit (c :: acc) rest

private partial def lexWord (acc : List Char) : List Char → String × List Char
  | c :: rest =>
      if isWordChar c then lexWord (c :: acc) rest
      else (String.ofList acc.reverse, c :: rest)
  | [] => (String.ofList acc.reverse, [])

private partial def lexLeanSource (acc : List BridgeTok) : List Char → List BridgeTok
  | [] => acc.reverse
  | '-' :: '-' :: rest => lexLeanSource acc (skipLineComment rest)
  | '/' :: '-' :: rest => lexLeanSource acc (skipBlockComment 1 rest)
  | '"' :: rest =>
      let (s, rest') := lexStringLit [] rest
      lexLeanSource (.str s :: acc) rest'
  | '[' :: rest => lexLeanSource (.lbracket :: acc) rest
  | ']' :: rest => lexLeanSource (.rbracket :: acc) rest
  | '(' :: rest => lexLeanSource (.lparen :: acc) rest
  | ')' :: rest => lexLeanSource (.rparen :: acc) rest
  | ',' :: rest => lexLeanSource (.comma :: acc) rest
  | c :: rest =>
      if c.isWhitespace then
        lexLeanSource acc rest
      else if isWordChar c then
        let (w, rest') := lexWord [c] rest
        lexLeanSource (.word w :: acc) rest'
      else
        lexLeanSource acc rest

private def parseAtPair : List BridgeTok → Option ((String × String) × List BridgeTok)
  | .lparen :: .str p :: .word "@@" :: .str d :: .rparen :: rest => some ((p, d), rest)
  | .str p :: .word "@@" :: .str d :: rest => some ((p, d), rest)
  | .lparen :: .str p :: .comma :: .str d :: .rparen :: rest => some ((p, d), rest)
  | _ => none

private partial def parseAtPairList (acc : List (String × String)) :
    List BridgeTok → Option (List (String × String) × List BridgeTok)
  | .rbracket :: rest => some (acc.reverse, rest)
  | .comma :: rest => parseAtPairList acc rest
  | toks =>
      match parseAtPair toks with
      | some (pair, rest) => parseAtPairList (pair :: acc) rest
      | none => none

private def parseOneCodeSubject (toks : List BridgeTok) :
    Option (DeclaredCodeSubject × List BridgeTok) :=
  match toks with
  | .str modId :: .word "sources:" :: .lbracket :: rest1 =>
      match parseAtPairList [] rest1 with
      | some (srcs, .word "spec:" :: rest2) =>
          match parseAtPair rest2 with
          | some (sp, .word "oracle:" :: rest3) =>
              match parseAtPair rest3 with
              | some (orac, rest4) =>
                  some ({ moduleId := modId
                          sourceFiles := srcs
                          specFile := sp
                          oracleFile := orac }, rest4)
              | none => none
          | _ => none
      | _ => none
  | _ => none

private partial def scanCodeSubjects (acc : List DeclaredCodeSubject) :
    List BridgeTok → List DeclaredCodeSubject
  | [] => acc.reverse
  | .word "code_subject" :: rest =>
      match parseOneCodeSubject rest with
      | some (subj, rest') => scanCodeSubjects (subj :: acc) rest'
      | none => scanCodeSubjects acc rest
  | .word "def_live_receipt" :: .word _ :: rest =>
      match parseOneCodeSubject rest with
      | some (subj, rest') => scanCodeSubjects (subj :: acc) rest'
      | none => scanCodeSubjects acc rest
  | _ :: rest => scanCodeSubjects acc rest

/-- Parse all Scheme-style `code_subject` and `def_live_receipt` declarations
from a Lean 4 source file. -/
def parseLeanCodeSubjects (source : String) : List DeclaredCodeSubject :=
  scanCodeSubjects [] (lexLeanSource [] source.toList)

/-! ## 2. Bidirectional Cross-Audit Engine & Kernel Soundness Theorems -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Structured cross-audit diagnostics between Lean `code_subject` contracts,
real files on disk, and live `refutation-suite.json` entries. -/
inductive CrossAuditIssue where
  | emptyDeclaredSubjects
  | missingSuiteTarget (moduleId specPath oraclePath : String)
  | uncoveredSuiteTarget (targetName specPath : String)
  | missingSourceInSuite (moduleId sourcePath : String)
  | missingSourceInLean (moduleId sourcePath : String)
  | missingDiskFile (moduleId path : String)
  | placeholderDigest (moduleId path digest : String)
  | digestMismatch (moduleId path declaredDigest liveDigest : String)
  deriving BEq, Repr

/-- Detect placeholder / non-cryptographic digest strings that violate
strict real-code binding. -/
def isPlaceholderDigest (digest : String) : Bool :=
  let norm := digest.trimAscii.toString.toLower
  norm.isEmpty ||
    ["live-sha", "placeholder", "todo", "tbd", "unknown", "fake", "stub", "dummy"].contains norm

/-- Look up the live content digest of a relative file path. -/
def lookupDiskDigest (diskDigests : List (String × String)) (path : String) : Option String :=
  (diskDigests.find? fun kv => kv.1 == path).map Prod.snd

/-- Canonical oracle path extracted from a `RefuteSuiteEntry` (SSOT: `RefuteSuiteEntry.oracleRelPath`). -/
def entryOraclePath (e : RefuteSuiteEntry) : String :=
  e.oracleRelPath

/-- Audit a single `(path, declaredDigest)` binding against real disk digests. -/
def auditFileBinding (moduleId path declaredDigest : String)
    (diskDigests : List (String × String)) (strictDigests : Bool := true) :
    List CrossAuditIssue :=
  match lookupDiskDigest diskDigests path with
  | none => [.missingDiskFile moduleId path]
  | some liveDigest =>
      if liveDigest.isEmpty then
        [.missingDiskFile moduleId path]
      else if strictDigests then
        if isPlaceholderDigest declaredDigest then
          [.placeholderDigest moduleId path declaredDigest]
        else if declaredDigest != liveDigest then
          [.digestMismatch moduleId path declaredDigest liveDigest]
        else
          []
      else
        []

/-- Find the live `RefuteSuiteEntry` matching a declared Lean `code_subject`
by its real `(specPath, oraclePath)` pair. -/
def findMatchingSuiteEntry (d : DeclaredCodeSubject) (entries : List RefuteSuiteEntry) :
    Option RefuteSuiteEntry :=
  entries.find? fun e => e.specPath == d.specFile.1 && entryOraclePath e == d.oracleFile.1

/-- Audit one declared Lean `code_subject` against the suite manifest and disk digests. -/
def auditOneDeclaredSubject (d : DeclaredCodeSubject) (entries : List RefuteSuiteEntry)
    (diskDigests : List (String × String)) (strictDigests : Bool := true) :
    List CrossAuditIssue :=
  let fileIssues :=
    (d.sourceFiles.flatMap fun kv => auditFileBinding d.moduleId kv.1 kv.2 diskDigests strictDigests) ++
    auditFileBinding d.moduleId d.specFile.1 d.specFile.2 diskDigests strictDigests ++
    auditFileBinding d.moduleId d.oracleFile.1 d.oracleFile.2 diskDigests strictDigests
  let suiteIssues :=
    match findMatchingSuiteEntry d entries with
    | none => [.missingSuiteTarget d.moduleId d.specFile.1 d.oracleFile.1]
    | some e =>
        let missingInSuite :=
          d.sourceFiles.filterMap fun kv =>
            if e.sourceFiles.contains kv.1 then none
            else some (.missingSourceInSuite d.moduleId kv.1)
        let missingInLean :=
          e.sourceFiles.filterMap fun sf =>
            if d.sourceFiles.any (fun kv => kv.1 == sf) then none
            else some (.missingSourceInLean d.moduleId sf)
        missingInSuite ++ missingInLean
  fileIssues ++ suiteIssues

/-- Full bidirectional cross-audit between Lean `code_subject` declarations,
live `refutation-suite.json` entries, and real file digests on disk. -/
def auditDeclaredSubjects (declared : List DeclaredCodeSubject)
    (entries : List RefuteSuiteEntry) (diskDigests : List (String × String))
    (strictDigests : Bool := true) : List CrossAuditIssue :=
  if declared.isEmpty then
    [.emptyDeclaredSubjects]
  else
    let declaredIssues :=
      declared.flatMap fun d => auditOneDeclaredSubject d entries diskDigests strictDigests
    let uncoveredIssues :=
      entries.filterMap fun e =>
        if declared.any (fun d => d.specFile.1 == e.specPath && d.oracleFile.1 == entryOraclePath e) then
          none
        else
          some (.uncoveredSuiteTarget e.name e.specPath)
    declaredIssues ++ uncoveredIssues

/-! ### Kernel-Proved Cross-Audit Soundness Theorems -/

theorem audit_rejects_empty_declared (entries : List RefuteSuiteEntry)
    (diskDigests : List (String × String)) (strictDigests : Bool) :
    CrossAuditIssue.emptyDeclaredSubjects ∈
      auditDeclaredSubjects [] entries diskDigests strictDigests := by
  simp [auditDeclaredSubjects]

theorem auditFileBinding_rejects_missing_disk (moduleId path declaredDigest : String)
    (diskDigests : List (String × String)) (strictDigests : Bool)
    (hMiss : lookupDiskDigest diskDigests path = none) :
    CrossAuditIssue.missingDiskFile moduleId path ∈
      auditFileBinding moduleId path declaredDigest diskDigests strictDigests := by
  simp [auditFileBinding, hMiss]

theorem auditFileBinding_rejects_placeholder_digest (moduleId path declaredDigest liveDigest : String)
    (diskDigests : List (String × String))
    (hFound : lookupDiskDigest diskDigests path = some liveDigest)
    (hNonEmpty : liveDigest.isEmpty = false)
    (hPlaceholder : isPlaceholderDigest declaredDigest = true) :
    CrossAuditIssue.placeholderDigest moduleId path declaredDigest ∈
      auditFileBinding moduleId path declaredDigest diskDigests true := by
  simp [auditFileBinding, hFound, hNonEmpty, hPlaceholder]

theorem auditFileBinding_rejects_digest_mismatch (moduleId path declaredDigest liveDigest : String)
    (diskDigests : List (String × String))
    (hFound : lookupDiskDigest diskDigests path = some liveDigest)
    (hNonEmpty : liveDigest.isEmpty = false)
    (hNotPlaceholder : isPlaceholderDigest declaredDigest = false)
    (hDrift : declaredDigest ≠ liveDigest) :
    CrossAuditIssue.digestMismatch moduleId path declaredDigest liveDigest ∈
      auditFileBinding moduleId path declaredDigest diskDigests true := by
  have hNe : (declaredDigest != liveDigest) = true := by
    simp [bne_iff_ne, hDrift]
  simp [auditFileBinding, hFound, hNonEmpty, hNotPlaceholder, hNe]

theorem audit_rejects_missing_suite_target (d : DeclaredCodeSubject)
    (declared : List DeclaredCodeSubject) (entries : List RefuteSuiteEntry)
    (diskDigests : List (String × String)) (strictDigests : Bool)
    (hMem : d ∈ declared) (hNoMatch : findMatchingSuiteEntry d entries = none) :
    CrossAuditIssue.missingSuiteTarget d.moduleId d.specFile.1 d.oracleFile.1 ∈
      auditDeclaredSubjects declared entries diskDigests strictDigests := by
  have hNonEmpty : declared.isEmpty = false := by
    cases declared with
    | nil => cases hMem
    | cons _ _ => rfl
  unfold auditDeclaredSubjects
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_flatMap]
  left
  refine ⟨d, hMem, ?_⟩
  simp [auditOneDeclaredSubject, hNoMatch]

theorem audit_rejects_uncovered_suite_target (e : RefuteSuiteEntry)
    (declared : List DeclaredCodeSubject) (entries : List RefuteSuiteEntry)
    (diskDigests : List (String × String)) (strictDigests : Bool)
    (hNonEmpty : declared.isEmpty = false) (hMem : e ∈ entries)
    (hUncovered : declared.any
      (fun d => d.specFile.1 == e.specPath && d.oracleFile.1 == entryOraclePath e) = false) :
    CrossAuditIssue.uncoveredSuiteTarget e.name e.specPath ∈
      auditDeclaredSubjects declared entries diskDigests strictDigests := by
  unfold auditDeclaredSubjects
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_filterMap]
  right
  exact ⟨e, hMem, by simp [hUncovered]⟩

theorem audit_rejects_missing_source_in_suite (d : DeclaredCodeSubject) (e : RefuteSuiteEntry)
    (src : String × String) (declared : List DeclaredCodeSubject)
    (entries : List RefuteSuiteEntry) (diskDigests : List (String × String))
    (strictDigests : Bool)
    (hMemD : d ∈ declared) (hMatch : findMatchingSuiteEntry d entries = some e)
    (hMemSrc : src ∈ d.sourceFiles) (hNotInSuite : e.sourceFiles.contains src.1 = false) :
    CrossAuditIssue.missingSourceInSuite d.moduleId src.1 ∈
      auditDeclaredSubjects declared entries diskDigests strictDigests := by
  have hNonEmpty : declared.isEmpty = false := by
    cases declared with
    | nil => cases hMemD
    | cons _ _ => rfl
  unfold auditDeclaredSubjects
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_flatMap]
  left
  refine ⟨d, hMemD, ?_⟩
  unfold auditOneDeclaredSubject
  simp only [hMatch, List.mem_append, List.mem_filterMap]
  right; left
  exact ⟨src, hMemSrc, by simp only [hNotInSuite, Bool.false_eq_true, ↓reduceIte]⟩

theorem audit_rejects_missing_source_in_lean (d : DeclaredCodeSubject) (e : RefuteSuiteEntry)
    (sf : String) (declared : List DeclaredCodeSubject)
    (entries : List RefuteSuiteEntry) (diskDigests : List (String × String))
    (strictDigests : Bool)
    (hMemD : d ∈ declared) (hMatch : findMatchingSuiteEntry d entries = some e)
    (hMemSf : sf ∈ e.sourceFiles) (hNotInLean : d.sourceFiles.any (fun kv => kv.1 == sf) = false) :
    CrossAuditIssue.missingSourceInLean d.moduleId sf ∈
      auditDeclaredSubjects declared entries diskDigests strictDigests := by
  have hNonEmpty : declared.isEmpty = false := by
    cases declared with
    | nil => cases hMemD
    | cons _ _ => rfl
  unfold auditDeclaredSubjects
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_flatMap]
  left
  refine ⟨d, hMemD, ?_⟩
  unfold auditOneDeclaredSubject
  simp only [hMatch, List.mem_append, List.mem_filterMap]
  right; right
  exact ⟨sf, hMemSf, by simp [hNotInLean]⟩

/-! ## 3. Deterministic Live Lean Receipt Module Renderer -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- One verified live target record ready to be emitted into a Lean 4 receipt module. -/
structure LiveReceiptRecord where
  targetName : String
  subject : CodeSubject
  targetDigest : String
  traceCount : Nat
  killCount : Nat
  attestedProbes : List AdversarialProbe := []
  deriving BEq, Repr

private def escapeLeanStr (s : String) : String :=
  let s1 := s.replace "\\" "\\\\"
  s1.replace "\"" "\\\""

private def renderProbeExpr (p : AdversarialProbe) : String :=
  let idEsc := escapeLeanStr p.probeId
  match p.kind, p.expectedRejection with
  | .differentialTrace, false => s!"conformanceProbe \"{idEsc}\""
  | .faultInjection, true => s!"faultKillProbe \"{idEsc}\""
  | .boundaryOverflow, true => s!"boundaryKillProbe \"{idEsc}\""
  | .permutationInvariance, true => s!"permutationKillProbe \"{idEsc}\""
  | .concurrentInterleaving, true => s!"concurrencyKillProbe \"{idEsc}\""
  | .goalDirectedAttack, false => s!"goalAttackProbe \"{idEsc}\""
  | .backwardRefutation, true => s!"backwardRefuteProbe \"{idEsc}\""
  | .backwardRefutation, false => s!"backwardReachProbe \"{idEsc}\""
  | .optimizationRefinement, true => s!"optimizationRefuteProbe \"{idEsc}\""
  | .optimizationRefinement, false => s!"optimizationEquivProbe \"{idEsc}\""
  | .algebraicLaw, true => s!"algebraicLawRefuteProbe \"{idEsc}\""
  | .algebraicLaw, false => s!"algebraicLawHoldProbe \"{idEsc}\""
  | .theoreticalBound, true => s!"theoreticalBoundRefuteProbe \"{idEsc}\""
  | .theoreticalBound, false => s!"theoreticalBoundHoldProbe \"{idEsc}\""
  | k, r => s!"\{ probeId := \"{idEsc}\", kind := .{reprStr k}, expectedRejection := {r} }"

private def renderOneReceiptBlock (r : LiveReceiptRecord) : String :=
  let ident := sanitizeLeanIdent r.targetName
  let srcLines :=
    r.subject.sourceFiles.map fun (p, d) =>
      s!"\"{escapeLeanStr p}\" @@ \"{escapeLeanStr d}\""
  let srcList := "[" ++ String.intercalate ", " srcLines ++ "]"
  let sp := s!"(\"{escapeLeanStr r.subject.specFile.1}\" @@ \"{escapeLeanStr r.subject.specFile.2}\")"
  let orac := s!"(\"{escapeLeanStr r.subject.oracleFile.1}\" @@ \"{escapeLeanStr r.subject.oracleFile.2}\")"
  let baseProbes : List AdversarialProbe :=
    [ { probeId := s!"{r.targetName}:itf-conformance", kind := .differentialTrace, expectedRejection := false }
    , { probeId := s!"{r.targetName}:non-vacuity-fault-kill", kind := .faultInjection, expectedRejection := true } ]
  let extraLive := r.attestedProbes.filter fun p =>
    !baseProbes.any (fun bp => bp.probeId == p.probeId)
  let allProbeExprs := (baseProbes ++ extraLive).map renderProbeExpr
  let probesLine := "[" ++ String.intercalate ", " allProbeExprs ++ "]"
  s!"def_live_receipt {ident} \"{escapeLeanStr r.subject.moduleId}\" sources: {srcList} spec: {sp} oracle: {orac} digest: \"{escapeLeanStr r.targetDigest}\" probes: {probesLine}"

/-- Render a self-contained, warning-free Lean 4 live receipt module with real
content digests and compositional O(1)-memory kernel admission theorems. -/
def renderLiveReceiptsModule (ns : String) (spdxHeader : Bool)
    (records : List LiveReceiptRecord) : String :=
  let header : List String :=
    if spdxHeader then
      [ "-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors"
      , "-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later"
      , "--" ]
    else
      []
  let preamble := header ++
    [ "-- Machine-generated live real-code refutation receipts."
    , "-- Regenerate via `leanpoo-verify --refute-suite ... --emit-receipts ...`."
    , ""
    , "import LeanPoo.Functional.EmpiricalRefutation"
    , "import LeanPoo.Object.CodeBoundModule"
    , "import LeanPoo.Object.CodeContractSyntax"
    , ""
    , s!"namespace {ns}"
    , ""
    , "open LeanPoo.Functional.EmpiricalRefutation"
    , "open LeanPoo.Object"
    , "open LeanPoo.Object.CodeContractSyntax"
    , "" ]
  let blocks := records.map renderOneReceiptBlock
  let idents := records.map fun r => sanitizeLeanIdent r.targetName
  let subjNames := idents.map fun i => s!"{i}Subject"
  let entryNames := idents.map fun i => s!"{i}Entry"
  let subjThms := idents.map fun i => s!"{i}_subject_bound"
  let entryThms := idents.map fun i => s!"{i}_entry_admitted"
  let rec balList (xs : List String) : String :=
    if xs.length <= 16 then "[ " ++ String.intercalate ", " xs ++ " ]"
    else let m := xs.length / 2; s!"({balList (xs.take m)} ++ {balList (xs.drop m)})"
  termination_by xs.length
  decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)
  let rec balProof (ts : List String) : String :=
    if ts.length <= 16 then ts.foldr (fun t a => s!"list_all_cons_true {t} ({a})") "list_all_nil_true"
    else let m := ts.length / 2; s!"list_all_append_true ({balProof (ts.take m)}) ({balProof (ts.drop m)})"
  termination_by ts.length
  decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)
  let summary :=
    [ ""
    , "def allLiveSubjects : List CodeSubject :="
    , "  " ++ balList subjNames
    , ""
    , "def allLiveEntries : List CodeBoundEntry :="
    , "  " ++ balList entryNames
    , ""
    , "theorem all_live_subjects_bound :"
    , "    allLiveSubjects.all CodeSubject.boundToRealCode = true :="
    , "  " ++ balProof subjThms
    , ""
    , "theorem all_live_entries_admitted :"
    , "    allLiveEntries.all CodeBoundEntry.admitted = true :="
    , "  " ++ balProof entryThms
    , ""
    , s!"end {ns}"
    , "" ]
  String.intercalate "\n" preamble ++
    String.intercalate "\n" blocks ++ "\n" ++
    String.intercalate "\n" summary

/-! ## 4. IO Cross-Audit & Bridge CLI Entrypoints -/

private def formatAuditIssue : CrossAuditIssue → String
  | .emptyDeclaredSubjects =>
      "[CODE-CONTRACT-AUDIT] empty_declared_subjects=true"
  | .missingSuiteTarget m sp orac =>
      s!"[CODE-CONTRACT-AUDIT] missing_suite_target module={m} spec={sp} oracle={orac}"
  | .uncoveredSuiteTarget name sp =>
      s!"[CODE-CONTRACT-AUDIT] uncovered_suite_target target={name} spec={sp}"
  | .missingSourceInSuite m p =>
      s!"[CODE-CONTRACT-AUDIT] missing_source_in_suite module={m} source={p}"
  | .missingSourceInLean m p =>
      s!"[CODE-CONTRACT-AUDIT] missing_source_in_lean module={m} source={p}"
  | .missingDiskFile m p =>
      s!"[CODE-CONTRACT-AUDIT] missing_disk_file module={m} path={p}"
  | .placeholderDigest m p d =>
      s!"[CODE-CONTRACT-AUDIT] placeholder_digest module={m} path={p} digest={d}"
  | .digestMismatch m p decl live =>
      s!"[CODE-CONTRACT-AUDIT] digest_mismatch module={m} path={p} declared={decl.take 12} live={live.take 12}"

private def writeFileIfChangedAtomic (dst : System.FilePath) (content : String) : IO Bool := do
  if ← dst.pathExists then
    let existing ← IO.FS.readFile dst
    if existing == content then
      return false
  if let some parent := dst.parent then
    IO.FS.createDirAll parent
  let pid ← IO.Process.getPID
  let tmp := System.FilePath.mk s!"{dst.toString}.tmp-{pid}"
  IO.FS.writeFile tmp content
  IO.FS.rename tmp dst
  pure true

private def collectDiskDigestsForAudit (root : System.FilePath)
    (declared : List DeclaredCodeSubject) (entries : List RefuteSuiteEntry) :
    IO (List (String × String)) := do
  let mut plainPaths : List String := []
  let mut oraclePaths : List String := []
  let addPath (ps : List String) (p : String) : List String :=
    if ps.contains p then ps else ps ++ [p]
  for d in declared do
    for (p, _) in d.sourceFiles do
      plainPaths := addPath plainPaths p
    plainPaths := addPath plainPaths d.specFile.1
    oraclePaths := addPath oraclePaths d.oracleFile.1
  for e in entries do
    for p in e.sourceFiles do
      plainPaths := addPath plainPaths p
    plainPaths := addPath plainPaths e.specPath
    oraclePaths := addPath oraclePaths (entryOraclePath e)
  let mut out : List (String × String) := []
  for p in plainPaths do
    if !oraclePaths.contains p then
      if let some h ← hashFileIfExists (resolveUnderRoot root p) then
        out := out ++ [(p, h)]
  for p in oraclePaths do
    if let some h ← hashOracleWithIncludes (resolveUnderRoot root p) then
      out := out ++ [(p, h)]
  pure out

/-- Run the bidirectional Lean ↔ `refutation-suite.json` ↔ disk cross-audit. -/
def runCodeContractCrossAudit (root : System.FilePath) (leanFile manifestPath : String)
    (strictDigests : Bool := true) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let leanTxt ← IO.FS.readFile (resolveUnderRoot root leanFile)
  let declared := parseLeanCodeSubjects leanTxt
  let entries ←
    match ← loadRefuteSuiteManifestProtoIO root manifestPath with
    | .ok m => pure m.entries
    | .error err =>
        IO.eprintln s!"[REFUTATION-MANIFEST-ERROR] manifest={manifestPath} err={err}"
        return 1
  let diskDigests ← collectDiskDigestsForAudit root declared entries
  let issues := auditDeclaredSubjects declared entries diskDigests strictDigests
  for iss in issues do
    IO.eprintln (formatAuditIssue iss)
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_CODE_CONTRACT_AUDIT_SUMMARY lean={leanFile} declared={declared.length} suite={entries.length} strict_digests={strictDigests} issues={issues.length} elapsed_ms={elapsed}"
  pure (if issues.isEmpty then 0 else 1)

private partial def collectLeanFilesRec (dir : System.FilePath) : IO (List System.FilePath) := do
  if !(← dir.pathExists) then
    return []
  let entries ← dir.readDir
  let mut out : List System.FilePath := []
  for de in entries do
    if de.fileName.startsWith "." then
      continue
    let m ← de.path.metadata
    if m.type == .dir then
      let sub ← collectLeanFilesRec de.path
      out := out ++ sub
    else if de.fileName.endsWith ".lean" then
      out := out ++ [de.path]
  pure out

/-- Recursively audit a domain Lean proof directory (`--audit-proof-dir`),
enforcing bidirectional coupling between `manifestPath` and non-excluded domain
proof files (zero unbound suite targets, zero dangling domain bindings, and
optional `--require-theorem-witness` enforcement for `proves: [...]`). -/
def runDomainProofBindingAudit (root : System.FilePath) (proofDir manifestPath : String)
    (excludePaths : List String := []) (requireWitness : Bool := false) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let entries ←
    match ← loadRefuteSuiteManifestProtoIO root manifestPath with
    | .ok m => pure m.entries
    | .error err =>
        IO.eprintln s!"[REFUTATION-MANIFEST-ERROR] manifest={manifestPath} err={err}"
        return 1
  let targetNames := entries.map RefuteSuiteEntry.name
  let scanRoot := resolveUnderRoot root proofDir
  let allFiles ← collectLeanFilesRec scanRoot
  let excludedFull := excludePaths.map fun p => (resolveUnderRoot root p).toString
  let mut bindings : List (String × DomainProofBinding) := []
  let mut boundFileCount : Nat := 0
  for fp in allFiles do
    let s := fp.toString
    if excludedFull.contains s then
      continue
    let txt ← IO.FS.readFile fp
    let found := parseDomainProofBindings txt
    if !found.isEmpty then
      boundFileCount := boundFileCount + 1
      for b in found do
        bindings := bindings ++ [(s, b)]
  let issues := auditDomainProofBindings targetNames bindings requireWitness
  let witnessedCount := (bindings.filter fun pb => pb.2.hasTheoremWitness).length
  for iss in issues do
    match iss with
    | .unboundSuiteTarget t expected =>
        IO.eprintln s!"[PROOF-BINDING-AUDIT] unbound_suite_target target={t} expected_entry={expected}"
    | .danglingDomainBinding fp decl ref =>
        IO.eprintln s!"[PROOF-BINDING-AUDIT] dangling_domain_binding file={fp} decl={decl} entry={ref}"
    | .missingTheoremWitness fp decl ref =>
        IO.eprintln s!"[PROOF-BINDING-AUDIT] missing_theorem_witness file={fp} decl={decl} entry={ref}"
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"LEANPOO_PROOF_BINDING_AUDIT_SUMMARY dir={proofDir} files_scanned={allFiles.length} bound_files={boundFileCount} bindings={bindings.length} theorem_backed={witnessedCount} targets={targetNames.length} issues={issues.length} elapsed_ms={elapsed}"
  pure (if issues.isEmpty then 0 else 1)

/-- Standalone `--audit-code-contracts` CLI entrypoint. -/
def runAuditCodeContractsCli (args : List String) : IO UInt32 := do
  let rec parse (leanFile manifestPath rootDir : String) (strictDigests requireWitness : Bool)
      (proofDir? : Option String) (excludeProofs : List String) :
      List String → IO (String × String × String × Bool × Bool × Option String × List String)
    | [] => pure (leanFile, manifestPath, rootDir, strictDigests, requireWitness, proofDir?, excludeProofs.reverse)
    | "--audit-code-contracts" :: v :: rest => parse v manifestPath rootDir strictDigests requireWitness proofDir? excludeProofs rest
    | "--refute-suite" :: v :: rest => parse leanFile v rootDir strictDigests requireWitness proofDir? excludeProofs rest
    | "--root" :: v :: rest => parse leanFile manifestPath v strictDigests requireWitness proofDir? excludeProofs rest
    | "--audit-proof-dir" :: v :: rest => parse leanFile manifestPath rootDir strictDigests requireWitness (some v) excludeProofs rest
    | "--exclude-proof" :: v :: rest => parse leanFile manifestPath rootDir strictDigests requireWitness proofDir? (v :: excludeProofs) rest
    | "--require-theorem-witness" :: rest => parse leanFile manifestPath rootDir strictDigests true proofDir? excludeProofs rest
    | "--allow-placeholder-digests" :: rest => parse leanFile manifestPath rootDir false requireWitness proofDir? excludeProofs rest
    | other :: _ => throw (IO.userError s!"Unknown audit-code-contracts CLI flag: {other}")
  let (leanFile, manifestPath, rootDir, strictDigests, requireWitness, proofDir?, excludeProofs) ←
    parse "" "" "." true false none [] args
  if leanFile.isEmpty || manifestPath.isEmpty then
    IO.eprintln "Usage: leanpoo-verify --audit-code-contracts <file.lean> --refute-suite <manifest.json> [--root <dir>] [--audit-proof-dir <dir>] [--exclude-proof <file.lean>] [--require-theorem-witness] [--allow-placeholder-digests]"
    return 2
  let root := System.FilePath.mk rootDir
  let rc1 ← runCodeContractCrossAudit root leanFile manifestPath strictDigests
  if rc1 != 0 then
    return rc1
  if let some pDir := proofDir? then
    return (← runDomainProofBindingAudit root pDir manifestPath (leanFile :: excludeProofs) requireWitness)
  pure 0

/-- Wrapper around `--refute-suite` supporting `--emit-receipts <out.lean>`,
`--receipt-namespace <Ns>`, `--spdx`, `--audit-lean <file.lean>`,
`--audit-proof-dir <dir>`, `--exclude-proof <file.lean>`,
`--require-theorem-witness`, `--allow-placeholder-digests`,
`--mutate-sources <K>`, `--source-mutation-cache-dir <dir>`,
`--strict-source-mutations`, `--profile <name>`, and `--report-json <path>`. -/
def runRefuteSuiteBridgeCli (args : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let rec splitFlags (manifestPath rootDir receiptNs : String)
      (emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? : Option String)
      (excludeProofs : List String) (mutateSources workers : Nat)
      (spdx strictDigests requireWitness strictSrcMut : Bool) (coreArgs : List String) :
      List String →
        IO (String × String × String × Option String × Option String × Option String ×
            Option String × Option String × List String × Nat × Nat × Bool × Bool × Bool × Bool × List String)
    | [] =>
        pure (manifestPath, rootDir, receiptNs, emitPath?, auditLean?, proofDir?, srcMutCacheDir?,
              reportJson?, excludeProofs.reverse, mutateSources, workers, spdx, strictDigests, requireWitness, strictSrcMut, coreArgs.reverse)
    | "--emit-receipts" :: v :: rest =>
        splitFlags manifestPath rootDir receiptNs (some v) auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx strictDigests requireWitness strictSrcMut coreArgs rest
    | "--receipt-namespace" :: v :: rest =>
        splitFlags manifestPath rootDir v emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx strictDigests requireWitness strictSrcMut coreArgs rest
    | "--audit-lean" :: v :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? (some v) proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx strictDigests requireWitness strictSrcMut coreArgs rest
    | "--audit-proof-dir" :: v :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? (some v) srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx strictDigests requireWitness strictSrcMut coreArgs rest
    | "--exclude-proof" :: v :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? (v :: excludeProofs) mutateSources workers spdx strictDigests requireWitness strictSrcMut coreArgs rest
    | "--mutate-sources" :: v :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs (v.toNat?.getD mutateSources) workers spdx strictDigests requireWitness strictSrcMut coreArgs rest
    | "--source-mutation-cache-dir" :: v :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? (some v) reportJson? excludeProofs mutateSources workers spdx strictDigests requireWitness strictSrcMut coreArgs rest
    | "--report-json" :: v :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? (some v) excludeProofs mutateSources workers spdx strictDigests requireWitness strictSrcMut coreArgs rest
    | "--strict-source-mutations" :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx strictDigests requireWitness true coreArgs rest
    | "--require-theorem-witness" :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx strictDigests true strictSrcMut coreArgs rest
    | "--spdx" :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers true strictDigests requireWitness strictSrcMut coreArgs rest
    | "--allow-placeholder-digests" :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx false requireWitness strictSrcMut coreArgs rest
    | "--workers" :: v :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources (max 1 (v.toNat?.getD workers)) spdx strictDigests requireWitness strictSrcMut (v :: "--workers" :: coreArgs) rest
    | "--refute-suite" :: v :: rest =>
        splitFlags v rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx strictDigests requireWitness strictSrcMut (v :: "--refute-suite" :: coreArgs) rest
    | "--root" :: v :: rest =>
        splitFlags manifestPath v receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx strictDigests requireWitness strictSrcMut (v :: "--root" :: coreArgs) rest
    | a :: rest =>
        splitFlags manifestPath rootDir receiptNs emitPath? auditLean? proofDir? srcMutCacheDir? reportJson? excludeProofs mutateSources workers spdx strictDigests requireWitness strictSrcMut (a :: coreArgs) rest
  let (manifestPath, rootDir, receiptNs, emitPath?, auditLean?, proofDir?, srcMutCacheDir?,
       reportJson?, excludeProofs, mutateSources, workers, spdx, strictDigests, requireWitness, strictSrcMut, coreArgs) ←
    splitFlags "" "." "LiveRefutationReceipts" none none none none none [] 0 4 false true false false [] args
  let suiteRes ← runRefuteSuiteCliFull coreArgs
  let root ← try IO.FS.realPath (System.FilePath.mk rootDir) catch _ => pure (System.FilePath.mk rootDir)
  let emitReport := fun (blockingOk : Bool) (mutStats? : Option SourceMutationSweepStats) => do
    if let some rp := reportJson? then
      let mBk := (mutStats?.map SourceMutationSweepStats.blockingKilled).getD 0
      let mBt := (mutStats?.map SourceMutationSweepStats.blockingTotal).getD 0
      let mEk := (mutStats?.map SourceMutationSweepStats.exploratoryKilled).getD 0
      let mEt := (mutStats?.map SourceMutationSweepStats.exploratoryTotal).getD 0
      let mFindings := (mutStats?.map SourceMutationSweepStats.exploratoryFindings).getD []
      let mRss := (mutStats?.map SourceMutationSweepStats.peakRssMb).getD 0
      let elapsed := (← IO.monoMsNow) - t0
      let rep : VerificationReport :=
        { profile := suiteRes.profile
          blockingOk := blockingOk
          targetsTotal := suiteRes.targetsTotal
          targetsPassed := suiteRes.targetsPassed
          targetsCached := suiteRes.targetsCached
          targetsFailed := suiteRes.targetsFailed
          mutantsBlockingKilled := mBk
          mutantsBlockingTotal := mBt
          mutantsExploratoryKilled := mEk
          mutantsExploratoryTotal := mEt
          exploratoryFindings := suiteRes.exploratoryFindings ++ mFindings
          targetTimings := suiteRes.timings
          domainRollup := computeDomainRollup (suiteRes.outcomes.map fun o => (o.entry.name, o.entry.domains)) (suiteRes.exploratoryFindings ++ mFindings)
          peakRssMb := max suiteRes.peakRssMb mRss
          elapsedMs := elapsed }
      let dst := resolveUnderRoot root rp
      let _ ← writeFileIfChangedAtomic dst (rep.toJson.pretty ++ "\n")
      IO.println s!"LEANPOO_VERIFICATION_REPORT_EMITTED path={rp} profile={suiteRes.profile.name} blocking_ok={blockingOk} exploratory_findings={rep.exploratoryFindings.length}"
  if suiteRes.exitCode != 0 then
    emitReport false none
    return suiteRes.exitCode
  let outcomes := suiteRes.outcomes
  let hasNativeTargets := outcomes.any fun o => o.entry.kind == .nativeTest
  let anyMutate := mutateSources > 0 || hasNativeTargets || outcomes.any fun o => o.effectiveProfile.mutantsPerFile > 0
  let effStrictMut := strictSrcMut || hasNativeTargets
  let mut mutStats? : Option SourceMutationSweepStats := none
  if anyMutate then
    let policy : GuardPolicy := { timeoutMs := 60000, maxRssMb := 1024, rayonThreads := 1 }
    let stats ← runSuiteSourceMutationSweepWithProfile policy root outcomes mutateSources
      (srcMutCacheDir?.map System.FilePath.mk) effStrictMut workers suiteRes.profile
    mutStats? := some stats
    if stats.exitCode != 0 then
      emitReport false mutStats?
      return stats.exitCode
  if suiteRes.filtered then
    if emitPath?.isSome || auditLean?.isSome || proofDir?.isSome then
      IO.println s!"LEANPOO_PARTIAL_RUN_GUARD targets={outcomes.length} skipped=emit-receipts,audits"
  else
    if let some outPath := emitPath? then
      let records : List LiveReceiptRecord :=
        outcomes.map fun o =>
          { targetName := o.entry.name
            subject := o.subject
            targetDigest := o.targetDigest
            traceCount := o.entry.traces
            killCount := 1
            attestedProbes := o.attestedProbes }
      let rendered := renderLiveReceiptsModule receiptNs spdx records
      let dst := resolveUnderRoot root outPath
      let changed ← writeFileIfChangedAtomic dst rendered
      IO.println s!"LEANPOO_RECEIPTS_EMITTED path={outPath} targets={records.length} changed={changed}"
    if let some leanFile := auditLean? then
      let auditRc ← runCodeContractCrossAudit root leanFile manifestPath strictDigests
      if auditRc != 0 then
        emitReport false mutStats?
        return auditRc
    if let some pDir := proofDir? then
      let excl :=
        (match emitPath? with | some p => [p] | none => []) ++
        (match auditLean? with | some p => [p] | none => []) ++
        excludeProofs
      let bindRc ← runDomainProofBindingAudit root pDir manifestPath excl requireWitness
      if bindRc != 0 then
        emitReport false mutStats?
        return bindRc
  emitReport true mutStats?
  pure 0

end LeanPoo.Verification
