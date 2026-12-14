import LeanPoo.Functional.EmpiricalRefutation

/-!
  Live Oracle Probe Attestation & Domain Proof-Binding Coverage Audit
  (`LeanPoo.Quint.ProbeAttestation`).

  Pure, zero-IO, kernel-verified foundation for two anti-confirmation-bias
  capabilities:

  1. **Live Oracle Probe Attestation (`parseAttestedProbeLine` / `parseAttestedProbes`)**:
     Parses structured `[REFUTE-PROBE] kind=<kind> id=<probe-id>` stdout lines
     emitted by live conformance oracles during execution, converting real
     runtime red-team checks (boundary, permutation, concurrency, fault,
     conformance) into deterministic `AdversarialProbe` observations cached in
     receipts and emitted into `LiveRefutationReceipts.lean`.
  2. **Domain Proof-Binding Coverage Audit (`parseDomainProofBindings` / `auditDomainProofBindings`)**:
     Scans real domain Lean proof files (`dev/proofs/lean/**/*.lean`) for
     `bind_code_contract` / `bind_code_protocol` declarations referencing each
     suite target's live `<ident>Entry`, mechanically catching detached domain
     proofs that were never coupled to a live real-code receipt.
-/

namespace LeanPoo.Quint

open LeanPoo.Functional.EmpiricalRefutation

/-! ## 1. Canonical Lean Identifier Sanitizer (Single Source of Truth) -/

/-- Convert a kebab/snake/slash target name into a clean camelCase Lean identifier. -/
def sanitizeLeanIdent (raw : String) : String :=
  let parts :=
    raw.splitOn "-" |>.flatMap (fun p => p.splitOn "_") |>.flatMap (fun p => p.splitOn "/")
  let nonEmpty := parts.filter fun p => !p.isEmpty
  let rec go (first : Bool) : List String → String
    | [] => ""
    | p :: rest =>
        let cs := p.toList.filter Char.isAlphanum
        let seg :=
          match cs with
          | [] => ""
          | c :: cs' =>
              let head := if first then c.toLower else c.toUpper
              String.ofList (head :: cs')
        seg ++ go (first && seg.isEmpty) rest
  let base := go true nonEmpty
  if base.isEmpty then "target"
  else
    match base.toList with
    | c :: _ => if c.isAlpha then base else "t" ++ base
    | [] => "target"

/-! ## 2. Live `[REFUTE-PROBE]` Oracle Attestation Parser & Cache Codec -/

/-- Map a wire kind token to `(AdversarialProbeKind, expectedRejection)`. -/
def parseProbeKindTag : String → Option (AdversarialProbeKind × Bool)
  | "conformance" | "differential" | "differentialTrace" => some (.differentialTrace, false)
  | "fault" | "fault-kill" | "faultInjection" => some (.faultInjection, true)
  | "boundary" | "boundary-kill" | "boundaryOverflow" => some (.boundaryOverflow, true)
  | "permutation" | "permutation-kill" | "permutationInvariance" => some (.permutationInvariance, true)
  | "concurrency" | "concurrency-kill" | "concurrentInterleaving" => some (.concurrentInterleaving, true)
  | _ => none

/-- Canonical short wire tag for an `AdversarialProbeKind`. -/
def probeKindTag : AdversarialProbeKind → String
  | .differentialTrace => "conformance"
  | .faultInjection => "fault"
  | .boundaryOverflow => "boundary"
  | .permutationInvariance => "permutation"
  | .concurrentInterleaving => "concurrency"

/-- Pure field decoder shared by both stdout `[REFUTE-PROBE]` parsing and
cached `.ok` receipt decoding. -/
def decodeProbeFields (kTag idStr : String) : Option AdversarialProbe :=
  if idStr.isEmpty then
    none
  else
    match parseProbeKindTag kTag with
    | some (kind, expRej) =>
        some { probeId := idStr, kind := kind, expectedRejection := expRej }
    | none => none

/-- Parse one oracle stdout line of the form
`[REFUTE-PROBE] kind=<kind> id=<probe-id>` (ignoring optional extra key=val
fields). Non-matching or malformed lines return `none`. -/
def parseAttestedProbeLine (line : String) : Option AdversarialProbe :=
  let trimmed := line.trimAscii.toString
  if !trimmed.startsWith "[REFUTE-PROBE] " then
    none
  else
    let body := (trimmed.drop 15).toString
    let tokens := body.splitOn " " |>.filter fun t => !t.isEmpty
    let findField (pfx : String) : Option String :=
      (tokens.find? fun t => t.startsWith pfx).map fun t => (t.drop pfx.length).toString
    match findField "kind=", findField "id=" with
    | some kStr, some idStr => decodeProbeFields kStr idStr
    | _, _ => none

/-- Deterministically deduplicate (by `probeId`, keeping first) and sort a list
of `AdversarialProbe`s by `probeId`. -/
def normalizeAttestedProbes (ps : List AdversarialProbe) : List AdversarialProbe :=
  let dedup := ps.foldl (fun acc p =>
    if acc.any (fun q => q.probeId == p.probeId) then acc else acc ++ [p]) []
  dedup.mergeSort (fun a b => a.probeId <= b.probeId)

/-- Extract all unique, canonically sorted `[REFUTE-PROBE]` attestations from
a conformance oracle's stdout. -/
def parseAttestedProbes (stdout : String) : List AdversarialProbe :=
  let raw := (stdout.splitOn "\n").filterMap parseAttestedProbeLine
  normalizeAttestedProbes raw

/-- Serialize an `AdversarialProbe` into a single cache-receipt line
`probe=<kindTag>|<probeId>`. -/
def serializeCachedProbeLine (p : AdversarialProbe) : String :=
  s!"probe={probeKindTag p.kind}|{p.probeId}"

/-- Parse a `probe=<kindTag>|<probeId>` line from a cached `.ok` receipt file. -/
def parseCachedProbeLine (line : String) : Option AdversarialProbe :=
  let trimmed := line.trimAscii.toString
  if !trimmed.startsWith "probe=" then
    none
  else
    let payload := (trimmed.drop 6).toString
    match payload.splitOn "|" with
    | [kTag, idStr] => decodeProbeFields kTag idStr
    | _ => none

/-- Extract all cached attested probes from a `.ok` receipt file body. -/
def parseCachedProbes (body : String) : List AdversarialProbe :=
  normalizeAttestedProbes ((body.splitOn "\n").filterMap parseCachedProbeLine)

/-! ### Kernel-Proved Attestation Parser Soundness Theorems -/

theorem parseAttestedProbeLine_rejects_noise (line : String)
    (hNoPfx : line.trimAscii.toString.startsWith "[REFUTE-PROBE] " = false) :
    parseAttestedProbeLine line = none := by
  unfold parseAttestedProbeLine
  simp only [hNoPfx, Bool.not_false, ↓reduceIte]

theorem parseCachedProbeLine_rejects_noise (line : String)
    (hNoPfx : line.trimAscii.toString.startsWith "probe=" = false) :
    parseCachedProbeLine line = none := by
  unfold parseCachedProbeLine
  simp only [hNoPfx, Bool.not_false, ↓reduceIte]

theorem decodeProbeFields_rejects_empty_id (kTag : String) :
    decodeProbeFields kTag "" = none := by
  simp [decodeProbeFields]

theorem decodeProbeFields_rejects_unknown_kind (idStr : String) :
    decodeProbeFields "unknown" idStr = none := by
  unfold decodeProbeFields parseProbeKindTag
  split <;> rfl

theorem decodeProbeFields_kind_roundtrip (k : AdversarialProbeKind) (idStr : String)
    (hNonEmpty : idStr.isEmpty = false) :
    decodeProbeFields (probeKindTag k) idStr =
      some { probeId := idStr, kind := k, expectedRejection := (k != .differentialTrace) } := by
  cases k <;> simp [decodeProbeFields, probeKindTag, parseProbeKindTag, hNonEmpty]

/-! ## 3. Pure Domain Proof-Binding Lexer, Parser & Coverage Auditor -/

/-- Kind of direct real-code binding declaration found inside a domain Lean file. -/
inductive DomainBindingKind where
  | codeContract
  | codeProtocol
  deriving DecidableEq, Repr

/-- A direct `bind_code_contract` or `bind_code_protocol` binding extracted from
a domain Lean 4 proof file. -/
structure DomainProofBinding where
  kind : DomainBindingKind
  declName : String
  entryRef : String
  entryBaseIdent : String
  deriving DecidableEq, Repr

private inductive BindTok where
  | word (val : String)
  | other
  deriving DecidableEq, Repr

private def isBindWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == ':' || c == '.' || c == '\''

private partial def skipBindLineComment : List Char → List Char
  | [] => []
  | '\n' :: rest => rest
  | _ :: rest => skipBindLineComment rest

private partial def skipBindBlockComment (depth : Nat) : List Char → List Char
  | [] => []
  | '/' :: '-' :: rest => skipBindBlockComment (depth + 1) rest
  | '-' :: '/' :: rest =>
      if depth <= 1 then rest else skipBindBlockComment (depth - 1) rest
  | _ :: rest => skipBindBlockComment depth rest

private partial def skipBindStringLit : List Char → List Char
  | [] => []
  | '\\' :: _ :: rest => skipBindStringLit rest
  | '"' :: rest => rest
  | _ :: rest => skipBindStringLit rest

private partial def lexBindWord (acc : List Char) : List Char → String × List Char
  | c :: rest =>
      if isBindWordChar c then lexBindWord (c :: acc) rest
      else (String.ofList acc.reverse, c :: rest)
  | [] => (String.ofList acc.reverse, [])

private partial def lexBindSource (acc : List BindTok) : List Char → List BindTok
  | [] => acc.reverse
  | '-' :: '-' :: rest => lexBindSource acc (skipBindLineComment rest)
  | '/' :: '-' :: rest => lexBindSource acc (skipBindBlockComment 1 rest)
  | '"' :: rest => lexBindSource (.other :: acc) (skipBindStringLit rest)
  | c :: rest =>
      if c.isWhitespace then
        lexBindSource acc rest
      else if isBindWordChar c then
        let (w, rest') := lexBindWord [c] rest
        lexBindSource (.word w :: acc) rest'
      else
        lexBindSource (.other :: acc) rest

/-- Extract the unqualified trailing identifier from a dotted Lean reference
(e.g. `Kontinuum.LiveRefutationReceipts.fooEntry` -> `fooEntry`). -/
def trailingIdent (ref : String) : String :=
  match (ref.splitOn ".").reverse with
  | last :: _ => last
  | [] => ref

private def findEntryRefAfter (limit : Nat) : List BindTok → Option (String × List BindTok)
  | [] => none
  | .word "entry:" :: .word ref :: rest => some (ref, rest)
  | _ :: rest =>
      match limit with
      | 0 => none
      | n + 1 => findEntryRefAfter n rest

private partial def scanDomainBindings (acc : List DomainProofBinding) :
    List BindTok → List DomainProofBinding
  | [] => acc.reverse
  | .word "bind_code_contract" :: .word declName :: rest =>
      match findEntryRefAfter 8 rest with
      | some (ref, rest') =>
          let b : DomainProofBinding :=
            { kind := .codeContract
              declName := declName
              entryRef := ref
              entryBaseIdent := trailingIdent ref }
          scanDomainBindings (b :: acc) rest'
      | none => scanDomainBindings acc rest
  | .word "bind_code_protocol" :: .word declName :: rest =>
      match findEntryRefAfter 24 rest with
      | some (ref, rest') =>
          let b : DomainProofBinding :=
            { kind := .codeProtocol
              declName := declName
              entryRef := ref
              entryBaseIdent := trailingIdent ref }
          scanDomainBindings (b :: acc) rest'
      | none => scanDomainBindings acc rest
  | _ :: rest => scanDomainBindings acc rest

/-- Parse all `bind_code_contract` and `bind_code_protocol` bindings from a
domain Lean 4 proof source file (skipping comments and string literals). -/
def parseDomainProofBindings (source : String) : List DomainProofBinding :=
  scanDomainBindings [] (lexBindSource [] source.toList)

/-- Diagnostic reported when a suite target is not bound inside any domain Lean
proof file under `--audit-proof-dir`. -/
inductive ProofBindingAuditIssue where
  | unboundSuiteTarget (targetName expectedEntryIdent : String)
  deriving DecidableEq, Repr

/-- Expected `<ident>Entry` symbol emitted by `ReceiptBridge` for `targetName`. -/
def expectedEntryIdentForTarget (targetName : String) : String :=
  s!"{sanitizeLeanIdent targetName}Entry"

/-- Check whether `bindings` contains at least one domain proof binding
referencing `expectedEntryIdentForTarget targetName`. -/
def targetHasDomainBinding (targetName : String)
    (bindings : List (String × DomainProofBinding)) : Bool :=
  let expected := expectedEntryIdentForTarget targetName
  bindings.any fun pb => pb.2.entryBaseIdent == expected

/-- Audit that EVERY suite target name in `targetNames` is actively bound via
`bind_code_contract` or `bind_code_protocol` in at least one domain Lean proof file. -/
def auditDomainProofBindings (targetNames : List String)
    (bindings : List (String × DomainProofBinding)) : List ProofBindingAuditIssue :=
  targetNames.filterMap fun t =>
    if targetHasDomainBinding t bindings then
      none
    else
      some (.unboundSuiteTarget t (expectedEntryIdentForTarget t))

/-! ### Kernel-Proved Domain Proof-Binding Audit Theorems -/

/-- Soundness: any suite target lacking a matching `bind_code_contract` /
`bind_code_protocol` in scanned domain proof files is deterministically caught. -/
theorem auditDomainProofBindings_rejects_unbound (target : String)
    (targetNames : List String) (bindings : List (String × DomainProofBinding))
    (hMem : target ∈ targetNames)
    (hUnbound : targetHasDomainBinding target bindings = false) :
    ProofBindingAuditIssue.unboundSuiteTarget target (expectedEntryIdentForTarget target) ∈
      auditDomainProofBindings targetNames bindings := by
  unfold auditDomainProofBindings
  rw [List.mem_filterMap]
  exact ⟨target, hMem, by simp [hUnbound]⟩

/-- Completeness: when every target has a matching domain proof binding, the
domain proof-binding coverage audit succeeds with zero issues. -/
theorem auditDomainProofBindings_accepts_when_all_bound
    (targetNames : List String) (bindings : List (String × DomainProofBinding))
    (hAll : ∀ t ∈ targetNames, targetHasDomainBinding t bindings = true) :
    auditDomainProofBindings targetNames bindings = [] := by
  unfold auditDomainProofBindings
  rw [List.filterMap_eq_nil_iff]
  intro t hMem
  simp [hAll t hMem]

end LeanPoo.Quint
