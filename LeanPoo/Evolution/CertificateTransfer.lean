-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.AdaptiveSpecialization

/-!
  # Kernel-Certified Proof-Certificate Transfer & Selective Re-Verification Gate
    (`LeanPoo.Evolution.CertificateTransfer`)

  Domain-agnostic kernel layer closing the loop on `diffMixinObligations` and
  `BaseContractSelf`:

  Given a prior generation's verified certificate ledger
  (`List CertificateLedgerEntry`), the next generation's expected obligations
  (partitioned into `preserved`, `invalidated`, and `newlyRequired` from
  `ObligationImpactDiff` + next-generation `bindingDigest`s), and fresh
  re-proof receipts (`List ReproofReceipt`):

  1. **Strict Certificate Transfer (`preserved` obligations)**:
     A prior certificate transfers to the next generation **if and only if**
     the prior ledger contains a certificate with matching `obligationId`,
     matching `kind`, **exact matching `bindingDigest`**, non-empty
     `theoremRef`, and non-empty `kernelHash`. Any forged, missing, or
     digest-drifted transfer fails closed as `.rejectedStaleCertificate`.
  2. **Mandatory Selective Re-Proof (`invalidated` & `newlyRequired`)**:
     Every `invalidated` or `newlyRequired` obligation MUST supply a fresh
     `ReproofReceipt` with matching `obligationId`, `kind`, exact matching
     `bindingDigest`, non-empty `theoremRef` and `kernelHash`, AND attested
     non-vacuity (`soundnessAdmitted = true`). Missing, drifted, or vacuous
     re-proofs fail closed as `.rejectedMissingReproof`, emitting pure Data
     JSON `ReproofObligationGuide`s.
  3. **100% Proof Closure (`nextLedger`)**:
     When `.admitted`, every obligation in the next generation is backed by
     either a validly transferred certificate or a freshly verified non-vacuous
     re-proof, producing the certified next-generation `CertificateLedgerEntry`
     list for downstream lineage storage.

  Zero hardcoded domain/tool names. Zero halting heuristics (halting/search
  policies remain in external runtimes). Zero `sorryAx`, zero `native_decide`,
  zero `Lean.ofReduceBool`.
-/

namespace LeanPoo.Evolution

open Lean (Json)

def certificateTransferSchema : String := "leanpoo.certificate-transfer-verdict.v1"

inductive ObligationKind where
  | base
  | mixin
  | specialized
  deriving DecidableEq, Repr

def ObligationKind.tag : ObligationKind → String
  | .base => "base"
  | .mixin => "mixin"
  | .specialized => "specialized"

def decodeObligationKindE (s : String) (ctx : String) : Except String ObligationKind :=
  match s with
  | "base" => .ok .base
  | "mixin" => .ok .mixin
  | "specialized" => .ok .specialized
  | other => .error s!"{ctx}: unknown obligation kind '{other}' (expected base|mixin|specialized)"

inductive ObligationChangeClass where
  | preserved
  | invalidated
  | newlyRequired
  deriving DecidableEq, Repr

def ObligationChangeClass.tag : ObligationChangeClass → String
  | .preserved => "preserved"
  | .invalidated => "invalidated"
  | .newlyRequired => "newly-required"

def decodeObligationChangeClassE (s : String) (ctx : String) :
    Except String ObligationChangeClass :=
  match s with
  | "preserved" => .ok .preserved
  | "invalidated" => .ok .invalidated
  | "newly-required" => .ok .newlyRequired
  | other =>
      .error s!"{ctx}: unknown changeClass '{other}' (expected preserved|invalidated|newly-required)"

/-- Kernel-certified proof certificate entry stored in a generation's ledger. -/
structure CertificateLedgerEntry where
  obligationId : String
  kind : ObligationKind
  bindingDigest : String
  theoremRef : String
  kernelHash : String
  deriving DecidableEq, Repr

def CertificateLedgerEntry.toJson (e : CertificateLedgerEntry) : Json :=
  Json.mkObj
    [ ("obligationId", .str e.obligationId),
      ("kind", .str e.kind.tag),
      ("bindingDigest", .str e.bindingDigest),
      ("theoremRef", .str e.theoremRef),
      ("kernelHash", .str e.kernelHash) ]

/-- Fresh re-proof receipt discharging an `invalidated` or `newlyRequired`
obligation (or re-certifying a drifted obligation) with attested non-vacuity. -/
structure ReproofReceipt where
  obligationId : String
  kind : ObligationKind
  bindingDigest : String
  theoremRef : String
  kernelHash : String
  soundnessAdmitted : Bool
  deriving DecidableEq, Repr

def ReproofReceipt.toLedgerEntry (r : ReproofReceipt) : CertificateLedgerEntry :=
  { obligationId := r.obligationId
    kind := r.kind
    bindingDigest := r.bindingDigest
    theoremRef := r.theoremRef
    kernelHash := r.kernelHash }

/-- Next-generation obligation requirement derived from `ObligationImpactDiff`
and canonical binding digests. -/
structure ExpectedObligation where
  obligationId : String
  kind : ObligationKind
  bindingDigest : String
  changeClass : ObligationChangeClass
  deriving DecidableEq, Repr

/-- Pure Data JSON guidance emitted whenever certificate transfer or selective
re-verification fails closed for an obligation. -/
structure ReproofObligationGuide where
  obligationId : String
  kind : ObligationKind
  changeClass : ObligationChangeClass
  reason : String
  expectedBindingDigest : String
  receiptTemplate : Json

def ReproofObligationGuide.toJson (g : ReproofObligationGuide) : Json :=
  Json.mkObj
    [ ("obligationId", .str g.obligationId),
      ("kind", .str g.kind.tag),
      ("changeClass", .str g.changeClass.tag),
      ("reason", .str g.reason),
      ("expectedBindingDigest", .str g.expectedBindingDigest),
      ("receiptTemplate", g.receiptTemplate) ]

inductive CertificateTransferStatus where
  | admitted
  | rejectedStaleCertificate
  | rejectedMissingReproof
  deriving DecidableEq, Repr

def CertificateTransferStatus.tag : CertificateTransferStatus → String
  | .admitted => "admitted"
  | .rejectedStaleCertificate => "rejected-stale-certificate"
  | .rejectedMissingReproof => "rejected-missing-reproof"

def CertificateTransferStatus.isAdmitted : CertificateTransferStatus → Bool
  | .admitted => true
  | _ => false

structure CertificateTransferVerdict where
  projectId : String
  fromGeneration : Nat
  toGeneration : Nat
  status : CertificateTransferStatus
  transferredObligations : List String
  reprovedObligations : List String
  staleGuides : List ReproofObligationGuide
  missingReproofGuides : List ReproofObligationGuide
  nextLedger : List CertificateLedgerEntry

def CertificateTransferVerdict.isAdmitted (v : CertificateTransferVerdict) : Bool :=
  v.status.isAdmitted

def CertificateTransferVerdict.toJson (v : CertificateTransferVerdict) : Json :=
  let allGuides := v.staleGuides ++ v.missingReproofGuides
  Json.mkObj
    [ ("schema", .str certificateTransferSchema),
      ("projectId", .str v.projectId),
      ("fromGeneration", Lean.toJson v.fromGeneration),
      ("toGeneration", Lean.toJson v.toGeneration),
      ("status", .str v.status.tag),
      ("admitted", .bool v.isAdmitted),
      ("transferredObligations", .arr (v.transferredObligations.map Json.str).toArray),
      ("reprovedObligations", .arr (v.reprovedObligations.map Json.str).toArray),
      ("staleCertificateCount", Lean.toJson v.staleGuides.length),
      ("missingReproofCount", Lean.toJson v.missingReproofGuides.length),
      ("reproofGuides", .arr (allGuides.map ReproofObligationGuide.toJson).toArray),
      ("nextLedger", .arr (v.nextLedger.map CertificateLedgerEntry.toJson).toArray) ]

/-! ## Pure Matching Predicates & Selective Re-Verification Evaluator -/

/-- Exact validity predicate for transferring a prior ledger certificate to a
`preserved` next-generation obligation: requires matching ID, matching kind,
exact matching `bindingDigest`, and non-empty `theoremRef` & `kernelHash`. -/
def isValidPriorTransfer (exp : ExpectedObligation) (entry : CertificateLedgerEntry) : Bool :=
  entry.obligationId == exp.obligationId &&
  entry.kind == exp.kind &&
  entry.bindingDigest == exp.bindingDigest &&
  !entry.bindingDigest.isEmpty &&
  !entry.theoremRef.isEmpty &&
  !entry.kernelHash.isEmpty

/-- Exact validity predicate for discharging an `invalidated` or `newlyRequired`
obligation via a fresh re-proof receipt: requires matching ID, matching kind,
exact matching `bindingDigest`, non-empty `theoremRef` & `kernelHash`, AND
`soundnessAdmitted = true` (non-vacuity). -/
def isValidFreshReproof (exp : ExpectedObligation) (rec : ReproofReceipt) : Bool :=
  rec.obligationId == exp.obligationId &&
  rec.kind == exp.kind &&
  rec.bindingDigest == exp.bindingDigest &&
  !rec.bindingDigest.isEmpty &&
  !rec.theoremRef.isEmpty &&
  !rec.kernelHash.isEmpty &&
  rec.soundnessAdmitted

def mkReproofGuide (exp : ExpectedObligation) (reason : String) : ReproofObligationGuide :=
  { obligationId := exp.obligationId
    kind := exp.kind
    changeClass := exp.changeClass
    reason := reason
    expectedBindingDigest := exp.bindingDigest
    receiptTemplate := Json.mkObj
      [ ("obligationId", .str exp.obligationId),
        ("kind", .str exp.kind.tag),
        ("bindingDigest", .str exp.bindingDigest),
        ("theoremRef", .str s!"<verified-theorem-ref-for-{exp.obligationId}>"),
        ("kernelHash", .str "<lean-kernel-env-digest>"),
        ("soundnessAdmitted", .bool true) ] }

/-- Pure status classifier guaranteeing stale certificate rejection takes
precedence, missing re-proof rejection fails closed, and `.admitted` requires
zero stale and zero missing obligations. -/
def classifyCertificateTransfer
    (projectId : String) (fromGen toGen : Nat)
    (transferred reproved : List String)
    (staleGuides missingGuides : List ReproofObligationGuide)
    (nextLedger : List CertificateLedgerEntry) : CertificateTransferVerdict :=
  let status : CertificateTransferStatus :=
    if !staleGuides.isEmpty then .rejectedStaleCertificate
    else if !missingGuides.isEmpty then .rejectedMissingReproof
    else .admitted
  let finalLedger := if status.isAdmitted then nextLedger else []
  { projectId := projectId
    fromGeneration := fromGen
    toGeneration := toGen
    status := status
    transferredObligations := transferred
    reprovedObligations := reproved
    staleGuides := staleGuides
    missingReproofGuides := missingGuides
    nextLedger := finalLedger }

/-- Derive expected obligations directly from an `ObligationImpactDiff` plus a
map of next-generation `bindingDigests` (`obligationId -> digest`). -/
def expectedObligationsFromDiff
    (diff : ObligationImpactDiff)
    (bindingDigests : Json)
    (specializedExpected : List ExpectedObligation := []) : List ExpectedObligation :=
  let digestOf (oid : String) : String :=
    (bindingDigests.getObjValAs? String oid).toOption.getD ""
  let mkList (ids : List String) (k : ObligationKind) (c : ObligationChangeClass) :
      List ExpectedObligation :=
    ids.map fun oid =>
      { obligationId := oid, kind := k, bindingDigest := digestOf oid, changeClass := c }
  mkList diff.preservedBases .base .preserved ++
  mkList diff.invalidatedBases .base .invalidated ++
  mkList diff.newlyRequiredBases .base .newlyRequired ++
  mkList diff.preservedMixins .mixin .preserved ++
  mkList diff.invalidatedMixins .mixin .invalidated ++
  mkList diff.newlyRequiredMixins .mixin .newlyRequired ++
  specializedExpected

/-- Evaluate proof-certificate transfer and selective re-verification closure
between two generations. -/
def evaluateCertificateTransferE
    (projectId : String)
    (fromGen toGen : Nat)
    (priorLedger : List CertificateLedgerEntry)
    (expected : List ExpectedObligation)
    (reproofs : List ReproofReceipt)
    (ctx : String := "certificate-transfer") : Except String CertificateTransferVerdict := do
  if projectId.trimAscii.isEmpty then
    throw s!"{ctx}: 'projectId' must be non-empty"
  let mut transferred : List String := []
  let mut reproved : List String := []
  let mut staleGuides : List ReproofObligationGuide := []
  let mut missingGuides : List ReproofObligationGuide := []
  let mut nextLedger : List CertificateLedgerEntry := []
  for exp in expected do
    match exp.changeClass with
    | .preserved =>
        match priorLedger.find? (isValidPriorTransfer exp) with
        | some entry =>
            transferred := transferred ++ [exp.obligationId]
            nextLedger := nextLedger ++ [entry]
        | none =>
            -- Allow explicit fresh reproof to repair a stale preserved obligation?
            -- NO: if marked preserved without matching prior digest, flag stale certificate
            -- explicitly so forged/silent digest drift is never masked.
            staleGuides := staleGuides ++ [mkReproofGuide exp
              s!"Preserved obligation '{exp.obligationId}' lacks a valid prior kernel certificate matching bindingDigest '{exp.bindingDigest}' (possible stale or forged transfer)."]
    | .invalidated =>
        match reproofs.find? (isValidFreshReproof exp) with
        | some rec =>
            reproved := reproved ++ [exp.obligationId]
            nextLedger := nextLedger ++ [rec.toLedgerEntry]
        | none =>
            missingGuides := missingGuides ++ [mkReproofGuide exp
              s!"Invalidated obligation '{exp.obligationId}' requires a fresh non-vacuous ReproofReceipt matching bindingDigest '{exp.bindingDigest}'."]
    | .newlyRequired =>
        match reproofs.find? (isValidFreshReproof exp) with
        | some rec =>
            reproved := reproved ++ [exp.obligationId]
            nextLedger := nextLedger ++ [rec.toLedgerEntry]
        | none =>
            missingGuides := missingGuides ++ [mkReproofGuide exp
              s!"Newly required obligation '{exp.obligationId}' requires a fresh non-vacuous ReproofReceipt matching bindingDigest '{exp.bindingDigest}'."]
  .ok (classifyCertificateTransfer projectId fromGen toGen transferred reproved staleGuides missingGuides nextLedger)

/-! ## Constructive Zero-SMT Kernel Soundness Theorems -/

/-- **Theorem 1 (No Stale or Forged Certificate Transfer)**: whenever ANY
preserved obligation lacks a matching prior certificate (`staleGuides.isEmpty = false`),
`classifyCertificateTransfer` ALWAYS fails closed as `.rejectedStaleCertificate`
and refuses to emit a next-generation ledger. -/
theorem classifyCertificateTransfer_rejects_stale_certificate
    (pid : String) (fg tg : Nat) (tr rp : List String)
    (sg mg : List ReproofObligationGuide) (nl : List CertificateLedgerEntry)
    (hStale : sg.isEmpty = false) :
    let v := classifyCertificateTransfer pid fg tg tr rp sg mg nl
    v.status = .rejectedStaleCertificate ∧ v.isAdmitted = false ∧ v.nextLedger = [] := by
  dsimp only [classifyCertificateTransfer]
  simp [hStale, CertificateTransferVerdict.isAdmitted, CertificateTransferStatus.isAdmitted]

/-- **Theorem 2 (No Missing Re-Proof Admission)**: when no stale certificates
exist (`staleGuides = []`) but ANY invalidated or newly required obligation
lacks a fresh non-vacuous re-proof (`missingGuides.isEmpty = false`),
`classifyCertificateTransfer` ALWAYS fails closed as `.rejectedMissingReproof`. -/
theorem classifyCertificateTransfer_rejects_missing_reproof
    (pid : String) (fg tg : Nat) (tr rp : List String)
    (mg : List ReproofObligationGuide) (nl : List CertificateLedgerEntry)
    (hMiss : mg.isEmpty = false) :
    let v := classifyCertificateTransfer pid fg tg tr rp [] mg nl
    v.status = .rejectedMissingReproof ∧ v.isAdmitted = false ∧ v.nextLedger = [] := by
  dsimp only [classifyCertificateTransfer]
  simp [hMiss, CertificateTransferVerdict.isAdmitted, CertificateTransferStatus.isAdmitted]

/-- **Theorem 3 (100% Selective Re-Verification Closure)**: `.admitted` holds
ONLY when BOTH `staleGuides = []` AND `missingGuides = []`. -/
theorem classifyCertificateTransfer_admitted_complete
    (pid : String) (fg tg : Nat) (tr rp : List String)
    (sg mg : List ReproofObligationGuide) (nl : List CertificateLedgerEntry)
    (hAdm : (classifyCertificateTransfer pid fg tg tr rp sg mg nl).status = .admitted) :
    sg = [] ∧ mg = [] := by
  dsimp only [classifyCertificateTransfer] at hAdm
  cases sg with
  | nil =>
      cases mg with
      | nil => exact ⟨rfl, rfl⟩
      | cons m ms => simp at hAdm
  | cons s ss => simp at hAdm

/-- **Theorem 4 (Exact Binding-Digest & Kernel-Hash Preservation on Transfer)**:
any prior certificate accepted by `isValidPriorTransfer` provably has identical
`obligationId`, identical `bindingDigest`, and non-empty `kernelHash`. -/
theorem isValidPriorTransfer_sound
    (exp : ExpectedObligation) (entry : CertificateLedgerEntry)
    (hValid : isValidPriorTransfer exp entry = true) :
    entry.obligationId = exp.obligationId ∧
    entry.bindingDigest = exp.bindingDigest ∧
    entry.kernelHash.isEmpty = false := by
  unfold isValidPriorTransfer at hValid
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hValid
  exact ⟨hValid.1.1.1.1.1, hValid.1.1.1.2, hValid.2⟩

/-- **Theorem 5 (Fresh Re-Proof Non-Vacuity Requirement)**: any fresh receipt
accepted by `isValidFreshReproof` provably carries `soundnessAdmitted = true`
and exact matching `bindingDigest`. -/
theorem isValidFreshReproof_requires_non_vacuity
    (exp : ExpectedObligation) (rec : ReproofReceipt)
    (hValid : isValidFreshReproof exp rec = true) :
    rec.bindingDigest = exp.bindingDigest ∧ rec.soundnessAdmitted = true := by
  unfold isValidFreshReproof at hValid
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hValid
  exact ⟨hValid.1.1.1.1.2, hValid.2⟩

end LeanPoo.Evolution
