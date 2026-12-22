import LeanPoo.Functional.ObjectContractEmpirical
import LeanPoo.Object.CodeBoundMOP
import LeanPoo.Object.CodeBoundModule
import LeanPoo.Proof.CodeBoundObject
import LeanPoo.Object.CodeContractSyntax
import LeanPoo.Verification.ReceiptBridge

/-!
  Executable, Syntax & Kernel Axiom Tests for Native POO Real-Code Contract
  Extensions (`ObjectContractEmpirical`, `CodeBoundMOP`, `CodeBoundObject`,
  and Scheme-style `CodeContractSyntax`).
-/

namespace Tests.CodeBoundObjectContract

open LeanPoo.Functional.ObjectContract
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Object
open LeanPoo.Object.CodeContractSyntax
open LeanPoo.Proof
open LeanPoo.Verification

/-! ## 1. Prototype Carrier & Scheme-Style Real-Code Subject Declarations -/

private structure ProtoModule where
  protoPrecedence : List String
  moduleName : String
  subject : CodeSubject
  probes : List AdversarialProbe
  digest : String
  receipt : RefutationReceipt
  deriving DecidableEq, Repr

private instance : C4Dispatch ProtoModule where
  precedence m := m.protoPrecedence

private def pTrace := conformanceProbe "live-itf-replay"
private def pFault := faultKillProbe "injected-fault-kill"
private def pBoundary := boundaryKillProbe "child-boundary-kill"

private def realSubject :=
  code_subject "emmu-kv-tier-dram-bank"
    sources: ["runtime/emmu-kv/tier-dram-bank.ss" @@ "sha256:dram-v1"]
    spec:    ("dev/proofs/quint/emmu_kv_tier_dram_bank_spec.qnt" @@ "sha256:spec-v1")
    oracle:  ("dev/proofs/conformance/tier-dram-bank-itf-conformance.ss" @@ "sha256:oracle-v1")

private def mentalModelSubject :=
  code_subject "mental-model-only"
    sources: []
    spec:    ("spec.qnt" @@ "sha256:spec")
    oracle:  ("oracle.ss" @@ "sha256:oracle")

private def goodReceipt (subj : CodeSubject) (dig : String) : RefutationReceipt :=
  { subject := subj
    targetDigest := dig
    observations := [observedPass pTrace dig, observedPass pFault dig, observedPass pBoundary dig] }

private def vacuousReceipt (subj : CodeSubject) (dig : String) : RefutationReceipt :=
  { subject := subj
    targetDigest := dig
    observations := [observedPass pTrace dig] }

private def protoView : View ProtoModule String String where
  isObject _ := true
  prototype m := !m.protoPrecedence.isEmpty
  names _ := ["moduleName"]
  lookup m k := if k == "moduleName" then some m.moduleName else none

private def baseStructuralContract :
    Contract ProtoModule String String CodeBindingDetail :=
  Contract.strictRecord protoView
    [ { name := "moduleName"
        check := fun v path =>
          if v.isEmpty then [.rejected path (.unboundSourceFiles v)] else [] } ]

private def protoCodeBinding : CodeBinding ProtoModule where
  obligation m := { subject := m.subject, requiredProbes := m.probes }
  receipt m := m.receipt
  currentDigest m := m.digest

private def childCodeBinding : CodeBinding ProtoModule where
  obligation m := { subject := m.subject, requiredProbes := [pBoundary] }
  receipt m := m.receipt
  currentDigest m := m.digest

-- Monoidal real-code refinement operator (`<&>`) on `ObjectContract`
private def codeBoundContract :
    Contract ProtoModule String String CodeBindingDetail :=
  baseStructuralContract <&> (protoCodeBinding, id)

private def goodBaseObj : ProtoModule :=
  { protoPrecedence := ["ChildDramBank", "BaseDramBank"]
    moduleName := "emmu-kv-tier-dram-bank"
    subject := realSubject
    probes := [pTrace, pFault]
    digest := "digest-v1"
    receipt := goodReceipt realSubject "digest-v1" }

private def staleDigestObj : ProtoModule :=
  { goodBaseObj with digest := "digest-v2" }

private def mentalModelObj : ProtoModule :=
  { goodBaseObj with
    subject := mentalModelSubject
    receipt := goodReceipt mentalModelSubject "digest-v1" }

private def vacuousObj : ProtoModule :=
  { goodBaseObj with receipt := vacuousReceipt realSubject "digest-v1" }

/-! ## 2. `ObjectContract` Real-Code Refinement (`<&>`) Guards -/

#guard (diagnose codeBoundContract goodBaseObj).isEmpty == true
#guard (diagnose codeBoundContract staleDigestObj).isEmpty == false
#guard (diagnose codeBoundContract mentalModelObj).isEmpty == false
#guard (diagnose codeBoundContract vacuousObj).isEmpty == false

/-! ## 3. Scheme-Style `code_contract_family` (C4 `contract-and` + `policy-append`) -/

private def testFamilyResult :=
  code_contract_family (ProtoModule, String, CodeBindingDetail) {
    layer: "BaseDramBank"
      contract: baseStructuralContract
      binding:  protoCodeBinding
      detail:   id
    layer: "ChildDramBank"
      contract: baseStructuralContract
      binding:  childCodeBinding
      detail:   id
    guard: "ChildDramBank"
      check:   (fun m => if m.digest.isEmpty then [.rejected [] (.emptyDigest m.moduleName)] else [])
      probes:  (fun _ => [concurrencyKillProbe "child-cas-interleaving"])
      sources: (fun _ => ["runtime/emmu-kv/emmu-slab-arena.ss" @@ "sha256:arena-v1"])
  }

private def testFamily : CodeContractFamily ProtoModule String CodeBindingDetail :=
  match testFamilyResult with
  | .ok fam => fam
  | .error _ => CodeContractFamily.empty ProtoModule String CodeBindingDetail

-- Both child and base layers pass `contract-and` on `goodBaseObj`
#guard match testFamily.checkAdmissible goodBaseObj with | .ok true => true | _ => false
#guard match testFamily.collectDiagnostics goodBaseObj with | .ok [] => true | _ => false

-- `policy-append` accumulates child + guard + base probes in C4 order
#guard match testFamily.collectProbes goodBaseObj with
  | .ok ps => ps.contains pTrace && ps.contains pFault && ps.contains pBoundary &&
              ps.contains (concurrencyKillProbe "child-cas-interleaving")
  | .error _ => false

-- `policy-append` accumulates production source files across C4 layers
#guard match testFamily.collectSources goodBaseObj with
  | .ok srcs =>
      srcs.contains ("runtime/emmu-kv/tier-dram-bank.ss" @@ "sha256:dram-v1") &&
      srcs.contains ("runtime/emmu-kv/emmu-slab-arena.ss" @@ "sha256:arena-v1")
  | .error _ => false

-- Stale digest, mental-model-only, and vacuous receipts all fail `contract-and`
#guard match testFamily.checkAdmissible staleDigestObj with | .ok false => true | _ => false
#guard match testFamily.checkAdmissible mentalModelObj with | .ok false => true | _ => false
#guard match testFamily.checkAdmissible vacuousObj with | .ok false => true | _ => false

/-! ## 4. Declarative `def_code_bound_protocol` Macro (Zero `by decide` Boilerplate) -/

@[instance_reducible] private def trivialBaseProto : Protocol Nat Unit where
  inv n := n ≥ 0
  authorized _ _ := True
  transition n _ n' := n' = n + 1
  step_sound _ _ _ _ _ hTr := by omega

def_code_bound_protocol macroDramProto (Nat, Unit) where
  protocol: trivialBaseProto
  subject:  realSubject
  probes:   [pTrace, pFault]

#guard macroDramProto.obligation.dischargedBy (goodReceipt realSubject "digest-v1") "digest-v1" == true
#guard macroDramProto.obligation.dischargedBy (vacuousReceipt realSubject "digest-v1") "digest-v1" == false

/-! ## 5. `CertifiedObject` + `realCodeSlotObligation` + Digest-Patch Invalidation -/

private inductive SlotKey where
  | subject
  | digest
  | receipt
  | probes
  | docNote
  deriving DecidableEq, BEq, Hashable, Repr

private def SlotVal : SlotKey → Type
  | .subject => CodeSubject
  | .digest => String
  | .receipt => RefutationReceipt
  | .probes => List AdversarialProbe
  | .docNote => String

private def slotObl : Obligation SlotKey (fun k => Option (SlotVal k)) :=
  realCodeSlotObligation .subject .digest .receipt .probes id id id id

private def digestPatch : Patch SlotKey (fun k => Option (SlotVal k)) :=
  Patch.set .digest (some "digest-v2")

private def docOnlyPatch : Patch SlotKey (fun k => Option (SlotVal k)) :=
  Patch.set .docNote (some "updated doc comment")

-- Touching `.digest` invalidates the empirical certificate; touching `.docNote` reuses it
#guard !(changedDependencies slotObl digestPatch).isEmpty == true
#guard (changedDependencies slotObl docOnlyPatch).isEmpty == true

/-! ## 6. Scheme-Style Receipt Macros & `ReceiptBridge` Cross-Audit Tests -/

private def macroObl :=
  code_bound_obligation realSubject
    probes: [pTrace, pFault]

private def macroRec :=
  code_bound_receipt realSubject
    digest:       "digest-v1"
    observations: [observedPass pTrace "digest-v1", observedPass pFault "digest-v1"]

#guard macroObl.dischargedBy macroRec "digest-v1" == true
#guard macroObl.dischargedBy macroRec "digest-v2" == false

private def sampleSuiteEntry : RefuteSuiteEntry :=
  { name := "emmu-kv-tier-dram-bank"
    specPath := "dev/proofs/quint/emmu_kv_tier_dram_bank_spec.qnt"
    mainMod := "emmu_kv_tier_dram_bank_spec"
    traces := 10
    maxSteps := 25
    sourceFiles := ["runtime/emmu-kv/tier-dram-bank.ss"]
    implCmd := "gxi"
    implArgs := ["t/conformance/tier-dram-bank-itf-conformance.ss"]
    faultAnchor := "a"
    faultMutant := "b" }

private def sampleDiskDigests : List (String × String) :=
  [ ("runtime/emmu-kv/tier-dram-bank.ss", "a1b2c3d4e5f6a1b2c3d4e5f6a1b2c3d4"),
    ("dev/proofs/quint/emmu_kv_tier_dram_bank_spec.qnt", "11223344556677881122334455667788"),
    ("t/conformance/tier-dram-bank-itf-conformance.ss", "99887766554433229988776655443322") ]

private def sampleLiveSubject : CodeSubject :=
  code_subject "emmu-kv-tier-dram-bank"
    sources: ["runtime/emmu-kv/tier-dram-bank.ss" @@ "a1b2c3d4e5f6a1b2c3d4e5f6a1b2c3d4"]
    spec:    ("dev/proofs/quint/emmu_kv_tier_dram_bank_spec.qnt" @@ "11223344556677881122334455667788")
    oracle:  ("t/conformance/tier-dram-bank-itf-conformance.ss" @@ "99887766554433229988776655443322")

private def renderedLiveReceipts : String :=
  renderLiveReceiptsModule "SampleLiveReceipts" false
    [{ targetName := "emmu-kv-tier-dram-bank"
       subject := sampleLiveSubject
       targetDigest := "deadbeef01234567deadbeef01234567"
       traceCount := 10
       killCount := 1 }]

-- Round-trip: rendered Lean receipt module parses back cleanly and passes strict cross-audit
private def parsedFromRendered : List DeclaredCodeSubject :=
  parseLeanCodeSubjects renderedLiveReceipts

#guard parsedFromRendered.length == 1
#guard (auditDeclaredSubjects parsedFromRendered [sampleSuiteEntry] sampleDiskDigests true).isEmpty == true

-- Comments containing fake `code_subject` examples are ignored by the parser
private def commentedFakeLean : String :=
  "-- code_subject \"ignored\" sources: [] spec: (\"a\" @@ \"b\") oracle: (\"c\" @@ \"d\")\n" ++
  "/- code_subject \"ignored2\" sources: [] spec: (\"a\" @@ \"b\") oracle: (\"c\" @@ \"d\") -/\n" ++
  renderedLiveReceipts

#guard (parseLeanCodeSubjects commentedFakeLean).length == 1

-- Strict cross-audit rejects placeholder digests ("live-sha")
private def placeholderDeclared : DeclaredCodeSubject :=
  { moduleId := "emmu-kv-tier-dram-bank"
    sourceFiles := [("runtime/emmu-kv/tier-dram-bank.ss", "live-sha")]
    specFile := ("dev/proofs/quint/emmu_kv_tier_dram_bank_spec.qnt", "11223344556677881122334455667788")
    oracleFile := ("t/conformance/tier-dram-bank-itf-conformance.ss", "99887766554433229988776655443322") }

#guard (auditDeclaredSubjects [placeholderDeclared] [sampleSuiteEntry] sampleDiskDigests true).contains
  (.placeholderDigest "emmu-kv-tier-dram-bank" "runtime/emmu-kv/tier-dram-bank.ss" "live-sha") == true

-- Strict cross-audit rejects stale/drifted file digests
private def driftedDeclared : DeclaredCodeSubject :=
  { moduleId := "emmu-kv-tier-dram-bank"
    sourceFiles := [("runtime/emmu-kv/tier-dram-bank.ss", "00000000000000000000000000000000")]
    specFile := ("dev/proofs/quint/emmu_kv_tier_dram_bank_spec.qnt", "11223344556677881122334455667788")
    oracleFile := ("t/conformance/tier-dram-bank-itf-conformance.ss", "99887766554433229988776655443322") }

#guard (auditDeclaredSubjects [driftedDeclared] [sampleSuiteEntry] sampleDiskDigests true).contains
  (.digestMismatch "emmu-kv-tier-dram-bank" "runtime/emmu-kv/tier-dram-bank.ss"
    "00000000000000000000000000000000" "a1b2c3d4e5f6a1b2c3d4e5f6a1b2c3d4") == true

-- Identifier sanitizer produces clean camelCase identifiers
#guard sanitizeLeanIdent "emmu-kv-tier-disk-store" == "emmuKvTierDiskStore"

/-! ## 6b. Zero-Boilerplate `CodeBoundEntry`, `bind_code_contract`, `bind_code_protocol`, and `def_code_contract_suite` -/

private def sampleEntry : CodeBoundEntry :=
  { layerName := "emmu-kv-tier-dram-bank"
    subject := realSubject
    probes := [pTrace, pFault]
    digest := "sha256:dram-v1"
    receipt := goodReceipt realSubject "sha256:dram-v1" }

bind_code_contract directBoundEntry
  entry: sampleEntry
  extra_probes: [pBoundary]

@[instance_reducible] private def sampleUnitSpec : Protocol Nat Bool where
  inv n := n ≤ 64
  authorized _ _ := True
  transition _ _ n' := n' ≤ 64
  step_sound _ _ _ _ _ hTr := hTr

bind_code_protocol directBoundProtocol (Nat, Bool)
  protocol: sampleUnitSpec
  entry: sampleEntry
  extra_probes: [pBoundary]

def_code_contract_suite directBoundSuite
  entries: [directBoundEntry]

-- Verify drift rejection and compact 1-line-per-receipt `def_live_receipt` emission
#guard (CodeBoundEntry.admitted { sampleEntry with digest := "sha256:drifted" }) == false
#guard (renderedLiveReceipts.splitOn "def_live_receipt ").length == 2
#guard (renderedLiveReceipts.splitOn "all_live_entries_admitted").length == 2
#guard (renderedLiveReceipts.splitOn "\n").length <= 36
#guard (parseLeanCodeSubjects renderedLiveReceipts).length == 1
#guard ((parseLeanCodeSubjects renderedLiveReceipts).head?.map (·.moduleId)) ==
  some "emmu-kv-tier-dram-bank"

-- Exercise `def_live_receipt` directly in-kernel
def_live_receipt inlineLiveDram "emmu-kv-tier-dram-bank"
  sources: ["runtime/emmu-kv/tier-dram-bank.ss" @@ "sha256:dram-v1"]
  spec:    ("dev/proofs/quint/emmu_kv_tier_dram_bank_spec.qnt" @@ "sha256:spec-v1")
  oracle:  ("dev/proofs/conformance/tier-dram-bank-itf-conformance.ss" @@ "sha256:oracle-v1")
  digest:  "sha256:dram-v1"
  probes:  [conformanceProbe "emmu-kv-tier-dram-bank:itf-conformance",
            faultKillProbe "emmu-kv-tier-dram-bank:non-vacuity-fault-kill",
            boundaryKillProbe "child-boundary-kill"]

#guard inlineLiveDramEntry.admitted == true
#guard inlineLiveDramSubject.boundToRealCode == true

-- Regression: long (>160-char) spec/source paths MUST discharge in O(1) kernel depth without maxRecDepth overflow
def_live_receipt inlineLiveLongPath "long-path-regression-target"
  sources: ["deep/nested/domain/module/path/implementation_artifact_source_file.ext" @@ "sha256:long-src-v1"]
  spec:    ("specs/formal/nested/very_long_directory_name_for_adversarial_governance_and_oracle_hardening/very_long_specification_filename_exceeding_one_hundred_sixty_characters_cleanly.qnt" @@ "sha256:long-spec-v1")
  oracle:  ("tests/conformance/nested/long_path_regression_oracle_test_harness.ext" @@ "sha256:long-oracle-v1")
  digest:  "sha256:long-bundle-v1"
  probes:  [conformanceProbe "long-path-regression-target:conformance",
            faultKillProbe "long-path-regression-target:fault-kill"]

#guard inlineLiveLongPathEntry.admitted == true
#guard inlineLiveLongPathSubject.boundToRealCode == true

-- Exercise `def_code_protocol_suite` (shared default protocol + per-item overrides)
def_code_protocol_suite (Nat, Bool)
  default_protocol: sampleUnitSpec {
  bind: suiteBaseProtocol     entry: inlineLiveDramEntry
  bind: suiteRequiredProtocol entry: inlineLiveDramEntry
    require_probes: [boundaryKillProbe "child-boundary-kill"]
  bind: suiteOverrideProtocol protocol: sampleUnitSpec entry: inlineLiveDramEntry
    extra_probes: [faultKillProbe "extra-suite-fault"]
}

/-! ## 6c. Live `[REFUTE-PROBE]` Attestation, `require_probes:`, Domain Binding Audit & Lexical Hygiene -/

private def sampleEntryWithLiveBoundary : CodeBoundEntry :=
  { sampleEntry with
    probes := [pTrace, pFault, pBoundary]
    receipt :=
      code_bound_receipt realSubject
        digest: "sha256:dram-v1"
        observations:
          [ observedPass pTrace "sha256:dram-v1",
            observedPass pFault "sha256:dram-v1",
            observedPass pBoundary "sha256:dram-v1" ] }

bind_code_contract requiredProbeEntry
  entry:          sampleEntryWithLiveBoundary
  require_probes: [pBoundary]

bind_code_protocol requiredProbeProtocol (Nat, Bool)
  protocol:       sampleUnitSpec
  entry:          sampleEntryWithLiveBoundary
  require_probes: [pBoundary]

-- RED TEAM: requiring an unattested probe MUST fail `admitted`!
#guard (sampleEntry.requireProbes [concurrencyKillProbe "unattested:never-ran"]).admitted == false

-- Live `[REFUTE-PROBE]` stdout parser & cache-line round-trip
private def sampleOracleStdout : String :=
  String.intercalate "\n"
    [ "unrelated info line"
    , "[REFUTE-PROBE] kind=concurrency id=fabric-session:atomic-close-fence-barrier"
    , "[REFUTE-PROBE] kind=boundary id=tier-dram-bank:unallocated-slab-fail-closed"
    , "[REFUTE-PROBE] kind=boundary id=tier-dram-bank:unallocated-slab-fail-closed"
    , "[REFUTE-PROBE] kind=unknown id=ignored" ]

#guard (parseAttestedProbes sampleOracleStdout).map AdversarialProbe.probeId ==
  ["fabric-session:atomic-close-fence-barrier", "tier-dram-bank:unallocated-slab-fail-closed"]

#guard (parseCachedProbes
  (String.intercalate "\n" ((parseAttestedProbes sampleOracleStdout).map serializeCachedProbeLine))) ==
  parseAttestedProbes sampleOracleStdout

-- Rendered receipt includes live-attested probes
private def renderedWithLiveProbes : String :=
  renderLiveReceiptsModule "TestReceipts" false
    [{ targetName := "emmu-kv-tier-dram-bank"
       subject := realSubject
       targetDigest := "sha256:dram-v1"
       traceCount := 6
       killCount := 1
       attestedProbes := parseAttestedProbes sampleOracleStdout }]

#guard (renderedWithLiveProbes.splitOn "concurrencyKillProbe \"fabric-session:atomic-close-fence-barrier\"").length == 2
#guard (renderedWithLiveProbes.splitOn "boundaryKillProbe \"tier-dram-bank:unallocated-slab-fail-closed\"").length == 2

-- Domain proof-binding coverage parser & bidirectional audit
private def sampleDomainProofSrc : String :=
  "-- comment: bind_code_contract fake entry: ignoredEntry\n" ++
  "bind_code_contract myContract\n" ++
  "  entry: Kontinuum.LiveRefutationReceipts.emmuKvTierDramBankEntry\n" ++
  "  proves: [sampleDomainTheoremA, sampleDomainTheoremB]\n"

private def sampleUnwitnessedSrc : String :=
  "bind_code_contract bareContract\n" ++
  "  entry: Kontinuum.LiveRefutationReceipts.emmuKvTierDramBankEntry\n"

private def sampleDanglingSrc : String :=
  "bind_code_contract staleContract\n" ++
  "  entry: Kontinuum.LiveRefutationReceipts.removedTargetEntry\n" ++
  "  proves: [sampleDomainTheoremA]\n"

#guard (parseDomainProofBindings sampleDomainProofSrc).map DomainProofBinding.entryBaseIdent ==
  ["emmuKvTierDramBankEntry"]

#guard (parseDomainProofBindings sampleDomainProofSrc).map DomainProofBinding.hasTheoremWitness ==
  [true]

#guard (parseDomainProofBindings sampleUnwitnessedSrc).map DomainProofBinding.hasTheoremWitness ==
  [false]

#guard (auditDomainProofBindings ["emmu-kv-tier-dram-bank"]
  ((parseDomainProofBindings sampleDomainProofSrc).map fun b => ("DramSafety.lean", b)) true).isEmpty

#guard (auditDomainProofBindings ["emmu-kv-tier-dram-bank", "unbound-target"]
  ((parseDomainProofBindings sampleDomainProofSrc).map fun b => ("DramSafety.lean", b))) ==
  [.unboundSuiteTarget "unbound-target" "unboundTargetEntry"]

-- RED TEAM: dangling binding referencing a removed/renamed suite target MUST be caught!
#guard (auditDomainProofBindings ["emmu-kv-tier-dram-bank"]
  (((parseDomainProofBindings sampleDomainProofSrc).map fun b => ("DramSafety.lean", b)) ++
   ((parseDomainProofBindings sampleDanglingSrc).map fun b => ("Stale.lean", b)))) ==
  [.danglingDomainBinding "Stale.lean" "staleContract"
    "Kontinuum.LiveRefutationReceipts.removedTargetEntry"]

-- RED TEAM: missing `proves:` witness MUST be caught when `requireWitness = true`!
#guard (auditDomainProofBindings ["emmu-kv-tier-dram-bank"]
  ((parseDomainProofBindings sampleUnwitnessedSrc).map fun b => ("Bare.lean", b)) true) ==
  [.missingTheoremWitness "Bare.lean" "bareContract"
    "Kontinuum.LiveRefutationReceipts.emmuKvTierDramBankEntry"]

-- First-class theorem-backed real-code contract (`CertifiedDomainContract` via `proves: [...]`)
private theorem sampleDomainTheoremA (n : Nat) : n + 0 = n := Nat.add_zero n
private theorem sampleDomainTheoremB (n : Nat) : 0 + n = n := Nat.zero_add n

bind_code_contract witnessedContract
  entry:          sampleEntryWithLiveBoundary
  require_probes: [pBoundary]
  proves:         [sampleDomainTheoremA, sampleDomainTheoremB]

bind_code_contract singleWitnessContract
  entry:  sampleEntry
  proves: [sampleDomainTheoremA]

example : (∀ n : Nat, n + 0 = n) ∧ (∀ n : Nat, 0 + n = n) :=
  witnessedContractCertified.theoremProof

example : witnessedContractCertified.entry.receipt.targetDigest =
    witnessedContractCertified.entry.digest :=
  witnessedContractCertified.no_digest_drift

example : witnessedContractCertified.entry.subject.sourceFiles ≠ [] :=
  witnessedContractCertified.nonempty_sources

example : ∀ n : Nat, n + 0 = n :=
  singleWitnessContractCertified.theoremProof

-- Lexical hygiene regression: `as` remains a normal local binder even with
-- `LeanPoo.Object.CodeContractSyntax` and `LeanPoo.Deriving.DictionaryCompiler` imported.
private def lexicalHygieneAsBinder : List Nat → Nat
  | [] => 0
  | a :: as => a + lexicalHygieneAsBinder as

#guard lexicalHygieneAsBinder [1, 2, 3] == 6

/-! ## 7. Kernel Axiom Audits (Zero `sorryAx`, Zero `native_decide`) -/

#print axioms LeanPoo.Object.CodeBoundEntry.admitted_implies_discharged
#print axioms LeanPoo.Object.CodeBoundEntry.admitted_implies_slot_holds
#print axioms LeanPoo.Object.CodeBoundEntry.admitted_implies_receipt_admitted
#print axioms LeanPoo.Object.CodeBoundEntry.admitted_implies_subject_bound
#print axioms LeanPoo.Object.CodeBoundEntry.admitted_of_observedPass_map
#print axioms LeanPoo.Object.CodeBoundEntry.rejects_digest_drift
#print axioms LeanPoo.Object.CodeBoundEntry.rejects_empty_sources
#print axioms LeanPoo.Object.CodeBoundEntry.digest_patch_invalidates_slot
#print axioms LeanPoo.Object.CodeBoundEntry.unrelated_layerTag_patch_preserves_slot
#print axioms LeanPoo.Object.CodeBoundEntry.requireProbes_rejects_unattested
#print axioms LeanPoo.Object.CertifiedDomainContract.discharged
#print axioms LeanPoo.Object.CertifiedDomainContract.slotHolds
#print axioms LeanPoo.Object.CertifiedDomainContract.no_digest_drift
#print axioms LeanPoo.Object.CertifiedDomainContract.nonempty_sources
#print axioms LeanPoo.Object.CertifiedDomainContract.all_probes_attested
#print axioms LeanPoo.Object.CertifiedDomainContract.has_live_conformance_pass
#print axioms LeanPoo.Object.CertifiedDomainContract.has_active_refutation_kill
#print axioms witnessedContract_admitted
#print axioms witnessedContract_slot_holds
#print axioms witnessedContractCertified
#print axioms singleWitnessContractCertified
#print axioms requiredProbeEntry_admitted
#print axioms requiredProbeEntry_slot_holds
#print axioms requiredProbeProtocol_admitted
#print axioms requiredProbeProtocol_discharges_base
#print axioms LeanPoo.Verification.parseAttestedProbeLine_rejects_noise
#print axioms LeanPoo.Verification.parseCachedProbeLine_rejects_noise
#print axioms LeanPoo.Verification.decodeProbeFields_rejects_empty_id
#print axioms LeanPoo.Verification.decodeProbeFields_rejects_unknown_kind
#print axioms LeanPoo.Verification.decodeProbeFields_kind_roundtrip
#print axioms LeanPoo.Verification.auditDomainProofBindings_rejects_unbound
#print axioms LeanPoo.Verification.auditDomainProofBindings_rejects_dangling
#print axioms LeanPoo.Verification.auditDomainProofBindings_rejects_missing_witness
#print axioms LeanPoo.Verification.auditDomainProofBindings_accepts_when_all_bound
#print axioms directBoundEntry_admitted
#print axioms directBoundEntry_slot_holds
#print axioms directBoundProtocol_admitted
#print axioms directBoundProtocol_discharges_base
#print axioms directBoundSuite_all_admitted
#print axioms inlineLiveDram_entry_admitted
#print axioms inlineLiveDram_receipt_admitted
#print axioms inlineLiveDram_subject_bound
#print axioms suiteBaseProtocol_admitted
#print axioms suiteRequiredProtocol_admitted
#print axioms suiteRequiredProtocol_discharges_base
#print axioms suiteOverrideProtocol_admitted
#print axioms suiteOverrideProtocol_discharges_base
#print axioms LeanPoo.Functional.ObjectContract.empiricalPhase_nil_iff
#print axioms LeanPoo.Functional.ObjectContract.refineWithCodeRefutation_accepts_iff
#print axioms LeanPoo.Functional.ObjectContract.refineWithCodeRefutation_rejects_mental_model
#print axioms LeanPoo.Functional.ObjectContract.refineWithCodeRefutation_rejects_digest_drift
#print axioms LeanPoo.Functional.ObjectContract.refineWithCodeRefutation_rejects_vacuous_oracle
#print axioms LeanPoo.Functional.ObjectContract.refineWithCodeRefutation_stack
#print axioms LeanPoo.Functional.ObjectContract.validateObject_refineWithCodeRefutation
#print axioms LeanPoo.Functional.ObjectContract.validated_code_bound_binding
#print axioms LeanPoo.Object.CodeContractFamily.empty_cacheSound
#print axioms LeanPoo.Object.CodeContractFamily.extendLayer_cacheSound
#print axioms LeanPoo.Object.CodeContractFamily.contractAnd_true_iff
#print axioms LeanPoo.Object.CodeContractFamily.contractAnd_rejects_of_any_false
#print axioms LeanPoo.Object.CodeContractFamily.policyAppend_mem_iff
#print axioms LeanPoo.Object.CodeContractFamily.policyAppend_preserves_layer_probes
#print axioms LeanPoo.Object.CodeContractFamily.policyAppend_preserves_layer_sources
#print axioms LeanPoo.Proof.CertifiedObject.withObligation
#print axioms LeanPoo.Proof.touched_dependency_in_pending
#print axioms LeanPoo.Proof.digest_patch_invalidates_realCodeSlotObligation
#print axioms LeanPoo.Proof.subject_patch_invalidates_realCodeSlotObligation
#print axioms LeanPoo.Proof.probes_patch_invalidates_realCodeSlotObligation
#print axioms LeanPoo.Proof.unrelated_patch_preserves_empirical_obligation
#print axioms LeanPoo.Proof.applyPatch_preserves_owned_obligation
#print axioms LeanPoo.Verification.audit_rejects_empty_declared
#print axioms LeanPoo.Verification.auditFileBinding_rejects_missing_disk
#print axioms LeanPoo.Verification.auditFileBinding_rejects_placeholder_digest
#print axioms LeanPoo.Verification.auditFileBinding_rejects_digest_mismatch
#print axioms LeanPoo.Verification.audit_rejects_missing_suite_target
#print axioms LeanPoo.Verification.audit_rejects_uncovered_suite_target
#print axioms LeanPoo.Verification.audit_rejects_missing_source_in_suite
/-! ## Transitive Oracle Include Hashing Tests -/

private def sampleOracleWithIncludes : String :=
  "; (include \"commented-out.ss\")\n" ++
  "(include \"~~lib/_gambit#.scm\")\n" ++
  "(include \"/abs/ignored.ss\")\n" ++
  "(include \"itf-harness.ss\")\n" ++
  "// #include \"cpp-commented.h\"\n" ++
  "#include \"local_helper.h\"\n"

#guard LeanPoo.Verification.extractOracleIncludeTargets sampleOracleWithIncludes ==
  ["itf-harness.ss", "local_helper.h"]

#guard LeanPoo.Verification.oracleBundleHash "oracle-body" [] ==
  LeanPoo.Quint.hashString128 "oracle-body"

#guard LeanPoo.Verification.oracleBundleHash "oracle-body" [("itf-harness.ss", "hash-v1")] !=
  LeanPoo.Verification.oracleBundleHash "oracle-body" [("itf-harness.ss", "hash-v2")]

#print axioms LeanPoo.Verification.oracleBundleHash_standalone_eq
#print axioms LeanPoo.Verification.extractOracleIncludeTarget_skips_comments
#print axioms LeanPoo.Verification.conformance_cache_invalidated_by_oracle_include_change
#print axioms LeanPoo.Verification.audit_rejects_missing_source_in_lean
#print axioms LeanPoo.Object.CodeBoundEntry.admitted_of_inst
#print axioms LeanPoo.Object.CodeBoundEntry.requireProbes_admitted_of_subset
#print axioms LeanPoo.Object.CodeBoundEntry.requireProbes_admitted_of_inst
#print axioms LeanPoo.Object.CodeBoundEntry.withExtraProbes_admitted_of_admitted
#print axioms LeanPoo.Object.CodeBoundEntry.withExtraProbes_admitted_of_inst

end Tests.CodeBoundObjectContract
