import LeanPoo.Functional.ObjectContractEmpirical
import LeanPoo.Object.CodeBoundMOP
import LeanPoo.Object.CodeBoundModule
import LeanPoo.Proof.EmpiricalRefinement
import LeanPoo.Proof.CodeBoundObject

/-!
  Scheme-Style Declarative Syntax Layer for Real-Code POO Contracts
  (`LeanPoo.Object.CodeContractSyntax`).

  Provides concise, lexically scoped (`scoped syntax`), Scheme-keyword-argument
  abstractions (`sources:`, `spec:`, `oracle:`, `layer:`, `guard:`, `contract:`,
  `binding:`, `detail:`, `check:`, `probes:`, `protocol:`, `subject:`) inspired
  by Gerbil Scheme's `:clan/poo/mop` (`contract-and`, `policy-append`).

  Key hygiene properties:
  - Every keyword ends with `:` and every rule is `scoped`, so ordinary Lean
    identifiers (`subject`, `check`, `contract`, `probes`, `detail`, `sources`)
    are NEVER reserved or polluted anywhere in the codebase.
  - Every macro elaborates strictly into `LeanPoo`'s verified `ObjectContract`,
    `CodeContractFamily`, `CodeBoundObject`, and `CodeBoundProtocol` kernel
    primitives — zero extra dispatch engines and zero unchecked escapes.
-/

namespace LeanPoo.Object.CodeContractSyntax

open LeanPoo.Functional.ObjectContract
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Object
open LeanPoo.Proof

/-! ## 1. Concise Semantic Constructors for Real-Code Probes & Subjects -/

/-- Positive live differential conformance replay against real production code. -/
abbrev conformanceProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .differentialTrace, expectedRejection := false }

/-- Active injected-fault refutation kill proving non-vacuity of the oracle. -/
abbrev faultKillProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .faultInjection, expectedRejection := true }

/-- Active boundary/overflow refutation kill against real production code. -/
abbrev boundaryKillProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .boundaryOverflow, expectedRejection := true }

/-- Active permutation-invariance refutation kill against real production code. -/
abbrev permutationKillProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .permutationInvariance, expectedRejection := true }

/-- Active concurrent-interleaving refutation kill against real production code. -/
abbrev concurrencyKillProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .concurrentInterleaving, expectedRejection := true }

/-- Goal-directed counterexample attack trace synthesized to reach a dangerous
corner state and replayed live against real production code. -/
abbrev goalAttackProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .goalDirectedAttack, expectedRejection := false }

/-- Backward state-space search refutation / counterexample check (real code must reject). -/
abbrev backwardRefuteProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .backwardRefutation, expectedRejection := true }

/-- Backward state-space search defensive reachability check (real code must survive cleanly). -/
abbrev backwardReachProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .backwardRefutation, expectedRejection := false }

/-- Optimization-refinement counterexample check (real code must reject broken optimization). -/
abbrev optimizationRefuteProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .optimizationRefinement, expectedRejection := true }

/-- Optimization-refinement equivalence check (real optimized code must agree with spec). -/
abbrev optimizationEquivProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .optimizationRefinement, expectedRejection := false }

/-- Algebraic-law counterexample / tightness check (real code must reject law-breaking input/order). -/
abbrev algebraicLawRefuteProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .algebraicLaw, expectedRejection := true }

/-- Algebraic-law preservation check (real code must satisfy the algebraic law on witness). -/
abbrev algebraicLawHoldProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .algebraicLaw, expectedRejection := false }

/-- Theoretical-bound counterexample / no-go check (real code must reject bound-violating path). -/
abbrev theoreticalBoundRefuteProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .theoreticalBound, expectedRejection := true }

/-- Theoretical-bound satisfaction check (real code must uphold cost/energy/convergence bound). -/
abbrev theoreticalBoundHoldProbe (probeId : String) : AdversarialProbe :=
  { probeId := probeId, kind := .theoreticalBound, expectedRejection := false }

/-- Build a satisfied positive or negative `ProbeObservation` on `digest`. -/
abbrev observedPass (probe : AdversarialProbe) (digest : String) : ProbeObservation :=
  { probe := probe
    executed := true
    targetDigestObserved := digest
    observedRejected := probe.expectedRejection }

/-- Helper for `<&>` infix contract refinement: strengthens an `ObjectContract.Contract`
with a `(binding, mapDetail)` real-code empirical refutation pair. -/
abbrev refineWithCodePair {Carrier : Type u} {Key Value Detail : Type}
    (contract : Contract Carrier Key Value Detail)
    (spec : CodeBinding Carrier × (CodeBindingDetail → Detail)) :
    Contract Carrier Key Value Detail :=
  refineWithCodeRefutation contract spec.1 spec.2

/-- Monoidal contract refinement operator (`contract <&> (binding, mapDetail)`):
strengthens an `ObjectContract.Contract` with a real-code empirical refutation
phase while preserving all existing structural checks and parent obligations. -/
scoped infixl:65 " <&> " => refineWithCodePair

/-- Single declarative C4 prototype layer extension step for `code_contract_family`. -/
def layerStep {α Key Value Detail : Type} [C4Dispatch α] [DecidableEq Key]
    (protoName : String)
    (contract : Contract α Key Value Detail)
    (binding : CodeBinding α)
    (mapDetail : CodeBindingDetail → Detail)
    (path : List Key := [])
    (family : CodeContractFamily α Key Detail) :
    Except MultimethodError (CodeContractFamily α Key Detail) :=
  family.extendLayer
    { protoName := protoName
      contract := contract
      binding := binding
      mapDetail := mapDetail
      path := path }

/-- Single declarative C4 `contract-and` guard + `policy-append` probe step. -/
def guardStep {α Key Detail : Type} [C4Dispatch α]
    (protoName : String)
    (guardCheck : α → List (Issue Key Detail))
    (extraProbes : α → List AdversarialProbe)
    (extraSources : α → List (String × String) := fun _ => [])
    (family : CodeContractFamily α Key Detail) :
    Except MultimethodError (CodeContractFamily α Key Detail) :=
  family.extendGuard protoName guardCheck extraProbes extraSources

/-! ## 2. Scoped Scheme-Style Keyword Syntax Macros -/

/-- Pair a production file path with its content digest:
`"runtime/emmu-kv/tier-dram-bank.ss" @@ "sha256:dram-v1"`. -/
scoped syntax:70 term:71 " @@ " term:71 : term

macro_rules
  | `($path:term @@ $digest:term) => `(($path, $digest))

/-- Declarative Scheme-style real-code `CodeSubject` constructor:
```lean
code_subject "emmu-kv-tier-dram-bank"
  sources: ["runtime/emmu-kv/tier-dram-bank.ss" @@ "sha256:dram-v1"]
  spec:    ("dev/proofs/quint/emmu_kv_tier_dram_bank_spec.qnt" @@ "sha256:spec-v1")
  oracle:  ("dev/proofs/conformance/tier-dram-bank-itf-conformance.ss" @@ "sha256:oracle-v1")
```
-/
scoped syntax "code_subject " term
  " sources: " term
  " spec: " term
  " oracle: " term : term

macro_rules
  | `(code_subject $id sources: $srcs spec: $sp oracle: $orac) =>
    `(({ moduleId := $id
         sourceFiles := $srcs
         specFile := $sp
         oracleFile := $orac } : LeanPoo.Functional.EmpiricalRefutation.CodeSubject))

/-- Declarative Scheme-style real-code `RefutationObligation` constructor:
```lean
code_bound_obligation mySubject
  probes: [conformanceProbe "trace", faultKillProbe "fault"]
```
-/
scoped syntax "code_bound_obligation " term
  " probes: " term : term

macro_rules
  | `(code_bound_obligation $subj probes: $ps) =>
    `(({ subject := $subj
         requiredProbes := $ps } : LeanPoo.Functional.EmpiricalRefutation.RefutationObligation))

/-- Declarative Scheme-style real-code `RefutationReceipt` constructor:
```lean
code_bound_receipt mySubject
  digest:       myDigest
  observations: [observedPass pTrace myDigest, observedPass pFault myDigest]
```
-/
scoped syntax "code_bound_receipt " term
  " digest: " term
  " observations: " term : term

macro_rules
  | `(code_bound_receipt $subj digest: $dig observations: $obs) =>
    `(({ subject := $subj
         targetDigest := $dig
         observations := $obs } : LeanPoo.Functional.EmpiricalRefutation.RefutationReceipt))

/-- Clauses accepted inside a `code_contract_family` block (each elaborates to
C4 CLOS-MOP `contract-and` + `policy-append` contributions). -/
declare_syntax_cat codeContractClause

scoped syntax "layer: " term
  " contract: " term
  " binding: " term
  " detail: " term : codeContractClause

scoped syntax "layer: " term
  " contract: " term
  " binding: " term
  " detail: " term
  " path: " term : codeContractClause

scoped syntax "guard: " term
  " check: " term
  " probes: " term : codeContractClause

scoped syntax "guard: " term
  " check: " term
  " probes: " term
  " sources: " term : codeContractClause

/-- Declarative Scheme-style C4 real-code contract family block:
```lean
code_contract_family (ProtoModule, String, CodeBindingDetail) {
  layer: "BaseDramBank"
    contract: baseStructuralContract
    binding:  protoCodeBinding
    detail:   id
  layer: "ChildDramBank"
    contract: baseStructuralContract
    binding:  childCodeBinding
    detail:   id
}
```
Evaluates to `Except MultimethodError (CodeContractFamily ProtoModule String CodeBindingDetail)`. -/
scoped syntax "code_contract_family " "(" term "," term "," term ")" " {" codeContractClause* "}" : term

/-- Internal Scheme-style recursive clause expander (left-to-right composition). -/
scoped syntax "code_contract_fold% " "(" term ")" " | " codeContractClause* " |" : term

macro_rules
  | `(code_contract_fold% ($acc) | |) => `($acc)
  | `(code_contract_fold% ($acc) | layer: $proto contract: $c binding: $b detail: $d $[$rest:codeContractClause]* |) =>
    `(code_contract_fold%
        (Except.bind $acc (LeanPoo.Object.CodeContractSyntax.layerStep $proto $c $b $d []))
        | $[$rest:codeContractClause]* |)
  | `(code_contract_fold% ($acc) | layer: $proto contract: $c binding: $b detail: $d path: $p $[$rest:codeContractClause]* |) =>
    `(code_contract_fold%
        (Except.bind $acc (LeanPoo.Object.CodeContractSyntax.layerStep $proto $c $b $d $p))
        | $[$rest:codeContractClause]* |)
  | `(code_contract_fold% ($acc) | guard: $proto check: $chk probes: $ps $[$rest:codeContractClause]* |) =>
    `(code_contract_fold%
        (Except.bind $acc (LeanPoo.Object.CodeContractSyntax.guardStep $proto $chk $ps))
        | $[$rest:codeContractClause]* |)
  | `(code_contract_fold% ($acc) | guard: $proto check: $chk probes: $ps sources: $srcs $[$rest:codeContractClause]* |) =>
    `(code_contract_fold%
        (Except.bind $acc (LeanPoo.Object.CodeContractSyntax.guardStep $proto $chk $ps $srcs))
        | $[$rest:codeContractClause]* |)
  | `(code_contract_family ($carrier, $key, $det) { $[$clauses:codeContractClause]* }) =>
    `(code_contract_fold%
        (Except.ok (LeanPoo.Object.CodeContractFamily.empty $carrier $key $det))
        | $[$clauses:codeContractClause]* |)

/-- Declarative Scheme-style real-code `CodeBoundProtocol` definition macro.
Automatically discharges `boundToCode`, `hasConformanceProbe`, and
`hasRefutationProbe` at compile time via `by decide` — statically refusing
mental-model-only (`sources: []`) or vacuous (missing conformance/fault kill)
declarations with zero proof boilerplate. -/
scoped syntax "def_code_bound_protocol " ident " (" term "," term ")" " where "
  "protocol: " term
  " subject: " term
  " probes: " term : command

macro_rules
  | `(def_code_bound_protocol $name ($st, $eff) where
        protocol: $proto
        subject: $subj
        probes: $ps) =>
    `(@[instance_reducible] def $name : LeanPoo.Proof.CodeBoundProtocol $st $eff where
        toProtocol := $proto
        codeSubject := $subj
        adversarialProbes := $ps
        boundToCode := by
          first
          | (simp [LeanPoo.Functional.EmpiricalRefutation.CodeSubject.boundToRealCode]; done)
          | decide
        hasConformanceProbe := by decide
        hasRefutationProbe := by decide)

/-! ## 3. Zero-Boilerplate Direct Real-Code Binding Macros -/

/-- Right-nested conjunction fold over one or more theorem terms for `proves: [...]`. -/
scoped syntax "proof_conj% " "[" term,* "]" : term

macro_rules
  | `(proof_conj% [$t:term]) => `($t)
  | `(proof_conj% [$t:term, $ts:term,*]) =>
      `(And.intro $t (proof_conj% [$ts,*]))

/-- Attach a live real-code `CodeBoundEntry` directly inside any domain Lean
proof file (`dev/proofs/lean/*.lean`) in 2–4 lines:
```lean
bind_code_contract tierDiskStoreContract
  entry:          Kontinuum.LiveRefutationReceipts.emmuKvTierDiskStoreEntry
  require_probes: [faultKillProbe "tier-disk-store:inplace-corrupt-self-heal"]
  proves:         [diskReadWriteRoundtrip, diskCorruptSelfHealSafe]
```
Automatically defines `<name> : CodeBoundEntry`, kernel-proves
`<name>_admitted : <name>.admitted = true` via `by decide`, derives
`<name>_slot_holds : <name>.slotObligationHolds`, and when `proves: [...]` is
given, constructs `<name>Certified : CertifiedDomainContract _` coupling the
unbounded domain theorem(s) directly to the live real-code receipt. -/
scoped syntax "bind_code_contract " ident
  " entry: " term : command

scoped syntax "bind_code_contract " ident
  " entry: " term
  " proves: " "[" term,+ "]" : command

scoped syntax "bind_code_contract " ident
  " entry: " term
  " require_probes: " term : command

scoped syntax "bind_code_contract " ident
  " entry: " term
  " require_probes: " term
  " proves: " "[" term,+ "]" : command

scoped syntax "bind_code_contract " ident
  " entry: " term
  " extra_probes: " term : command

scoped syntax "bind_code_contract " ident
  " entry: " term
  " extra_probes: " term
  " proves: " "[" term,+ "]" : command

macro_rules
  | `(bind_code_contract $name entry: $entry) => do
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_admitted")
    let slotId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_slot_holds")
    `(def $name : LeanPoo.Object.CodeBoundEntry := $entry
      theorem $admId : ($name).admitted = true := by
        first
        | exact LeanPoo.Object.CodeBoundEntry.admitted_of_inst $entry
        | decide
      theorem $slotId : ($name).slotObligationHolds :=
        LeanPoo.Object.CodeBoundEntry.admitted_implies_slot_holds $name $admId)
  | `(bind_code_contract $name entry: $entry proves: [$ts:term,*]) => do
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_admitted")
    let slotId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_slot_holds")
    let certId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Certified")
    `(def $name : LeanPoo.Object.CodeBoundEntry := $entry
      theorem $admId : ($name).admitted = true := by
        first
        | exact LeanPoo.Object.CodeBoundEntry.admitted_of_inst $entry
        | decide
      theorem $slotId : ($name).slotObligationHolds :=
        LeanPoo.Object.CodeBoundEntry.admitted_implies_slot_holds $name $admId
      def $certId :=
        LeanPoo.Object.CertifiedDomainContract.ofProof $name $admId (proof_conj% [$ts,*]))
  | `(bind_code_contract $name entry: $entry require_probes: $req) => do
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_admitted")
    let slotId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_slot_holds")
    `(def $name : LeanPoo.Object.CodeBoundEntry :=
        LeanPoo.Object.CodeBoundEntry.requireProbes $entry $req
      theorem $admId : ($name).admitted = true := by
        first
        | exact LeanPoo.Object.CodeBoundEntry.requireProbes_admitted_of_inst $entry $req (by decide)
        | decide
      theorem $slotId : ($name).slotObligationHolds :=
        LeanPoo.Object.CodeBoundEntry.admitted_implies_slot_holds $name $admId)
  | `(bind_code_contract $name entry: $entry require_probes: $req proves: [$ts:term,*]) => do
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_admitted")
    let slotId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_slot_holds")
    let certId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Certified")
    `(def $name : LeanPoo.Object.CodeBoundEntry :=
        LeanPoo.Object.CodeBoundEntry.requireProbes $entry $req
      theorem $admId : ($name).admitted = true := by
        first
        | exact LeanPoo.Object.CodeBoundEntry.requireProbes_admitted_of_inst $entry $req (by decide)
        | decide
      theorem $slotId : ($name).slotObligationHolds :=
        LeanPoo.Object.CodeBoundEntry.admitted_implies_slot_holds $name $admId
      def $certId :=
        LeanPoo.Object.CertifiedDomainContract.ofProof $name $admId (proof_conj% [$ts,*]))
  | `(bind_code_contract $name entry: $entry extra_probes: $extra) => do
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_admitted")
    let slotId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_slot_holds")
    `(def $name : LeanPoo.Object.CodeBoundEntry :=
        LeanPoo.Object.CodeBoundEntry.withExtraProbes $entry $extra
      theorem $admId : ($name).admitted = true := by
        first
        | exact LeanPoo.Object.CodeBoundEntry.withExtraProbes_admitted_of_inst $entry $extra
        | decide
      theorem $slotId : ($name).slotObligationHolds :=
        LeanPoo.Object.CodeBoundEntry.admitted_implies_slot_holds $name $admId)
  | `(bind_code_contract $name entry: $entry extra_probes: $extra proves: [$ts:term,*]) => do
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_admitted")
    let slotId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_slot_holds")
    let certId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Certified")
    `(def $name : LeanPoo.Object.CodeBoundEntry :=
        LeanPoo.Object.CodeBoundEntry.withExtraProbes $entry $extra
      theorem $admId : ($name).admitted = true := by
        first
        | exact LeanPoo.Object.CodeBoundEntry.withExtraProbes_admitted_of_inst $entry $extra
        | decide
      theorem $slotId : ($name).slotObligationHolds :=
        LeanPoo.Object.CodeBoundEntry.admitted_implies_slot_holds $name $admId
      def $certId :=
        LeanPoo.Object.CertifiedDomainContract.ofProof $name $admId (proof_conj% [$ts,*]))

/-- Bind a formal `Protocol` directly to a live `CodeBoundEntry` in 3 lines:
```lean
bind_code_protocol tierDiskStoreProtocol (Nat × Nat, Bool)
  protocol: conservationBaseSpec
  entry:    emmuKvTierDiskStoreEntry
```
Elaborates to a verified `CodeBoundProtocol` (with `boundToCode`,
`hasConformanceProbe`, `hasRefutationProbe` discharged by `by decide`) plus
a kernel-checked `<name>_admitted` theorem on the underlying live entry. -/
scoped syntax "bind_code_protocol " ident " (" term "," term ")"
  " protocol: " term
  " entry: " term : command

scoped syntax "bind_code_protocol " ident " (" term "," term ")"
  " protocol: " term
  " entry: " term
  " require_probes: " term : command

scoped syntax "bind_code_protocol " ident " (" term "," term ")"
  " protocol: " term
  " entry: " term
  " extra_probes: " term : command

macro_rules
  | `(bind_code_protocol $name ($st, $eff) protocol: $proto entry: $entry) => do
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_admitted")
    `(@[instance_reducible] def $name : LeanPoo.Proof.CodeBoundProtocol $st $eff where
        toProtocol := $proto
        codeSubject := ($entry : LeanPoo.Object.CodeBoundEntry).subject
        adversarialProbes := ($entry : LeanPoo.Object.CodeBoundEntry).allProbes
        boundToCode := by
          first
          | exact LeanPoo.Object.CodeBoundEntry.admitted_implies_subject_bound $entry
              (LeanPoo.Object.CodeBoundEntry.admitted_of_inst $entry)
          | decide
        hasConformanceProbe := by decide
        hasRefutationProbe := by decide
      theorem $admId : ($entry : LeanPoo.Object.CodeBoundEntry).admitted = true := by
        first
        | exact LeanPoo.Object.CodeBoundEntry.admitted_of_inst $entry
        | decide)
  | `(bind_code_protocol $name ($st, $eff) protocol: $proto entry: $entry require_probes: $req) => do
    let baseId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Base")
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_admitted")
    let disId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_discharges_base")
    `(@[instance_reducible] def $baseId : LeanPoo.Proof.CodeBoundProtocol $st $eff where
        toProtocol := $proto
        codeSubject := ($entry : LeanPoo.Object.CodeBoundEntry).subject
        adversarialProbes := ($entry : LeanPoo.Object.CodeBoundEntry).allProbes
        boundToCode := by
          first
          | exact LeanPoo.Object.CodeBoundEntry.admitted_implies_subject_bound $entry
              (LeanPoo.Object.CodeBoundEntry.admitted_of_inst $entry)
          | decide
        hasConformanceProbe := by decide
        hasRefutationProbe := by decide
      @[instance_reducible] def $name : LeanPoo.Proof.CodeBoundProtocol $st $eff :=
        LeanPoo.Proof.CodeBoundProtocol.applyMixin
          (LeanPoo.Proof.CodeBoundProtocol.addAdversarialMixin $req)
          $baseId
      theorem $admId :
          (LeanPoo.Object.CodeBoundEntry.requireProbes $entry $req).admitted = true := by
        first
        | exact LeanPoo.Object.CodeBoundEntry.requireProbes_admitted_of_inst $entry $req (by decide)
        | decide
      theorem $disId (r : LeanPoo.Functional.EmpiricalRefutation.RefutationReceipt) (digest : String)
          (hDis : ($name).obligation.dischargedBy r digest = true) :
          ($baseId).obligation.dischargedBy r digest = true :=
        LeanPoo.Proof.CodeBoundProtocol.addAdversarialMixin_discharges_parent _ _ r digest hDis)
  | `(bind_code_protocol $name ($st, $eff) protocol: $proto entry: $entry extra_probes: $extra) => do
    let baseId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Base")
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_admitted")
    let disId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_discharges_base")
    `(@[instance_reducible] def $baseId : LeanPoo.Proof.CodeBoundProtocol $st $eff where
        toProtocol := $proto
        codeSubject := ($entry : LeanPoo.Object.CodeBoundEntry).subject
        adversarialProbes := ($entry : LeanPoo.Object.CodeBoundEntry).allProbes
        boundToCode := by
          first
          | exact LeanPoo.Object.CodeBoundEntry.admitted_implies_subject_bound $entry
              (LeanPoo.Object.CodeBoundEntry.admitted_of_inst $entry)
          | decide
        hasConformanceProbe := by decide
        hasRefutationProbe := by decide
      @[instance_reducible] def $name : LeanPoo.Proof.CodeBoundProtocol $st $eff :=
        LeanPoo.Proof.CodeBoundProtocol.applyMixin
          (LeanPoo.Proof.CodeBoundProtocol.addAdversarialMixin $extra)
          $baseId
      theorem $admId : ($entry : LeanPoo.Object.CodeBoundEntry).admitted = true := by
        first
        | exact LeanPoo.Object.CodeBoundEntry.admitted_of_inst $entry
        | decide
      theorem $disId (r : LeanPoo.Functional.EmpiricalRefutation.RefutationReceipt) (digest : String)
          (hDis : ($name).obligation.dischargedBy r digest = true) :
          ($baseId).obligation.dischargedBy r digest = true :=
        LeanPoo.Proof.CodeBoundProtocol.addAdversarialMixin_discharges_parent _ _ r digest hDis)

/-- Compose a list of live `CodeBoundEntry`s into a C4 CLOS-MOP
`CodeContractFamily` (`contract-and` + `policy-append`) in 2–3 lines:
```lean
def_code_contract_suite kontinuumRuntimeContracts
  entries:  allLiveEntries
  admitted: all_live_entries_admitted
```
Defines `<name>Entries`, `<name>Family`, kernel-proves `<name>_all_admitted`
and `<name>_all_slots_hold`, and verifies C4 CLOS-MOP family admissibility.
When `admitted:` is supplied, `<name>_all_admitted` reuses the compositional
proof directly (O(1) kernel memory even for large multi-target suites). -/
scoped syntax "def_code_contract_suite " ident
  " entries: " term : command

scoped syntax "def_code_contract_suite " ident
  " entries: " term
  " admitted: " term : command

macro_rules
  | `(def_code_contract_suite $name entries: $es) => do
    let entriesId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Entries")
    let famId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Family")
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_all_admitted")
    let slotsId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_all_slots_hold")
    `(def $entriesId : List LeanPoo.Object.CodeBoundEntry := $es
      def $famId := LeanPoo.Object.CodeBoundEntry.buildFamily $entriesId
      theorem $admId : ($entriesId).all LeanPoo.Object.CodeBoundEntry.admitted = true := by
        decide
      theorem $slotsId : ∀ entry ∈ $entriesId, entry.slotObligationHolds := by
        intro entry hMem
        have hAll := List.all_eq_true.mp $admId
        exact LeanPoo.Object.CodeBoundEntry.admitted_implies_slot_holds entry (hAll entry hMem)
      #guard LeanPoo.Object.CodeBoundEntry.familyAdmitsAll $entriesId == true)
  | `(def_code_contract_suite $name entries: $es admitted: $admProof) => do
    let entriesId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Entries")
    let famId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Family")
    let admId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_all_admitted")
    let slotsId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_all_slots_hold")
    `(def $entriesId : List LeanPoo.Object.CodeBoundEntry := $es
      def $famId := LeanPoo.Object.CodeBoundEntry.buildFamily $entriesId
      theorem $admId : ($entriesId).all LeanPoo.Object.CodeBoundEntry.admitted = true :=
        $admProof
      theorem $slotsId : ∀ entry ∈ $entriesId, entry.slotObligationHolds := by
        intro entry hMem
        have hAll := List.all_eq_true.mp $admId
        exact LeanPoo.Object.CodeBoundEntry.admitted_implies_slot_holds entry (hAll entry hMem)
      #guard LeanPoo.Object.CodeBoundEntry.familyAdmitsAll $entriesId == true)

/-! ## 4. Compact Declarative Live Receipt & Protocol-Suite Macros -/

/-- Declarative Scheme-style live receipt definition macro used by both
machine-emitted `LiveRefutationReceipts.lean` modules and hand-authored suites:
```lean
def_live_receipt tierDramBank "emmu-kv-tier-dram-bank"
  sources: ["runtime/emmu-kv/tier-dram-bank.ss" @@ "sha256:dram-v1"]
  spec:    ("dev/proofs/quint/emmu_kv_tier_dram_bank_spec.qnt" @@ "sha256:spec-v1")
  oracle:  ("t/conformance/tier-dram-bank-itf-conformance.ss" @@ "sha256:oracle-v1")
  digest:  "sha256:bundle-v1"
  probes:  [conformanceProbe "emmu-kv-tier-dram-bank:itf-conformance",
            faultKillProbe "emmu-kv-tier-dram-bank:non-vacuity-fault-kill"]
```
Hygienically elaborates into `<name>Subject`, `<name>Digest`, `<name>Probes`,
`<name>Receipt`, `<name>Entry`, plus O(1)-memory compositional kernel proofs
`<name>_entry_admitted`, `<name>_receipt_admitted`, and `<name>_subject_bound`
with zero `sorryAx` and zero `native_decide`. -/
scoped syntax "def_live_receipt " ident str
  " sources: " term
  " spec: " term
  " oracle: " term
  " digest: " term
  " probes: " term : command

macro_rules
  | `(def_live_receipt $name:ident $modId:str
        sources: $srcs
        spec: $sp
        oracle: $orac
        digest: $dig
        probes: $ps) => do
    let subjId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Subject")
    let digId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Digest")
    let probesId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Probes")
    let recId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Receipt")
    let entryId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "Entry")
    let entryAdmId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_entry_admitted")
    let recAdmId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_receipt_admitted")
    let subjBndId := Lean.mkIdentFrom name.raw (name.getId.appendAfter "_subject_bound")
    let modTerm : Lean.TSyntax `term := ⟨modId.raw⟩
    `(def $subjId : LeanPoo.Functional.EmpiricalRefutation.CodeSubject :=
        code_subject $modTerm sources: $srcs spec: $sp oracle: $orac
      def $digId : String := $dig
      def $probesId : List LeanPoo.Functional.EmpiricalRefutation.AdversarialProbe := $ps
      def $recId : LeanPoo.Functional.EmpiricalRefutation.RefutationReceipt :=
        { subject := $subjId
          targetDigest := $digId
          observations := ($probesId).map (fun p =>
            LeanPoo.Object.CodeContractSyntax.observedPass p $digId) }
      def $entryId : LeanPoo.Object.CodeBoundEntry :=
        { layerName := $modTerm
          subject := $subjId
          probes := $probesId
          digest := $digId
          receipt := $recId }
      theorem $entryAdmId : ($entryId).admitted = true :=
        LeanPoo.Object.CodeBoundEntry.admitted_of_observedPass_map
          $modTerm ["CodeBoundRoot"] $subjId $probesId $digId []
          (by simp [$subjId:term, LeanPoo.Functional.EmpiricalRefutation.CodeSubject.boundToRealCode])
          (by simp [$digId:term])
          (by decide)
          (by decide)
      instance : LeanPoo.Object.AdmittedCodeBoundEntry $entryId := ⟨$entryAdmId⟩
      theorem $recAdmId : ($recId).admitted $subjId $digId = true :=
        LeanPoo.Object.CodeBoundEntry.admitted_implies_receipt_admitted $entryId $entryAdmId
      theorem $subjBndId : ($subjId).boundToRealCode = true :=
        LeanPoo.Object.CodeBoundEntry.admitted_implies_subject_bound $entryId $entryAdmId)

/-- Clauses accepted inside a `def_code_protocol_suite` block. Each clause
elaborates directly into `bind_code_protocol` using the suite's shared
`default_protocol:` unless overridden with an explicit per-entry `protocol:`. -/
declare_syntax_cat codeProtocolSuiteItem

scoped syntax "bind: " ident " entry: " term : codeProtocolSuiteItem
scoped syntax "bind: " ident " entry: " term " require_probes: " term : codeProtocolSuiteItem
scoped syntax "bind: " ident " entry: " term " extra_probes: " term : codeProtocolSuiteItem
scoped syntax "bind: " ident " protocol: " term " entry: " term : codeProtocolSuiteItem
scoped syntax "bind: " ident " protocol: " term " entry: " term " require_probes: " term : codeProtocolSuiteItem
scoped syntax "bind: " ident " protocol: " term " entry: " term " extra_probes: " term : codeProtocolSuiteItem

/-- Declarative Scheme-style batch protocol binding macro that eliminates
repetitive `(State, Effect)` and `protocol:` boilerplate across multi-target
downstream suites while preserving every kernel-checked `CodeBoundProtocol`,
`<name>_admitted`, and `<name>_discharges_base` theorem:
```lean
def_code_protocol_suite (Nat × Nat, Bool)
  default_protocol: conservationBaseSpec {
  bind: turnQuiescentProtocol entry: turnQuiescentConfigGovernorEntry
  bind: tierDramBankProtocol  entry: emmuKvTierDramBankEntry
    require_probes: [boundaryKillProbe "tier-dram-bank:unallocated-slab-fail-closed"]
}
```
-/
scoped syntax "def_code_protocol_suite " "(" term "," term ")"
  " default_protocol: " term:arg
  " {" codeProtocolSuiteItem* "}" : command

macro_rules
  | `(def_code_protocol_suite ($st, $eff) default_protocol: $dp { $[$items:codeProtocolSuiteItem]* }) => do
    let cmds : Array (Lean.TSyntax `command) ← items.mapM fun item => match item with
      | `(codeProtocolSuiteItem| bind: $name:ident entry: $entry) =>
          `(command| bind_code_protocol $name ($st, $eff) protocol: $dp entry: $entry)
      | `(codeProtocolSuiteItem| bind: $name:ident entry: $entry require_probes: $req) =>
          `(command| bind_code_protocol $name ($st, $eff) protocol: $dp entry: $entry require_probes: $req)
      | `(codeProtocolSuiteItem| bind: $name:ident entry: $entry extra_probes: $extra) =>
          `(command| bind_code_protocol $name ($st, $eff) protocol: $dp entry: $entry extra_probes: $extra)
      | `(codeProtocolSuiteItem| bind: $name:ident protocol: $p entry: $entry) =>
          `(command| bind_code_protocol $name ($st, $eff) protocol: $p entry: $entry)
      | `(codeProtocolSuiteItem| bind: $name:ident protocol: $p entry: $entry require_probes: $req) =>
          `(command| bind_code_protocol $name ($st, $eff) protocol: $p entry: $entry require_probes: $req)
      | `(codeProtocolSuiteItem| bind: $name:ident protocol: $p entry: $entry extra_probes: $extra) =>
          `(command| bind_code_protocol $name ($st, $eff) protocol: $p entry: $entry extra_probes: $extra)
      | _ => Lean.Macro.throwUnsupported
    pure (Lean.mkNullNode (cmds.map (·.raw)))

end LeanPoo.Object.CodeContractSyntax
