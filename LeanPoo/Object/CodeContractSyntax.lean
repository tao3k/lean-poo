import LeanPoo.Functional.ObjectContractEmpirical
import LeanPoo.Object.CodeBoundMOP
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
        boundToCode := by decide
        hasConformanceProbe := by decide
        hasRefutationProbe := by decide)

end LeanPoo.Object.CodeContractSyntax
