import LeanPoo.Functional.ObjectContractEmpirical
import LeanPoo.Object.CodeBoundMOP
import LeanPoo.Proof.CodeBoundObject
import LeanPoo.Object.CodeContractSyntax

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

/-! ## 6. Kernel Axiom Audits (Zero `sorryAx`, Zero `native_decide`) -/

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

end Tests.CodeBoundObjectContract
