import LeanPoo.Proof.Protocol
import LeanPoo.Proof.Refinement
import LeanPoo.Functional.EmpiricalRefutation

/-!
  Code-Bound Protocol Object System & Empirical Refinement
  (`LeanPoo.Proof.EmpiricalRefinement`).

  Integrates `LeanPoo.Functional.EmpiricalRefutation` directly into
  `LeanPoo.Proof.Protocol` so that a formal protocol object cannot even be
  instantiated as a `CodeBoundProtocol` without:
  1. Binding to concrete production source files (`codeSubject.boundToRealCode = true`),
  2. Declaring at least one real-code differential conformance probe, and
  3. Declaring at least one adversarial / fault-injection refutation probe.

  POO mixins (`CodeBoundProtocol.Mixin`) inherit and extend protocols
  monotonically: subclasses may tighten guards and append new adversarial probes
  (`addAdversarialMixin`, `guardWithProbeMixin`), but can NEVER silently drop
  inherited real-code bindings or parent adversarial probes.
-/

namespace LeanPoo.Proof

open LeanPoo.Functional.Transformation
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Prototype

/-! ## 1. Code-Bound Protocol Class (Hard Anti-Translation-Only Type Constraint) -/

/-- A `Protocol State Effect` structurally bound to real production code and
mandatory positive conformance + negative adversarial refutation probes. -/
class CodeBoundProtocol (State Effect : Type) extends Protocol State Effect where
  codeSubject : CodeSubject
  adversarialProbes : List AdversarialProbe
  boundToCode : codeSubject.boundToRealCode = true
  hasConformanceProbe : adversarialProbes.any (fun p => !p.expectedRejection) = true
  hasRefutationProbe : adversarialProbes.any (fun p => p.expectedRejection) = true

namespace CodeBoundProtocol

/-- Extract the declarative `RefutationObligation` from any `CodeBoundProtocol`. -/
def obligation {State Effect : Type} (P : CodeBoundProtocol State Effect) :
    RefutationObligation :=
  { subject := P.codeSubject, requiredProbes := P.adversarialProbes }

/-- Monotonic POO mixin over `CodeBoundProtocol`: transforms an inherited
code-bound protocol while preserving `codeSubject` and all inherited probes. -/
abbrev Mixin (State Effect : Type) :=
  Proto (CodeBoundProtocol State Effect) (CodeBoundProtocol State Effect)
    (CodeBoundProtocol State Effect)

/-- Apply a single mixin to a base `CodeBoundProtocol`. -/
@[instance_reducible] def applyMixin {State Effect : Type}
    (mixin : Mixin State Effect) (base : CodeBoundProtocol State Effect) :
    CodeBoundProtocol State Effect :=
  mixin base base

/-- Apply an ordered list of mixins (most-specific first, C4/POO precedence)
onto a base `CodeBoundProtocol`. -/
@[instance_reducible] def stackMixins {State Effect : Type}
    (mixins : List (Mixin State Effect)) (base : CodeBoundProtocol State Effect) :
    CodeBoundProtocol State Effect :=
  applyMixin (mixins.foldr compose identity) base

/-- POO mixin that appends additional adversarial / boundary / fault probes
without allowing removal of any inherited probe. -/
@[instance_reducible] def addAdversarialMixin {State Effect : Type}
    (extraProbes : List AdversarialProbe) : Mixin State Effect :=
  fun _ inherited =>
    { toProtocol := inherited.toProtocol
      codeSubject := inherited.codeSubject
      adversarialProbes := inherited.adversarialProbes ++ extraProbes
      boundToCode := inherited.boundToCode
      hasConformanceProbe := by
        simp [List.any_append, inherited.hasConformanceProbe]
      hasRefutationProbe := by
        simp [List.any_append, inherited.hasRefutationProbe] }

/-- POO mixin that simultaneously tightens authorization with `extraGuard` and
appends corresponding adversarial probes proving the new guard against real code. -/
@[instance_reducible] def guardWithProbeMixin {State Effect : Type}
    (extraGuard : State → Effect → Prop)
    (extraProbes : List AdversarialProbe) : Mixin State Effect :=
  fun _ inherited =>
    { toProtocol := Protocol.applyMixin (Protocol.guardMixin extraGuard) inherited.toProtocol
      codeSubject := inherited.codeSubject
      adversarialProbes := inherited.adversarialProbes ++ extraProbes
      boundToCode := inherited.boundToCode
      hasConformanceProbe := by
        simp [List.any_append, inherited.hasConformanceProbe]
      hasRefutationProbe := by
        simp [List.any_append, inherited.hasRefutationProbe] }

/-- Applying `addAdversarialMixin` extends the refutation obligation
monotonically (`extendProbes`). -/
theorem addAdversarialMixin_obligation {State Effect : Type}
    (extra : List AdversarialProbe) (base : CodeBoundProtocol State Effect) :
    (applyMixin (addAdversarialMixin extra) base).obligation =
      base.obligation.extendProbes extra := rfl

/-- Discharging a subclass obtained via `addAdversarialMixin` strictly implies
discharging the inherited parent protocol's refutation obligation. -/
theorem addAdversarialMixin_discharges_parent {State Effect : Type}
    (extra : List AdversarialProbe) (base : CodeBoundProtocol State Effect)
    (receipt : RefutationReceipt) (digest : String)
    (hDis : (applyMixin (addAdversarialMixin extra) base).obligation.dischargedBy receipt digest = true) :
    base.obligation.dischargedBy receipt digest = true :=
  extendProbes_monotone_obligation base.obligation extra receipt digest hDis

/-- Discharging a subclass obtained via `guardWithProbeMixin` strictly implies
discharging the inherited parent protocol's refutation obligation. -/
theorem guardWithProbeMixin_discharges_parent {State Effect : Type}
    (extraGuard : State → Effect → Prop)
    (extra : List AdversarialProbe) (base : CodeBoundProtocol State Effect)
    (receipt : RefutationReceipt) (digest : String)
    (hDis : (applyMixin (guardWithProbeMixin extraGuard extra) base).obligation.dischargedBy receipt digest = true) :
    base.obligation.dischargedBy receipt digest = true :=
  extendProbes_monotone_obligation base.obligation extra receipt digest hDis

end CodeBoundProtocol

/-! ## 2. Certified Empirical Protocol (Formal Unbounded Proof + Live Code Refutation) -/

/-- Joint certificate combining:
1. An unbounded formal `CodeBoundProtocol State Effect`,
2. A live `RefutationReceipt` bound to the exact current real-code digest, and
3. Kernel proof that the receipt discharges every declared conformance and
   adversarial probe obligation. -/
structure CertifiedEmpiricalProtocol (State Effect : Type) where
  protocol : CodeBoundProtocol State Effect
  currentDigest : String
  receipt : RefutationReceipt
  discharged : protocol.obligation.dischargedBy receipt currentDigest = true

namespace CertifiedEmpiricalProtocol

/-- Unbounded formal trace soundness is preserved directly on any
`CertifiedEmpiricalProtocol`. -/
theorem trace_sound {State Effect : Type}
    (C : CertifiedEmpiricalProtocol State Effect)
    {s0 s1 : State} {tr : List Effect}
    (hInit : C.protocol.inv s0)
    (hTr : AuthorizedTrace C.protocol.toProtocol.toEffectSystem s0 tr s1) :
    C.protocol.inv s1 :=
  C.protocol.toProtocol.trace_sound hInit hTr

/-- Every `CertifiedEmpiricalProtocol` carries an admitted live receipt bound
to its exact `codeSubject` and `currentDigest`. -/
theorem receipt_admitted {State Effect : Type}
    (C : CertifiedEmpiricalProtocol State Effect) :
    C.receipt.admitted C.protocol.codeSubject C.currentDigest = true := by
  have h := C.discharged
  unfold RefutationObligation.dischargedBy at h
  exact (Bool.and_eq_true _ _).mp h |>.1

/-- Every declared adversarial / conformance probe on a
`CertifiedEmpiricalProtocol` was genuinely executed and satisfied on
`currentDigest`. -/
theorem every_probe_satisfied {State Effect : Type}
    (C : CertifiedEmpiricalProtocol State Effect)
    (p : AdversarialProbe) (hMem : p ∈ C.protocol.adversarialProbes) :
    ∃ obs ∈ C.receipt.observations,
      obs.probe = p ∧ obs.satisfied C.currentDigest = true := by
  have h := C.discharged
  unfold RefutationObligation.dischargedBy CodeBoundProtocol.obligation at h
  have hAll := (Bool.and_eq_true _ _).mp h |>.2
  rw [List.all_eq_true] at hAll
  have hAny := hAll p hMem
  rw [List.any_eq_true] at hAny
  rcases hAny with ⟨obs, hObsMem, hObsOk⟩
  have ⟨hEq, hSat⟩ := (Bool.and_eq_true _ _).mp hObsOk
  exact ⟨obs, hObsMem, by simpa using hEq, hSat⟩

/-- Every `CertifiedEmpiricalProtocol` is non-vacuous: its receipt contains at
least one actively killed adversarial/fault probe on `currentDigest`. -/
theorem non_vacuous_refutation {State Effect : Type}
    (C : CertifiedEmpiricalProtocol State Effect) :
    ∃ obs ∈ C.receipt.observations,
      obs.isActiveRefutationKill C.currentDigest = true := by
  have hAdm := C.receipt_admitted
  unfold RefutationReceipt.admitted at hAdm
  simp only [Bool.and_eq_true] at hAdm
  have hAny := hAdm.1.2
  rw [List.any_eq_true] at hAny
  exact hAny

/-- Product composition of two independent `CertifiedEmpiricalProtocol`s
preserves both unbounded formal trace invariants and both empirical receipts. -/
theorem product_joint_discharged
    {S1 E1 S2 E2 : Type}
    (C1 : CertifiedEmpiricalProtocol S1 E1)
    (C2 : CertifiedEmpiricalProtocol S2 E2) :
    RefutationObligation.jointDischarged
      C1.protocol.obligation C2.protocol.obligation
      C1.receipt C2.receipt C1.currentDigest C2.currentDigest = true := by
  unfold RefutationObligation.jointDischarged
  simp [C1.discharged, C2.discharged]

end CertifiedEmpiricalProtocol

end LeanPoo.Proof
