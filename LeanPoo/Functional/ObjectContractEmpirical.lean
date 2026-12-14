import LeanPoo.Functional.ObjectContractValidation
import LeanPoo.Functional.EmpiricalRefutation

/-!
  Real-Code Empirical Refutation Extension for `LeanPoo.Functional.ObjectContract`.

  Instead of maintaining a disconnected verification wrapper outside the POO
  contract system, this module integrates real-code binding, live differential
  conformance, and active non-vacuity refutation kills directly as a composable
  `ObjectContract.refine` obligation phase (`refineWithCodeRefutation`).

  Every existing `ObjectContract` theorem (`diagnose_refine`,
  `refine_preserves_rejection`, `refine_assoc`, `validateObject_refine`, and
  `validated_binding`) applies directly to code-bound contracts.
-/

namespace LeanPoo.Functional.ObjectContract

open LeanPoo.Functional.ObjectDiagnostics
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Functional.DeclarativeMetadata

/-! ## 1. Structured Real-Code Contract Diagnostics & Adapter View -/

/-- Typed failure reason when a POO object violates its bound real-code
empirical refutation contract. -/
inductive CodeBindingDetail where
  | unboundSourceFiles (moduleId : String)
  | emptyDigest (moduleId : String)
  | subjectMismatch (expected actual : String)
  | digestDrift (expected actual : String)
  | missingConformancePass (moduleId : String)
  | vacuousOracleNoRefutationKill (moduleId : String)
  | observationFailed (probeId : String)
  | probeNotDischarged (probeId : String)
  deriving DecidableEq, Repr

/-- Pure projection extracting the real-code refutation contract slots from any
POO object carrier (analogous to `ObjectContract.View`). -/
structure CodeBinding (Carrier : Type u) where
  obligation : Carrier → RefutationObligation
  receipt : Carrier → RefutationReceipt
  currentDigest : Carrier → String

/-- Collect structured diagnostics for every failed observation in a receipt. -/
def failedObservationIssues (mapDetail : CodeBindingDetail → Detail)
    (digest : String) (observations : List ProbeObservation) (path : List Key) :
    List (Issue Key Detail) :=
  observations.filterMap fun obs =>
    if obs.satisfied digest then none
    else some (.rejected path (mapDetail (.observationFailed obs.probe.probeId)))

/-- Collect structured diagnostics for every required probe missing a matching
satisfied observation on `digest`. -/
def missingProbeIssues (mapDetail : CodeBindingDetail → Detail)
    (digest : String) (required : List AdversarialProbe)
    (observations : List ProbeObservation) (path : List Key) :
    List (Issue Key Detail) :=
  required.filterMap fun probe =>
    if observations.any (fun obs => obs.probe == probe && obs.satisfied digest) then none
    else some (.rejected path (mapDetail (.probeNotDischarged probe.probeId)))

/-- Executable `ObjectContract` obligation phase enforcing real-code binding,
digest freshness, live conformance, active non-vacuity refutation kill, and full
required-probe discharge. -/
def empiricalPhase (binding : CodeBinding Carrier)
    (mapDetail : CodeBindingDetail → Detail)
    (value : Carrier) (path : List Key) : List (Issue Key Detail) :=
  let o := binding.obligation value
  let r := binding.receipt value
  let d := binding.currentDigest value
  let subjectIssues : List (Issue Key Detail) :=
    if o.subject.boundToRealCode then []
    else [.rejected path (mapDetail (.unboundSourceFiles o.subject.moduleId))]
  let digestEmptyIssues : List (Issue Key Detail) :=
    if !d.isEmpty then []
    else [.rejected path (mapDetail (.emptyDigest o.subject.moduleId))]
  let subjectMatchIssues : List (Issue Key Detail) :=
    if r.subject == o.subject then []
    else [.rejected path (mapDetail (.subjectMismatch o.subject.moduleId r.subject.moduleId))]
  let digestMatchIssues : List (Issue Key Detail) :=
    if r.targetDigest == d then []
    else [.rejected path (mapDetail (.digestDrift d r.targetDigest))]
  let conformanceIssues : List (Issue Key Detail) :=
    if r.observations.any (ProbeObservation.isLiveConformancePass d) then []
    else [.rejected path (mapDetail (.missingConformancePass o.subject.moduleId))]
  let nonVacuityIssues : List (Issue Key Detail) :=
    if r.observations.any (ProbeObservation.isActiveRefutationKill d) then []
    else [.rejected path (mapDetail (.vacuousOracleNoRefutationKill o.subject.moduleId))]
  subjectIssues ++ digestEmptyIssues ++ subjectMatchIssues ++ digestMatchIssues ++
    conformanceIssues ++ nonVacuityIssues ++
    failedObservationIssues mapDetail d r.observations path ++
    missingProbeIssues mapDetail d o.requiredProbes r.observations path

/-! ## 2. Exact Equivalence Between `empiricalPhase` and `RefutationObligation.dischargedBy` -/

private theorem failedObservationIssues_nil_iff (mapDetail : CodeBindingDetail → Detail)
    (digest : String) (observations : List ProbeObservation) (path : List Key) :
    failedObservationIssues mapDetail digest observations path = [] ↔
      observations.all (ProbeObservation.satisfied digest) = true := by
  unfold failedObservationIssues
  rw [List.filterMap_eq_nil_iff, List.all_eq_true]
  constructor
  · intro h obs hMem
    have hNone := h obs hMem
    cases hSat : obs.satisfied digest
    · simp [hSat] at hNone
    · rfl
  · intro h obs hMem
    simp [h obs hMem]

private theorem missingProbeIssues_nil_iff (mapDetail : CodeBindingDetail → Detail)
    (digest : String) (required : List AdversarialProbe)
    (observations : List ProbeObservation) (path : List Key) :
    missingProbeIssues mapDetail digest required observations path = [] ↔
      required.all (fun p => observations.any (fun obs => obs.probe == p && obs.satisfied digest)) = true := by
  unfold missingProbeIssues
  rw [List.filterMap_eq_nil_iff, List.all_eq_true]
  constructor
  · intro h probe hMem
    have hNone := h probe hMem
    cases hAny : observations.any (fun obs => obs.probe == probe && obs.satisfied digest)
    · simp [hAny] at hNone
    · rfl
  · intro h probe hMem
    simp [h probe hMem]

private theorem ite_nil_iff {α : Type} (b : Bool) (x : α) :
    (if b = true then ([] : List α) else [x]) = [] ↔ b = true := by
  cases b <;> simp

/-- Exact soundness and completeness: `empiricalPhase` reports zero issues if and
only if the bound `RefutationObligation` is fully discharged by the receipt at
the current real-code digest. -/
theorem empiricalPhase_nil_iff (binding : CodeBinding Carrier)
    (mapDetail : CodeBindingDetail → Detail)
    (value : Carrier) (path : List Key) :
    empiricalPhase binding mapDetail value path = [] ↔
      (binding.obligation value).dischargedBy
        (binding.receipt value) (binding.currentDigest value) = true := by
  unfold empiricalPhase RefutationObligation.dischargedBy RefutationReceipt.admitted
  simp only [List.append_eq_nil_iff, ite_nil_iff, failedObservationIssues_nil_iff,
    missingProbeIssues_nil_iff, Bool.and_eq_true, and_assoc]

/-! ## 3. Native POO Contract Extension (`refineWithCodeRefutation`) -/

/-- Fluent smart constructor for a strict `ObjectContract.Contract` without
manual `validInventory := Or.inl rfl` boilerplate. -/
def Contract.strictRecord (view : View Carrier Key Value)
    (fields : List (Field Key Value Detail))
    (constraints : List (Carrier → List Key → List (Issue Key Detail)) := [])
    (obligations : Carrier → List Key → List (Issue Key Detail) := fun _ _ => []) :
    Contract Carrier Key Value Detail where
  view := view
  fields := fields
  strict := true
  constraints := constraints
  obligations := obligations
  validInventory := Or.inl rfl

/-- Extend any `ObjectContract.Contract` with a real-code empirical refutation
phase using `ObjectContract.refine`. Structural inventory, required fields,
constraints, and parent obligations remain intact and execute first. -/
def refineWithCodeRefutation (contract : Contract Carrier Key Value Detail)
    (binding : CodeBinding Carrier) (mapDetail : CodeBindingDetail → Detail) :
    Contract Carrier Key Value Detail :=
  refine contract (empiricalPhase binding mapDetail)

/-- Fluent dot-notation alias for `refineWithCodeRefutation`. -/
abbrev Contract.withCodeRefutation (contract : Contract Carrier Key Value Detail)
    (binding : CodeBinding Carrier) (mapDetail : CodeBindingDetail → Detail) :
    Contract Carrier Key Value Detail :=
  refineWithCodeRefutation contract binding mapDetail

/-- Acceptance of a code-bound `ObjectContract` holds if and only if both the
underlying POO object contract succeeds and the real-code `RefutationObligation`
is discharged on the current source digest. -/
theorem refineWithCodeRefutation_accepts_iff [DecidableEq Key]
    (contract : Contract Carrier Key Value Detail)
    (binding : CodeBinding Carrier) (mapDetail : CodeBindingDetail → Detail)
    (value : Carrier) (path : List Key) :
    diagnose (refineWithCodeRefutation contract binding mapDetail) value path = [] ↔
      diagnose contract value path = [] ∧
      (binding.obligation value).dischargedBy
        (binding.receipt value) (binding.currentDigest value) = true := by
  rw [refineWithCodeRefutation, refine_accepts_iff, empiricalPhase_nil_iff]

/-- A pure mental-model object with `sourceFiles = []` is always rejected by
`refineWithCodeRefutation`, regardless of whether its structural fields pass. -/
theorem refineWithCodeRefutation_rejects_mental_model [DecidableEq Key]
    (contract : Contract Carrier Key Value Detail)
    (binding : CodeBinding Carrier) (mapDetail : CodeBindingDetail → Detail)
    (value : Carrier) (path : List Key)
    (hNoCode : (binding.obligation value).subject.sourceFiles = []) :
    diagnose (refineWithCodeRefutation contract binding mapDetail) value path ≠ [] := by
  intro hAcc
  have hDis := (refineWithCodeRefutation_accepts_iff contract binding mapDetail value path).mp hAcc |>.2
  have hAdm : (binding.receipt value).admitted
      (binding.obligation value).subject (binding.currentDigest value) = true :=
    (Bool.and_eq_true _ _).mp hDis |>.1
  have hFalse := refutation_rejects_unbacked_translation (binding.receipt value)
    (binding.obligation value).subject (binding.currentDigest value) hNoCode
  rw [hFalse] at hAdm
  cases hAdm

/-- Any real-code digest drift (`receipt.targetDigest ≠ currentDigest`) causes
`refineWithCodeRefutation` to refuse the object. -/
theorem refineWithCodeRefutation_rejects_digest_drift [DecidableEq Key]
    (contract : Contract Carrier Key Value Detail)
    (binding : CodeBinding Carrier) (mapDetail : CodeBindingDetail → Detail)
    (value : Carrier) (path : List Key)
    (hDrift : (binding.receipt value).targetDigest ≠ binding.currentDigest value) :
    diagnose (refineWithCodeRefutation contract binding mapDetail) value path ≠ [] := by
  intro hAcc
  have hDis := (refineWithCodeRefutation_accepts_iff contract binding mapDetail value path).mp hAcc |>.2
  have hAdm : (binding.receipt value).admitted
      (binding.obligation value).subject (binding.currentDigest value) = true :=
    (Bool.and_eq_true _ _).mp hDis |>.1
  have hFalse := refutation_invalidated_by_code_drift (binding.receipt value)
    (binding.obligation value).subject (binding.currentDigest value) hDrift
  rw [hFalse] at hAdm
  cases hAdm

/-- A vacuous receipt with zero active refutation kills is always rejected by
`refineWithCodeRefutation`. -/
theorem refineWithCodeRefutation_rejects_vacuous_oracle [DecidableEq Key]
    (contract : Contract Carrier Key Value Detail)
    (binding : CodeBinding Carrier) (mapDetail : CodeBindingDetail → Detail)
    (value : Carrier) (path : List Key)
    (hNoKill : ∀ obs ∈ (binding.receipt value).observations, obs.probe.expectedRejection = false) :
    diagnose (refineWithCodeRefutation contract binding mapDetail) value path ≠ [] := by
  intro hAcc
  have hDis := (refineWithCodeRefutation_accepts_iff contract binding mapDetail value path).mp hAcc |>.2
  have hAdm : (binding.receipt value).admitted
      (binding.obligation value).subject (binding.currentDigest value) = true :=
    (Bool.and_eq_true _ _).mp hDis |>.1
  have hFalse := refutation_rejects_vacuous_oracle (binding.receipt value)
    (binding.obligation value).subject (binding.currentDigest value)
    (fun obs hMem => by simp [ProbeObservation.isActiveRefutationKill, hNoKill obs hMem])
  rw [hFalse] at hAdm
  cases hAdm

/-- Stacking two real-code contract extensions on the same `ObjectContract`
conjoins both empirical refutation obligations monotonically (`contract-and`). -/
theorem refineWithCodeRefutation_stack [DecidableEq Key]
    (contract : Contract Carrier Key Value Detail)
    (binding1 binding2 : CodeBinding Carrier)
    (mapDetail : CodeBindingDetail → Detail)
    (value : Carrier) (path : List Key) :
    diagnose (refineWithCodeRefutation
      (refineWithCodeRefutation contract binding1 mapDetail) binding2 mapDetail) value path = [] ↔
      diagnose contract value path = [] ∧
      (binding1.obligation value).dischargedBy
        (binding1.receipt value) (binding1.currentDigest value) = true ∧
      (binding2.obligation value).dischargedBy
        (binding2.receipt value) (binding2.currentDigest value) = true := by
  rw [refineWithCodeRefutation_accepts_iff, refineWithCodeRefutation_accepts_iff, and_assoc]

/-- End-to-end integration with `ObjectContract.validateObject`: successful
object validation with `refineWithCodeRefutation` as its final gate certifies
both structural conformance and real-code refutation discharge on the exact
normalized object. -/
theorem validateObject_refineWithCodeRefutation [DecidableEq Key]
    (contract : Contract Carrier Key Value Detail)
    (binding : CodeBinding Carrier) (mapDetail : CodeBindingDetail → Detail)
    (path : List Key)
    (shape : Carrier → Except (List (Issue Key Detail)) Unit)
    (fields : Carrier → Except (List (Issue Key Detail)) Carrier)
    (source checked : Carrier)
    (accepted : validateObject shape fields
      (reportGate (fun value => diagnose (refineWithCodeRefutation contract binding mapDetail) value path))
      source = .ok checked) :
    diagnose contract checked path = [] ∧
      (binding.obligation checked).dischargedBy
        (binding.receipt checked) (binding.currentDigest checked) = true := by
  have h := validateObject_refine contract (empiricalPhase binding mapDetail) path
    shape fields source checked accepted
  exact ⟨h.1, (empiricalPhase_nil_iff binding mapDetail checked path).mp h.2⟩

/-- Unified publication theorem combining `ObjectContract.validateObject`,
`refineWithCodeRefutation`, and `DeclarativeMetadata.Contract.bindEvidence`. -/
theorem validated_code_bound_binding
    [DecidableEq Key] [DecidableEq Reference] [DecidableEq Descriptor] [DecidableEq Context]
    (contract : Contract Carrier Key Value Detail)
    (binding : CodeBinding Carrier) (mapDetail : CodeBindingDetail → Detail)
    (path : List Key)
    (shape : Carrier → Except (List (Issue Key Detail)) Unit)
    (fields : Carrier → Except (List (Issue Key Detail)) Carrier)
    (source checked : Carrier)
    (accepted : validateObject shape fields
      (reportGate (fun value => diagnose (refineWithCodeRefutation contract binding mapDetail) value path))
      source = .ok checked)
    (reference : Carrier → Reference)
    (template : DeclarativeMetadata.Contract Atom Reference Result)
    (descriptor : Descriptor) (context : Context)
    (view : Result → Reference × Descriptor × Context)
    (execute : Reference → Except Cause (Result × State))
    (receipt : DeclarativeMetadata.Invocation
      (template.bindEvidence (reference checked) descriptor context view) execute (reference checked)) :
    diagnose contract checked path = [] ∧
      (binding.obligation checked).dischargedBy
        (binding.receipt checked) (binding.currentDigest checked) = true ∧
      template.rule.Holds (fun key => template.meaning key (reference checked) receipt.result) ∧
      view receipt.result = (reference checked, descriptor, context) := by
  have hVal := validateObject_refineWithCodeRefutation contract binding mapDetail path
    shape fields source checked accepted
  have hBound := validated_binding shape fields
    (reportGate (fun value => diagnose (refineWithCodeRefutation contract binding mapDetail) value path))
    source checked accepted reference template descriptor context view execute receipt
  exact ⟨hVal.1, hVal.2, hBound.2.1, hBound.2.2⟩

end LeanPoo.Functional.ObjectContract
