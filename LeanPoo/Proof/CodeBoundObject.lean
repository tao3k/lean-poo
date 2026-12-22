import LeanPoo.Proof.Object
import LeanPoo.Functional.ObjectContractEmpirical

/-!
  Real-Code Contract Obligations & Automatic Digest-Patch Invalidation on
  `LeanPoo.Proof.CertifiedObject` (`LeanPoo.Proof.CodeBoundObject`).

  Connects `ObjectContract.refineWithCodeRefutation` directly into `LeanPoo`'s
  native POO `CertifiedObject` and `Patch`/`pending`/`closePending` incremental
  proof-invalidation engine:

  1. `CertifiedObject.withObligation`: attaches any dependency-tracked
     `Obligation` to a C4-consistent `CertifiedObject`.
  2. `empiricalContractObligation`: lifts any dependency-scoped real-code
     `ObjectContract` (extended via `refineWithCodeRefutation`) into a genuine
     `LeanPoo.Proof.Obligation` whose `stable` law is kernel-proved.
  3. `realCodeSlotObligation`: binds a real-code `RefutationObligation` to
     explicit object slot keys `(subjectKey, digestKey, receiptKey, probesKey)`.
  4. **Automatic Invalidation Theorems**:
     - Touching `digestKey`, `subjectKey`, `receiptKey`, or `probesKey` in a
       `Patch` AUTOMATICALLY places the empirical refutation obligation into
       `pending`, making it impossible for `CertifiedObject.applyPatch` to reuse
       a stale receipt across real-code changes.
     - Touching unrelated object slots outside the code-binding footprint leaves
       the empirical obligation outside `pending`, enabling zero-cost certificate
       reuse across non-code edits.
-/

namespace LeanPoo.Proof

open LeanPoo.Functional.ObjectContract
open LeanPoo.Functional.EmpiricalRefutation

/-! ## 1. Attaching Obligations Directly to `CertifiedObject` -/

/-- Attach a proved `Obligation` directly to a C4-consistent `CertifiedObject`
without changing its underlying instance state. -/
def CertifiedObject.withObligation {Key : Type} {Value : Key → Type}
    {plan : Object.Plan Key Value}
    (current : CertifiedObject Key Value plan)
    (obligation : Obligation Key (fun key => Option (Value key)))
    (holds : obligation.holds current.instanceValue.state) :
    CertifiedObject Key Value plan where
  instanceValue := current.instanceValue
  obligations := current.obligations ++ [obligation]
  certificate :=
    Certificate.withObligation
      (proofObjectOfInstance current.instanceValue current.obligations)
      current.certificate obligation holds

theorem CertifiedObject.mem_withObligation {Key : Type} {Value : Key → Type}
    {plan : Object.Plan Key Value}
    (current : CertifiedObject Key Value plan)
    (obligation : Obligation Key (fun key => Option (Value key)))
    (holds : obligation.holds current.instanceValue.state) :
    obligation ∈ (current.withObligation obligation holds).obligations := by
  simp [CertifiedObject.withObligation]

/-! ## 2. Lifting Real-Code `ObjectContract`s into `LeanPoo.Proof.Obligation` -/

/-- Lift any code-bound `ObjectContract` whose `View` and `CodeBinding` depend
only on the declared `dependencies : List Key` into a genuine `LeanPoo.Proof.Obligation`
over resolved POO instance states. -/
def empiricalContractObligation
    {Key : Type} {Value : Key → Type} {FieldKey FieldVal Detail : Type}
    [DecidableEq FieldKey]
    (dependencies : List Key)
    (contract : Contract (State Key (fun k => Option (Value k))) FieldKey FieldVal Detail)
    (binding : CodeBinding (State Key (fun k => Option (Value k))))
    (mapDetail : CodeBindingDetail → Detail)
    (path : List FieldKey := [])
    (localCheck : ∀ before after : State Key (fun k => Option (Value k)),
      (∀ k, k ∈ dependencies → before k = after k) →
      diagnose (refineWithCodeRefutation contract binding mapDetail) before path =
        diagnose (refineWithCodeRefutation contract binding mapDetail) after path) :
    Obligation Key (fun k => Option (Value k)) where
  dependencies := dependencies
  holds state :=
    diagnose (refineWithCodeRefutation contract binding mapDetail) state path = []
  stable before after same hBefore := by
    rw [← localCheck before after same]
    exact hBefore

/-- Direct slot-bound real-code refutation obligation over four concrete POO
object slots (`subjectKey`, `digestKey`, `receiptKey`, `probesKey`).

The obligation holds iff all four slots are populated in the resolved object
state and the extracted `RefutationObligation` is discharged by the extracted
`RefutationReceipt` at the current source digest. -/
def realCodeSlotObligation
    {Key : Type} {Value : Key → Type}
    (subjectKey digestKey receiptKey probesKey : Key)
    (readSubject : Value subjectKey → CodeSubject)
    (readDigest : Value digestKey → String)
    (readReceipt : Value receiptKey → RefutationReceipt)
    (readProbes : Value probesKey → List AdversarialProbe) :
    Obligation Key (fun k => Option (Value k)) where
  dependencies := [subjectKey, digestKey, receiptKey, probesKey]
  holds state :=
    match state subjectKey, state digestKey, state receiptKey, state probesKey with
    | some sVal, some dVal, some rVal, some pVal =>
        ({ subject := readSubject sVal
           requiredProbes := readProbes pVal : RefutationObligation }).dischargedBy
          (readReceipt rVal) (readDigest dVal) = true
    | _, _, _, _ => False
  stable before after same hBefore := by
    have hs : before subjectKey = after subjectKey := same subjectKey (by simp)
    have hd : before digestKey = after digestKey := same digestKey (by simp)
    have hr : before receiptKey = after receiptKey := same receiptKey (by simp)
    have hp : before probesKey = after probesKey := same probesKey (by simp)
    simpa [hs, hd, hr, hp] using hBefore

/-- Fluent method binding a `CertifiedObject` directly to its four real-code
refutation slots (`subjectKey`, `digestKey`, `receiptKey`, `probesKey`). -/
def CertifiedObject.bindRealCodeSlots {Key : Type} {Value : Key → Type}
    {plan : Object.Plan Key Value}
    (current : CertifiedObject Key Value plan)
    (subjectKey digestKey receiptKey probesKey : Key)
    (readSubject : Value subjectKey → CodeSubject)
    (readDigest : Value digestKey → String)
    (readReceipt : Value receiptKey → RefutationReceipt)
    (readProbes : Value probesKey → List AdversarialProbe)
    (holds : (realCodeSlotObligation subjectKey digestKey receiptKey probesKey
      readSubject readDigest readReceipt readProbes).holds current.instanceValue.state) :
    CertifiedObject Key Value plan :=
  current.withObligation
    (realCodeSlotObligation subjectKey digestKey receiptKey probesKey
      readSubject readDigest readReceipt readProbes)
    holds

/-! ## 3. Automatic Invalidation & Reuse Theorems Under `CertifiedObject.applyPatch` -/

/-- General dependency-invalidation law: whenever a `Patch` touches ANY key in
an owned `obligation.dependencies`, that obligation is forced into `pending` so
`CertifiedObject.applyPatch` cannot reuse its old proof. -/
theorem touched_dependency_in_pending
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    {plan : Object.Plan Key Value}
    (obj : CertifiedObject Key Value plan)
    (obligation : Obligation Key (fun k => Option (Value k)))
    (patch : Patch Key (fun k => Option (Value k)))
    (hOwned : obligation ∈ obj.obligations)
    (key : Key) (hDep : key ∈ obligation.dependencies)
    (hTouched : key ∈ patch.touched) :
    obligation ∈ pending (proofObjectOfInstance obj.instanceValue obj.obligations) patch := by
  rw [mem_pending_iff]
  left
  refine ⟨hOwned, ?_⟩
  intro hUnaff
  exact hUnaff key hDep hTouched

/-- Touching the real-code `digestKey` in a `Patch` ALWAYS invalidates
`realCodeSlotObligation`, forcing fresh empirical refutation discharge before
`CertifiedObject.applyPatch` can construct the next `CertifiedObject`. -/
theorem digest_patch_invalidates_realCodeSlotObligation
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    {plan : Object.Plan Key Value}
    (obj : CertifiedObject Key Value plan)
    (subjectKey digestKey receiptKey probesKey : Key)
    (readSubject : Value subjectKey → CodeSubject)
    (readDigest : Value digestKey → String)
    (readReceipt : Value receiptKey → RefutationReceipt)
    (readProbes : Value probesKey → List AdversarialProbe)
    (patch : Patch Key (fun k => Option (Value k)))
    (hOwned : realCodeSlotObligation subjectKey digestKey receiptKey probesKey
      readSubject readDigest readReceipt readProbes ∈ obj.obligations)
    (hTouched : digestKey ∈ patch.touched) :
    realCodeSlotObligation subjectKey digestKey receiptKey probesKey
      readSubject readDigest readReceipt readProbes ∈
        pending (proofObjectOfInstance obj.instanceValue obj.obligations) patch :=
  touched_dependency_in_pending obj _ patch hOwned digestKey (by simp [realCodeSlotObligation]) hTouched

/-- Touching the real-code `subjectKey` (production source file list) in a
`Patch` ALWAYS invalidates `realCodeSlotObligation`. -/
theorem subject_patch_invalidates_realCodeSlotObligation
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    {plan : Object.Plan Key Value}
    (obj : CertifiedObject Key Value plan)
    (subjectKey digestKey receiptKey probesKey : Key)
    (readSubject : Value subjectKey → CodeSubject)
    (readDigest : Value digestKey → String)
    (readReceipt : Value receiptKey → RefutationReceipt)
    (readProbes : Value probesKey → List AdversarialProbe)
    (patch : Patch Key (fun k => Option (Value k)))
    (hOwned : realCodeSlotObligation subjectKey digestKey receiptKey probesKey
      readSubject readDigest readReceipt readProbes ∈ obj.obligations)
    (hTouched : subjectKey ∈ patch.touched) :
    realCodeSlotObligation subjectKey digestKey receiptKey probesKey
      readSubject readDigest readReceipt readProbes ∈
        pending (proofObjectOfInstance obj.instanceValue obj.obligations) patch :=
  touched_dependency_in_pending obj _ patch hOwned subjectKey (by simp [realCodeSlotObligation]) hTouched

/-- Touching `probesKey` (adding/modifying required adversarial probes) in a
`Patch` ALWAYS invalidates `realCodeSlotObligation`. -/
theorem probes_patch_invalidates_realCodeSlotObligation
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    {plan : Object.Plan Key Value}
    (obj : CertifiedObject Key Value plan)
    (subjectKey digestKey receiptKey probesKey : Key)
    (readSubject : Value subjectKey → CodeSubject)
    (readDigest : Value digestKey → String)
    (readReceipt : Value receiptKey → RefutationReceipt)
    (readProbes : Value probesKey → List AdversarialProbe)
    (patch : Patch Key (fun k => Option (Value k)))
    (hOwned : realCodeSlotObligation subjectKey digestKey receiptKey probesKey
      readSubject readDigest readReceipt readProbes ∈ obj.obligations)
    (hTouched : probesKey ∈ patch.touched) :
    realCodeSlotObligation subjectKey digestKey receiptKey probesKey
      readSubject readDigest readReceipt readProbes ∈
        pending (proofObjectOfInstance obj.instanceValue obj.obligations) patch :=
  touched_dependency_in_pending obj _ patch hOwned probesKey (by simp [realCodeSlotObligation]) hTouched

/-- Zero-cost certificate reuse law: if a `Patch` touches no key in
`obligation.dependencies` and does not re-add `obligation` as a fresh patch
obligation, then `obligation` is NOT in `pending` and `CertifiedObject.applyPatch`
transports its empirical refutation proof automatically. -/
theorem unrelated_patch_preserves_empirical_obligation
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    {plan : Object.Plan Key Value}
    (obj : CertifiedObject Key Value plan)
    (obligation : Obligation Key (fun k => Option (Value k)))
    (patch : Patch Key (fun k => Option (Value k)))
    (hDisjoint : ∀ key ∈ obligation.dependencies, key ∉ patch.touched)
    (hNotFresh : obligation ∉ patch.obligations) :
    obligation ∉ pending (proofObjectOfInstance obj.instanceValue obj.obligations) patch := by
  rw [mem_pending_iff]
  rintro (⟨_, hAff⟩ | hFresh)
  · exact hAff (fun key hDep hTouched => hDisjoint key hDep hTouched)
  · exact hNotFresh hFresh

/-- After `CertifiedObject.applyPatch`, every owned empirical obligation
continues to hold on the next resolved POO instance state. -/
theorem applyPatch_preserves_owned_obligation
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    {plan nextPlan : Object.Plan Key Value}
    (current : CertifiedObject Key Value plan)
    (patch : Patch Key (fun k => Option (Value k)))
    (next : Object.Instance Key Value nextPlan)
    (aligned : next.state = patch.apply current.instanceValue.state)
    (discharged : ∀ obligation,
      obligation ∈ pending (proofObjectOfInstance current.instanceValue current.obligations) patch →
      obligation.holds next.state)
    (obligation : Obligation Key (fun k => Option (Value k)))
    (hOwned : obligation ∈ current.obligations) :
    obligation.holds next.state := by
  have hCert := (current.applyPatch patch next aligned discharged).certificate
  exact hCert obligation (List.mem_append.mpr (Or.inl hOwned))

end LeanPoo.Proof
