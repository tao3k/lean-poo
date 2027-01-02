import LeanPoo.Functional.ObjectContractEmpirical
import LeanPoo.Object.CodeBoundMOP
import LeanPoo.Proof.CodeBoundObject

/-!
  Canonical Zero-Boilerplate Real-Code POO Carrier & Slot Schema
  (`LeanPoo.Object.CodeBoundModule`).

  Eliminates repetitive downstream plumbing (`View`, `C4Dispatch`,
  `CodeBinding`, `SlotKey`/`SlotVal`, C4 `CodeContractFamily` assembly) so any
  domain proof file under `dev/proofs/lean/` can attach a live real-code object
  contract in a few lines of declarative Scheme-style syntax:

  1. `CodeBoundEntry`: canonical prototype carrier (`[C4Dispatch CodeBoundEntry]`)
     holding a layer name, parent prototype chain, real-code `CodeSubject`,
     required `AdversarialProbe`s, live digest, `RefutationReceipt`, and
     optional domain specialization `extraProbes`.
  2. `CodeBoundEntry.standardContract`: canonical `ObjectContract` strengthened
     with `refineWithCodeRefutation` over `CodeBoundEntry.codeBinding`.
  3. `CodeSlotKey` / `CodeSlotVal` / `standardCodeSlotObligation`: canonical
     `CertifiedObject` slot schema with kernel-proved automatic invalidation
     when `.digest` changes and zero-cost reuse when `.layerTag` changes.
  4. `CodeBoundEntry.buildFamily`: one-shot C4 CLOS-MOP `CodeContractFamily`
     builder (`contract-and` + `policy-append`) over any `List CodeBoundEntry`.
-/

namespace LeanPoo.Object

open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Functional.ObjectContract
open LeanPoo.Proof

/-! ## 1. Canonical Real-Code POO Carrier (`CodeBoundEntry`) -/

set_option genSizeOf false
set_option genInjectivity false

/-- Canonical prototype carrier binding a named contract layer to a live
real-code `CodeSubject`, required `AdversarialProbe`s, content digest, and
empirical `RefutationReceipt`. -/
structure CodeBoundEntry where
  layerName : String
  parentLayers : List String := ["CodeBoundRoot"]
  subject : CodeSubject
  probes : List AdversarialProbe
  digest : String
  receipt : RefutationReceipt
  extraProbes : List AdversarialProbe := []
  deriving BEq, Repr

namespace CodeBoundEntry

/-- C4 precedence chain for a `CodeBoundEntry` (`layerName :: parentLayers`). -/
def precedenceChain (entry : CodeBoundEntry) : List String :=
  entry.layerName :: entry.parentLayers

instance : C4Dispatch CodeBoundEntry where
  precedence entry := entry.precedenceChain

/-- Combined base receipt-verified probes and domain-specialized `extraProbes`. -/
def allProbes (entry : CodeBoundEntry) : List AdversarialProbe :=
  entry.probes ++ entry.extraProbes

/-- Attach additional domain-specific adversarial probes for C4 `policy-append`
and `CodeBoundProtocol` specialization without mutating the base receipt probes. -/
def withExtraProbes (entry : CodeBoundEntry) (ps : List AdversarialProbe) : CodeBoundEntry :=
  { entry with extraProbes := entry.extraProbes ++ ps }

/-- Strengthen `entry`'s kernel-checked `probes` requirement with live-attested
domain probes. Because `codeBinding.obligation` requires EVERY probe in
`entry.probes` to be discharged by `entry.receipt` at `entry.digest`, calling
`requireProbes` causes `admitted` (`by decide`) to FAIL unless each required
probe was actually executed and passed in the live receipt. -/
def requireProbes (entry : CodeBoundEntry) (req : List AdversarialProbe) : CodeBoundEntry :=
  { entry with probes := entry.probes ++ req }

/-- Override the C4 prototype layer name and parent chain of a `CodeBoundEntry`. -/
def withLayer (entry : CodeBoundEntry) (layer : String)
    (parents : List String := ["CodeBoundRoot"]) : CodeBoundEntry :=
  { entry with layerName := layer, parentLayers := parents }

/-- Canonical `ObjectContract.View` exposing `moduleId` from `entry.subject`. -/
def view : View CodeBoundEntry String String where
  isObject _ := true
  prototype entry := !entry.precedenceChain.isEmpty
  names _ := ["moduleId"]
  lookup entry key := if key == "moduleId" then some entry.subject.moduleId else none

/-- Canonical structural `ObjectContract` requiring a non-empty `moduleId`. -/
def structuralContract : Contract CodeBoundEntry String String CodeBindingDetail :=
  Contract.strictRecord view
    [ { name := "moduleId"
        check := fun v path =>
          if v.isEmpty then [.rejected path (.unboundSourceFiles v)] else [] } ]

/-- Canonical `CodeBinding` extracting the real-code `RefutationObligation`,
live `RefutationReceipt`, and current content digest from a `CodeBoundEntry`. -/
def codeBinding : CodeBinding CodeBoundEntry where
  obligation entry :=
    { subject := entry.subject
      requiredProbes := entry.probes }
  receipt entry := entry.receipt
  currentDigest entry := entry.digest

/-- Canonical real-code `ObjectContract` (`structuralContract` refined with
`codeBinding` via `refineWithCodeRefutation`). -/
def standardContract : Contract CodeBoundEntry String String CodeBindingDetail :=
  refineWithCodeRefutation structuralContract codeBinding id

/-- Boolean kernel-reducible admission predicate for `standardContract`. -/
abbrev admitted (entry : CodeBoundEntry) : Bool :=
  (diagnose standardContract entry []).isEmpty

/-! ## 2. Canonical `CertifiedObject` Real-Code Slot Schema -/

/-- Canonical five-slot key schema for real-code `CertifiedObject` certificates. -/
inductive CodeSlotKey where
  | subject
  | digest
  | receipt
  | probes
  | layerTag
  deriving DecidableEq, BEq, Hashable, Repr

/-- Slot value family for `CodeSlotKey`. -/
def CodeSlotVal : CodeSlotKey → Type
  | .subject => CodeSubject
  | .digest => String
  | .receipt => RefutationReceipt
  | .probes => List AdversarialProbe
  | .layerTag => String

/-- Canonical `CertifiedObject` real-code refutation slot obligation. -/
def standardCodeSlotObligation :
    Obligation CodeSlotKey (fun k => Option (CodeSlotVal k)) :=
  realCodeSlotObligation .subject .digest .receipt .probes id id id id

/-- Project a `CodeBoundEntry` into the canonical `CodeSlotKey` POO state. -/
def slotState (entry : CodeBoundEntry) :
    LeanPoo.Proof.State CodeSlotKey (fun k => Option (CodeSlotVal k))
  | .subject => some entry.subject
  | .digest => some entry.digest
  | .receipt => some entry.receipt
  | .probes => some entry.probes
  | .layerTag => some entry.layerName

/-- Proposition asserting that `standardCodeSlotObligation` holds on `entry.slotState`. -/
abbrev slotObligationHolds (entry : CodeBoundEntry) : Prop :=
  standardCodeSlotObligation.holds entry.slotState

instance (entry : CodeBoundEntry) : Decidable entry.slotObligationHolds := by
  dsimp [slotObligationHolds, standardCodeSlotObligation, realCodeSlotObligation, slotState]
  infer_instance

/-! ## 3. One-Shot C4 CLOS-MOP `CodeContractFamily` Assembly -/

/-- Build a complete C4 CLOS-MOP `CodeContractFamily` (`contract-and`
admissibility + `policy-append` diagnostics, probes, and production sources)
directly from a flat `List CodeBoundEntry`, with zero manual `View`,
`C4Dispatch`, or per-layer guard boilerplate. -/
def buildFamily (entries : List CodeBoundEntry) (rootLayer : String := "CodeBoundRoot") :
    Except MultimethodError (CodeContractFamily CodeBoundEntry String CodeBindingDetail) := do
  let base ← (CodeContractFamily.empty CodeBoundEntry String CodeBindingDetail).extendLayer
    { protoName := rootLayer
      contract := structuralContract
      binding := codeBinding
      mapDetail := id }
  entries.foldlM (fun fam entry =>
    fam.extendGuard
      entry.layerName
      (fun cur =>
        if cur.digest.isEmpty then [.rejected [] (.emptyDigest cur.subject.moduleId)] else [])
      (fun _ => entry.allProbes)
      (fun _ => entry.subject.sourceFiles))
    base

/-- Check that `buildFamily entries rootLayer` succeeds and admits EVERY entry
in `entries` through the C4 CLOS-MOP `contract-and` dispatcher. -/
def familyAdmitsAll (entries : List CodeBoundEntry) (rootLayer : String := "CodeBoundRoot") :
    Bool :=
  match buildFamily entries rootLayer with
  | .error _ => false
  | .ok fam =>
      entries.all fun entry =>
        match fam.checkAdmissible entry with
        | .ok true => true
        | _ => false

/-! ## 4. Reusable Kernel-Proved Soundness & Digest-Invalidation Theorems -/

/-- If `entry.admitted = true`, then its real-code `RefutationObligation` is
genuinely discharged by `entry.receipt` at `entry.digest`. -/
theorem admitted_implies_discharged (entry : CodeBoundEntry)
    (hAdm : entry.admitted = true) :
    (codeBinding.obligation entry).dischargedBy entry.receipt entry.digest = true := by
  have hNil : diagnose standardContract entry [] = [] := List.isEmpty_iff.mp hAdm
  have hAcc := (refineWithCodeRefutation_accepts_iff structuralContract codeBinding id entry []).mp hNil
  exact hAcc.2

/-- If `entry.admitted = true`, then `standardCodeSlotObligation` holds on
`entry.slotState` automatically (zero extra `by decide` required). -/
theorem admitted_implies_slot_holds (entry : CodeBoundEntry)
    (hAdm : entry.admitted = true) :
    entry.slotObligationHolds := by
  dsimp [slotObligationHolds, standardCodeSlotObligation, realCodeSlotObligation, slotState]
  exact admitted_implies_discharged entry hAdm

/-- If `entry.admitted = true`, then its underlying `RefutationReceipt` is
admitted for `(entry.subject, entry.digest)`. -/
theorem admitted_implies_receipt_admitted (entry : CodeBoundEntry)
    (hAdm : entry.admitted = true) :
    entry.receipt.admitted entry.subject entry.digest = true := by
  have hDis := admitted_implies_discharged entry hAdm
  unfold RefutationObligation.dischargedBy codeBinding at hDis
  exact (Bool.and_eq_true _ _ |>.mp hDis).1

/-- If `entry.admitted = true`, then its `CodeSubject` is bound to real code. -/
theorem admitted_implies_subject_bound (entry : CodeBoundEntry)
    (hAdm : entry.admitted = true) :
    entry.subject.boundToRealCode = true := by
  have hRec := admitted_implies_receipt_admitted entry hAdm
  unfold RefutationReceipt.admitted at hRec
  simp only [Bool.and_eq_true] at hRec
  exact hRec.1.1.1.1.1.1

/-- O(1)-string-comparison kernel admission theorem for canonical entries whose
receipt observations are `probes.map (fun p => observedPass p digest)`. Avoids
O(K^2 * |str|) byte-by-byte kernel string reduction in `by decide`, allowing
large multi-target `LiveRefutationReceipts` suites to type-check in constant
kernel memory with zero `sorryAx` and zero `native_decide`. -/
theorem admitted_of_observedPass_map
    (layerName : String) (parentLayers : List String)
    (subject : CodeSubject) (probes : List AdversarialProbe) (digest : String)
    (extraProbes : List AdversarialProbe)
    (hBound : subject.boundToRealCode = true)
    (hDigest : digest.isEmpty = false)
    (hConf : probes.any (fun p => !p.expectedRejection) = true)
    (hKill : probes.any (fun p => p.expectedRejection) = true) :
    CodeBoundEntry.admitted
      { layerName := layerName
        parentLayers := parentLayers
        subject := subject
        probes := probes
        digest := digest
        receipt :=
          { subject := subject
            targetDigest := digest
            observations := probes.map (fun p =>
              { probe := p
                executed := true
                targetDigestObserved := digest
                observedRejected := p.expectedRejection }) }
        extraProbes := extraProbes } = true := by
  let entry : CodeBoundEntry :=
    { layerName := layerName
      parentLayers := parentLayers
      subject := subject
      probes := probes
      digest := digest
      receipt :=
        { subject := subject
          targetDigest := digest
          observations := probes.map (fun p =>
            { probe := p
              executed := true
              targetDigestObserved := digest
              observedRejected := p.expectedRejection }) }
      extraProbes := extraProbes }
  have hMod : subject.moduleId.isEmpty = false := by
    unfold CodeSubject.boundToRealCode at hBound
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBound
    exact hBound.1.1.1.1.1.1
  have hModNe : subject.moduleId ≠ "" := by
    intro hEq
    simp [hEq] at hMod
  have hStruct : diagnose structuralContract entry [] = [] := by
    simp [structuralContract, Contract.strictRecord, diagnose, extras, required,
          LeanPoo.Functional.ObjectDiagnostics.andThen,
          LeanPoo.Functional.ObjectDiagnostics.all,
          view, precedenceChain, entry, hModNe]
  have hDis : (codeBinding.obligation entry).dischargedBy entry.receipt entry.digest = true := by
    unfold RefutationObligation.dischargedBy codeBinding RefutationReceipt.admitted
    dsimp only [entry]
    have hConfObs :
        (probes.map (fun p =>
          ({ probe := p, executed := true, targetDigestObserved := digest,
             observedRejected := p.expectedRejection } : ProbeObservation))).any
          (ProbeObservation.isLiveConformancePass digest) = true := by
      rw [List.any_map]
      simpa [Function.comp, ProbeObservation.isLiveConformancePass, ProbeObservation.satisfied] using hConf
    have hKillObs :
        (probes.map (fun p =>
          ({ probe := p, executed := true, targetDigestObserved := digest,
             observedRejected := p.expectedRejection } : ProbeObservation))).any
          (ProbeObservation.isActiveRefutationKill digest) = true := by
      rw [List.any_map]
      simpa [Function.comp, ProbeObservation.isActiveRefutationKill, ProbeObservation.satisfied] using hKill
    have hAllSat :
        (probes.map (fun p =>
          ({ probe := p, executed := true, targetDigestObserved := digest,
             observedRejected := p.expectedRejection } : ProbeObservation))).all
          (ProbeObservation.satisfied digest) = true := by
      rw [List.all_map, List.all_eq_true]
      intro p _
      simp [ProbeObservation.satisfied]
    have hAllReq :
        probes.all (fun p =>
          (probes.map (fun q =>
            ({ probe := q, executed := true, targetDigestObserved := digest,
               observedRejected := q.expectedRejection } : ProbeObservation))).any
            (fun o => o.probe == p && o.satisfied digest)) = true := by
      rw [List.all_eq_true]
      intro p hMem
      rw [List.any_map, List.any_eq_true]
      exact ⟨p, hMem, by simp [ProbeObservation.satisfied]⟩
    simp only [hBound, hDigest, beq_self_eq_true, Bool.not_false,
               hConfObs, hKillObs, hAllSat, hAllReq, Bool.and_self]
  have hNil : diagnose standardContract entry [] = [] :=
    (refineWithCodeRefutation_accepts_iff structuralContract codeBinding id entry []).mpr
      ⟨hStruct, hDis⟩
  exact List.isEmpty_iff.mpr hNil

/-- Any digest drift between `entry.receipt.targetDigest` and `entry.digest`
deterministically causes `standardContract` to reject `entry`. -/
theorem rejects_digest_drift (entry : CodeBoundEntry)
    (hDrift : entry.receipt.targetDigest ≠ entry.digest) :
    diagnose standardContract entry [] ≠ [] :=
  refineWithCodeRefutation_rejects_digest_drift
    structuralContract codeBinding id entry [] hDrift

/-- Any mental-model-only entry (`entry.subject.sourceFiles = []`) is
deterministically rejected by `standardContract`. -/
theorem rejects_empty_sources (entry : CodeBoundEntry)
    (hEmpty : entry.subject.sourceFiles = []) :
    diagnose standardContract entry [] ≠ [] :=
  refineWithCodeRefutation_rejects_mental_model
    structuralContract codeBinding id entry [] hEmpty

/-- Touching `.digest` in a `CertifiedObject` `Patch` ALWAYS forces
`standardCodeSlotObligation` into `pending`, preventing stale receipt reuse. -/
theorem digest_patch_invalidates_slot
    {plan : Object.Plan CodeSlotKey CodeSlotVal}
    (cert : CertifiedObject CodeSlotKey CodeSlotVal plan)
    (patch : Patch CodeSlotKey (fun k => Option (CodeSlotVal k)))
    (hOwned : standardCodeSlotObligation ∈ cert.obligations)
    (hTouched : CodeSlotKey.digest ∈ patch.touched) :
    standardCodeSlotObligation ∈
      pending (proofObjectOfInstance cert.instanceValue cert.obligations) patch :=
  digest_patch_invalidates_realCodeSlotObligation
    cert .subject .digest .receipt .probes id id id id patch hOwned hTouched

/-- Touching only `.layerTag` (outside the four real-code binding slots) leaves
`standardCodeSlotObligation` outside `pending` for zero-cost certificate reuse. -/
theorem unrelated_layerTag_patch_preserves_slot
    {plan : Object.Plan CodeSlotKey CodeSlotVal}
    (cert : CertifiedObject CodeSlotKey CodeSlotVal plan)
    (patch : Patch CodeSlotKey (fun k => Option (CodeSlotVal k)))
    (hOnlyTag : ∀ key ∈ patch.touched, key = CodeSlotKey.layerTag)
    (hNotFresh : standardCodeSlotObligation ∉ patch.obligations) :
    standardCodeSlotObligation ∉
      pending (proofObjectOfInstance cert.instanceValue cert.obligations) patch := by
  apply unrelated_patch_preserves_empirical_obligation cert standardCodeSlotObligation patch _ hNotFresh
  intro key hDep hTouched
  have hEq := hOnlyTag key hTouched
  subst hEq
  simp [standardCodeSlotObligation, realCodeSlotObligation] at hDep

/-- Any required domain probe in `req` that is NOT attested as satisfied in
`entry.receipt` at `entry.digest` deterministically causes
`(entry.requireProbes req).admitted` to be `false` — eliminating unattested
static probe declarations. -/
theorem requireProbes_rejects_unattested (entry : CodeBoundEntry)
    (req : List AdversarialProbe) (p : AdversarialProbe)
    (hMem : p ∈ req)
    (hMissing : entry.receipt.observations.any
      (fun o => o.probe == p && o.satisfied entry.digest) = false) :
    (entry.requireProbes req).admitted = false := by
  have hNotDis :
      (codeBinding.obligation (entry.requireProbes req)).dischargedBy
        entry.receipt entry.digest = false := by
    unfold RefutationObligation.dischargedBy codeBinding requireProbes
    have hAllFalse :
        (entry.probes ++ req).all
          (fun q => entry.receipt.observations.any
            (fun o => o.probe == q && o.satisfied entry.digest)) = false := by
      rw [List.all_eq_false]
      exact ⟨p, List.mem_append_right entry.probes hMem, by simp [hMissing]⟩
    simp [hAllFalse]
  cases hAdm : (entry.requireProbes req).admitted with
  | false => rfl
  | true =>
      have hDis := admitted_implies_discharged (entry.requireProbes req) hAdm
      simp [requireProbes] at hDis hNotDis
      rw [hDis] at hNotDis
      contradiction

end CodeBoundEntry

/-- Typeclass witness certifying that a `CodeBoundEntry` has already been
kernel-admitted (automatically emitted by `def_live_receipt`). Enables
O(1)-digest compositional proofs for `bind_code_contract` and
`bind_code_protocol` without quadratic byte-by-byte kernel `decide`. -/
class AdmittedCodeBoundEntry (entry : CodeBoundEntry) : Prop where
  admitted_eq_true : entry.admitted = true

namespace CodeBoundEntry

/-- Retrieve `entry.admitted = true` in O(1) from a registered
`AdmittedCodeBoundEntry` witness. -/
theorem admitted_of_inst (entry : CodeBoundEntry) [h : AdmittedCodeBoundEntry entry] :
    entry.admitted = true :=
  h.admitted_eq_true

/-- Compositional O(1)-digest proof of `(entry.requireProbes req).admitted = true`:
given `entry.admitted = true`, it suffices that every required probe in `req` is
already present in `entry.probes`, avoiding re-checking digests and receipt
observations inside kernel `decide`. -/
theorem requireProbes_admitted_of_subset (entry : CodeBoundEntry)
    (req : List AdversarialProbe)
    (hAdm : entry.admitted = true)
    (hSub : req.all (fun p => entry.probes.contains p) = true) :
    (entry.requireProbes req).admitted = true := by
  have hNil : diagnose standardContract entry [] = [] := List.isEmpty_iff.mp hAdm
  have hAcc := (refineWithCodeRefutation_accepts_iff structuralContract codeBinding id entry []).mp hNil
  have hStruct : diagnose structuralContract (entry.requireProbes req) [] = [] := by
    simpa [structuralContract, Contract.strictRecord, diagnose, extras, required,
      LeanPoo.Functional.ObjectDiagnostics.andThen,
      LeanPoo.Functional.ObjectDiagnostics.all,
      view, precedenceChain, requireProbes] using hAcc.1
  have hDis0 := hAcc.2
  unfold RefutationObligation.dischargedBy codeBinding at hDis0
  have hPair := Bool.and_eq_true _ _ |>.mp hDis0
  have hRec := hPair.1
  have hAllProbes := hPair.2
  have hDis :
      (codeBinding.obligation (entry.requireProbes req)).dischargedBy
        (entry.requireProbes req).receipt (entry.requireProbes req).digest = true := by
    unfold RefutationObligation.dischargedBy codeBinding requireProbes
    rw [Bool.and_eq_true]
    refine ⟨hRec, ?_⟩
    rw [List.all_append, Bool.and_eq_true]
    refine ⟨hAllProbes, ?_⟩
    rw [List.all_eq_true]
    intro p hp
    have hIn : entry.probes.contains p = true := (List.all_eq_true.mp hSub) p hp
    have hMem : p ∈ entry.probes := by simpa [List.contains_iff_mem] using hIn
    exact (List.all_eq_true.mp hAllProbes) p hMem
  exact List.isEmpty_iff.mpr
    ((refineWithCodeRefutation_accepts_iff structuralContract codeBinding id
      (entry.requireProbes req) []).mpr ⟨hStruct, hDis⟩)

/-- Typeclass-dispatched variant of `requireProbes_admitted_of_subset`. -/
theorem requireProbes_admitted_of_inst (entry : CodeBoundEntry)
    [h : AdmittedCodeBoundEntry entry]
    (req : List AdversarialProbe)
    (hSub : req.all (fun p => entry.probes.contains p) = true) :
    (entry.requireProbes req).admitted = true :=
  requireProbes_admitted_of_subset entry req h.admitted_eq_true hSub

/-- Adding `extraProbes` leaves `standardContract` admissibility unchanged. -/
theorem withExtraProbes_admitted_of_admitted (entry : CodeBoundEntry)
    (extra : List AdversarialProbe)
    (hAdm : entry.admitted = true) :
    (entry.withExtraProbes extra).admitted = true := by
  have hNil : diagnose standardContract entry [] = [] := List.isEmpty_iff.mp hAdm
  have hAcc := (refineWithCodeRefutation_accepts_iff structuralContract codeBinding id entry []).mp hNil
  have hStruct : diagnose structuralContract (entry.withExtraProbes extra) [] = [] := by
    simpa [structuralContract, Contract.strictRecord, diagnose, extras, required,
      LeanPoo.Functional.ObjectDiagnostics.andThen,
      LeanPoo.Functional.ObjectDiagnostics.all,
      view, precedenceChain, withExtraProbes] using hAcc.1
  have hDis :
      (codeBinding.obligation (entry.withExtraProbes extra)).dischargedBy
        (entry.withExtraProbes extra).receipt (entry.withExtraProbes extra).digest = true := by
    simpa [RefutationObligation.dischargedBy, codeBinding, withExtraProbes] using hAcc.2
  exact List.isEmpty_iff.mpr
    ((refineWithCodeRefutation_accepts_iff structuralContract codeBinding id
      (entry.withExtraProbes extra) []).mpr ⟨hStruct, hDis⟩)

/-- Typeclass-dispatched variant of `withExtraProbes_admitted_of_admitted`. -/
theorem withExtraProbes_admitted_of_inst (entry : CodeBoundEntry)
    [h : AdmittedCodeBoundEntry entry]
    (extra : List AdversarialProbe) :
    (entry.withExtraProbes extra).admitted = true :=
  withExtraProbes_admitted_of_admitted entry extra h.admitted_eq_true

end CodeBoundEntry

/-! ## 5. First-Class Theorem-Backed Real-Code Contract Witness (`CertifiedDomainContract`) -/

/-- A first-class POO contract witness coupling an unbounded Lean domain theorem
`P : Prop` (`theoremProof : P`) directly with a live, kernel-admitted real-code
`CodeBoundEntry` (`admitted : entry.admitted = true`).

Unlike standalone domain theorems co-located in the same file, a
`CertifiedDomainContract P` makes the bond between unbounded mathematical proofs
and empirical real-code refutation receipts first-class in the Lean kernel:
any source/spec/oracle digest drift, empty `sourceFiles`, or unattested required
probe makes constructing `CertifiedDomainContract P` impossible. -/
structure CertifiedDomainContract (P : Prop) where
  entry : CodeBoundEntry
  admitted : entry.admitted = true
  theoremProof : P

namespace CertifiedDomainContract

/-- Construct a `CertifiedDomainContract` inferring `P` directly from `proof`. -/
def ofProof (entry : CodeBoundEntry) (hAdm : entry.admitted = true)
    {P : Prop} (proof : P) : CertifiedDomainContract P where
  entry := entry
  admitted := hAdm
  theoremProof := proof

/-- Extract the kernel-verified `RefutationObligation.dischargedBy` witness. -/
theorem discharged {P : Prop} (c : CertifiedDomainContract P) :
    (CodeBoundEntry.codeBinding.obligation c.entry).dischargedBy
      c.entry.receipt c.entry.digest = true :=
  CodeBoundEntry.admitted_implies_discharged c.entry c.admitted

/-- Extract the canonical `CertifiedObject` slot obligation witness. -/
theorem slotHolds {P : Prop} (c : CertifiedDomainContract P) :
    c.entry.slotObligationHolds :=
  CodeBoundEntry.admitted_implies_slot_holds c.entry c.admitted

/-- Functorial transport of the domain theorem while preserving the live
real-code contract witness intact. -/
def map {P Q : Prop} (c : CertifiedDomainContract P) (f : P → Q) :
    CertifiedDomainContract Q where
  entry := c.entry
  admitted := c.admitted
  theoremProof := f c.theoremProof

/-- Monoidal conjunction of two `CertifiedDomainContract`s bound to the same
real-code `CodeBoundEntry`. -/
def and {P Q : Prop} (c1 : CertifiedDomainContract P) (c2 : CertifiedDomainContract Q)
    (_hSame : c1.entry = c2.entry) : CertifiedDomainContract (P ∧ Q) where
  entry := c1.entry
  admitted := c1.admitted
  theoremProof := And.intro c1.theoremProof c2.theoremProof

/-- Strengthen the empirical probe obligations of a `CertifiedDomainContract`
while preserving its unbounded domain theorem proof. -/
def strengthenProbes {P : Prop} (c : CertifiedDomainContract P)
    (req : List AdversarialProbe)
    (hAdm : (c.entry.requireProbes req).admitted = true) :
    CertifiedDomainContract P where
  entry := c.entry.requireProbes req
  admitted := hAdm
  theoremProof := c.theoremProof

/-- Every `CertifiedDomainContract` guarantees zero digest drift between the
live receipt and the current real-code subject digest. -/
theorem no_digest_drift {P : Prop} (c : CertifiedDomainContract P) :
    c.entry.receipt.targetDigest = c.entry.digest := by
  have hDis := c.discharged
  unfold RefutationObligation.dischargedBy CodeBoundEntry.codeBinding RefutationReceipt.admitted at hDis
  simp only [Bool.and_eq_true, beq_iff_eq] at hDis
  exact hDis.1.1.1.1.2

/-- Every `CertifiedDomainContract` guarantees non-empty production source files
(excluding mental-model-only proofs). -/
theorem nonempty_sources {P : Prop} (c : CertifiedDomainContract P) :
    c.entry.subject.sourceFiles ≠ [] := by
  have hDis := c.discharged
  unfold RefutationObligation.dischargedBy CodeBoundEntry.codeBinding
    RefutationReceipt.admitted CodeSubject.boundToRealCode at hDis
  intro hEmpty
  simp [hEmpty] at hDis

/-- Every probe listed in `c.entry.probes` (including `require_probes:`) is
attested as satisfied in `c.entry.receipt` at `c.entry.digest`. -/
theorem all_probes_attested {P : Prop} (c : CertifiedDomainContract P) :
    ∀ p ∈ c.entry.probes,
      c.entry.receipt.observations.any
        (fun o => o.probe == p && o.satisfied c.entry.digest) = true := by
  have hDis := c.discharged
  unfold RefutationObligation.dischargedBy CodeBoundEntry.codeBinding at hDis
  simp only [Bool.and_eq_true, List.all_eq_true] at hDis
  exact hDis.2

/-- Every `CertifiedDomainContract` carries at least one passing live
differential conformance observation against real code. -/
theorem has_live_conformance_pass {P : Prop} (c : CertifiedDomainContract P) :
    c.entry.receipt.observations.any
      (ProbeObservation.isLiveConformancePass c.entry.digest) = true := by
  have hDis := c.discharged
  unfold RefutationObligation.dischargedBy CodeBoundEntry.codeBinding RefutationReceipt.admitted at hDis
  simp only [Bool.and_eq_true] at hDis
  exact hDis.1.1.1.2

/-- Every `CertifiedDomainContract` carries at least one active refutation kill
proving non-vacuity of the conformance oracle. -/
theorem has_active_refutation_kill {P : Prop} (c : CertifiedDomainContract P) :
    c.entry.receipt.observations.any
      (ProbeObservation.isActiveRefutationKill c.entry.digest) = true := by
  have hDis := c.discharged
  unfold RefutationObligation.dischargedBy CodeBoundEntry.codeBinding RefutationReceipt.admitted at hDis
  simp only [Bool.and_eq_true] at hDis
  exact hDis.1.1.2

end CertifiedDomainContract

/-- Empty list trivially satisfies `List.all` for any Boolean predicate. -/
theorem list_all_nil_true {α : Type} {p : α → Bool} :
    ([] : List α).all p = true := rfl

/-- Prepend a verified element onto a `List.all` proof without recursive `simp`. -/
theorem list_all_cons_true {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (hx : p x = true) (hxs : xs.all p = true) :
    (x :: xs).all p = true := by
  change (p x && xs.all p) = true
  rw [hx, hxs]; rfl

/-- Combine two `List.all` proofs across `List.append` in `O(log n)` balanced tree depth. -/
theorem list_all_append_true {α : Type} {p : α → Bool} {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) :
    (xs ++ ys).all p = true := by
  rw [List.all_append, hx, hy]; rfl

end LeanPoo.Object
