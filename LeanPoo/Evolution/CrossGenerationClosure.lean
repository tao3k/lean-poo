-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.CertificateTransfer

/-!
  # Indivisible Atomic Cross-Generation Transition Certifier
    (`LeanPoo.Evolution.CrossGenerationClosure`)

  Eliminates the split-gate trust gap between `BaseContractSelf`,
  `AdaptiveSpecialization`, `diffMixinObligations`, and `CertificateTransfer`.

  When an external agentic reasoning loop evolves a prototype from Generation
  `g` to Generation `g + 1`, calling separate verification endpoints lets an
  untrusted orchestrator spoof the intermediate `ObligationImpactDiff` (e.g.,
  marking an invalidated mixin as `preserved` to evade re-verification).
  `certifyGenerationTransitionE` executes all four kernel pillars inside ONE
  indivisible, pure, zero-SMT transition:

  1. **Immutable Lean `self` Built-In Slot Anti-Override**:
     Detects and rejects any downstream JSON extension attempting to redefine
     an immutable built-in capability slot (`1..k`).
  2. **Unified Hard Base Contract + Project-Adaptive Scope (`0/1/N` Bases)**:
     Evaluates capability anti-escape, C4 monotonic mixin composition,
     constructive non-vacuity (`SpecSoundness`), and 100% observed-trigger
     coverage completeness.
  3. **Kernel-Computed `diffMixinObligations` (Zero Caller Spoofing)**:
     Computes the exact Gen `g` → Gen `g + 1` impact diff strictly inside the
     Lean kernel from the prior state and the freshly admitted next state.
  4. **Selective `CertificateTransfer` & Signed `nextLedger` Minting**:
     Verifies exact `bindingDigest` + `kernelHash` matches for preserved
     obligations and fresh non-vacuous `ReproofReceipt`s (`soundnessAdmitted = true`)
     for invalidated/newly-required obligations, emitting `nextState` and
     `nextLedger` **if and only if** every pillar holds simultaneously.

  100% domain-agnostic: zero hardcoded domain/tool names, zero halting
  heuristics (search/abduction/halting loops belong in external runtimes).
  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

def crossGenerationClosureSchema : String := "leanpoo.cross-generation-closure.v1"

inductive GenerationTransitionStatus where
  | certified
  | rejectedBuiltInSlotOverride
  | rejectedBaseOrScope
  | rejectedCertificateTransfer
  deriving DecidableEq, Repr

def GenerationTransitionStatus.tag : GenerationTransitionStatus → String
  | .certified => "certified"
  | .rejectedBuiltInSlotOverride => "rejected-builtin-slot-override"
  | .rejectedBaseOrScope => "rejected-base-or-scope"
  | .rejectedCertificateTransfer => "rejected-certificate-transfer"

def GenerationTransitionStatus.isCertified : GenerationTransitionStatus → Bool
  | .certified => true
  | _ => false

structure GenerationTransitionVerdict where
  projectId : String
  fromGeneration : Nat
  toGeneration : Nat
  status : GenerationTransitionStatus
  builtInSlotOverrideDetected : Bool
  scopeVerdict : Option AdaptiveScopeVerdict
  obligationDiff : Option ObligationImpactDiff
  transferVerdict : Option CertificateTransferVerdict
  nextState : Option MixinGenerationState
  nextLedger : List CertificateLedgerEntry

def GenerationTransitionVerdict.isCertified (v : GenerationTransitionVerdict) : Bool :=
  v.status.isCertified

private def nextStateToJson (st : MixinGenerationState) : Json :=
  Json.mkObj
    [ ("generation", Lean.toJson st.generation),
      ("inheritedBases", .arr (st.inheritedBases.map Json.str).toArray),
      ("adoptedMixins", .arr (st.adoptedMixins.map Json.str).toArray),
      ("mergedPrototype", st.mergedPrototype) ]

def GenerationTransitionVerdict.toJson (v : GenerationTransitionVerdict) : Json :=
  let scopeJson := match v.scopeVerdict with | some sv => sv.toJson | none => .null
  let diffJson := match v.obligationDiff with | some d => d.toJson | none => .null
  let transferJson := match v.transferVerdict with | some tv => tv.toJson | none => .null
  let nextStateJson := match v.nextState with | some st => nextStateToJson st | none => .null
  Json.mkObj
    [ ("schema", .str crossGenerationClosureSchema),
      ("projectId", .str v.projectId),
      ("fromGeneration", Lean.toJson v.fromGeneration),
      ("toGeneration", Lean.toJson v.toGeneration),
      ("status", .str v.status.tag),
      ("certified", .bool v.isCertified),
      ("builtInSlotOverrideDetected", .bool v.builtInSlotOverrideDetected),
      ("scopeVerdict", scopeJson),
      ("obligationDiff", diffJson),
      ("transferVerdict", transferJson),
      ("nextState", nextStateJson),
      ("nextLedger", .arr (v.nextLedger.map CertificateLedgerEntry.toJson).toArray) ]

/-- Pure atomic status classifier uniting all four pillars. Emits `nextState`
and `nextLedger` **if and only if** `overrideDetected = false`,
`scopeVerdict = some sv` with `sv.isAdmitted = true`, and
`transferVerdict = some tv` with `tv.isAdmitted = true`. -/
def classifyGenerationTransition
    (projectId : String) (fromGen toGen : Nat)
    (overrideDetected : Bool)
    (scopeVerdict : Option AdaptiveScopeVerdict)
    (obligationDiff : Option ObligationImpactDiff)
    (transferVerdict : Option CertificateTransferVerdict)
    (proposedNextState : Option MixinGenerationState) : GenerationTransitionVerdict :=
  if overrideDetected then
    { projectId, fromGeneration := fromGen, toGeneration := toGen,
      status := .rejectedBuiltInSlotOverride,
      builtInSlotOverrideDetected := true,
      scopeVerdict, obligationDiff, transferVerdict,
      nextState := none, nextLedger := [] }
  else
    match scopeVerdict with
    | none =>
        { projectId, fromGeneration := fromGen, toGeneration := toGen,
          status := .rejectedBaseOrScope,
          builtInSlotOverrideDetected := false,
          scopeVerdict := none, obligationDiff, transferVerdict,
          nextState := none, nextLedger := [] }
    | some sv =>
        if !sv.isAdmitted then
          { projectId, fromGeneration := fromGen, toGeneration := toGen,
            status := .rejectedBaseOrScope,
            builtInSlotOverrideDetected := false,
            scopeVerdict := some sv, obligationDiff, transferVerdict,
            nextState := none, nextLedger := [] }
        else
          match transferVerdict with
          | none =>
              { projectId, fromGeneration := fromGen, toGeneration := toGen,
                status := .rejectedCertificateTransfer,
                builtInSlotOverrideDetected := false,
                scopeVerdict := some sv, obligationDiff, transferVerdict := none,
                nextState := none, nextLedger := [] }
          | some tv =>
              if !tv.isAdmitted then
                { projectId, fromGeneration := fromGen, toGeneration := toGen,
                  status := .rejectedCertificateTransfer,
                  builtInSlotOverrideDetected := false,
                  scopeVerdict := some sv, obligationDiff, transferVerdict := some tv,
                  nextState := none, nextLedger := [] }
              else
                { projectId, fromGeneration := fromGen, toGeneration := toGen,
                  status := .certified,
                  builtInSlotOverrideDetected := false,
                  scopeVerdict := some sv, obligationDiff, transferVerdict := some tv,
                  nextState := proposedNextState, nextLedger := tv.nextLedger }

/-- Atomic single-call cross-generation transition certifier. Evaluates
built-in slot anti-override, base contract + adaptive scope completeness,
kernel-computed `diffMixinObligations`, and selective `CertificateTransfer` in
one indivisible transaction. -/
def certifyGenerationTransitionE
    (builtInCapabilitySlots : List String)
    (builtInCapabilityExtensions : List Json)
    (builtInSoundnessExtensions : List Json)
    (baseCatalog : List BasePrototypeSpec)
    (mixinCatalog : List MixinSlotSpec)
    (prior : MixinGenerationState)
    (priorBindings : Json)
    (priorLedger : List CertificateLedgerEntry)
    (proposal : AdaptiveScopeProposal)
    (bindingDigests : Json)
    (specializedExpected : List ExpectedObligation)
    (reproofs : List ReproofReceipt)
    (ctx : String := "cross-generation-closure") : Except String GenerationTransitionVerdict := do
  let pid := proposal.baseProposal.projectId
  if pid.trimAscii.isEmpty then
    throw s!"{ctx}: 'projectId' must be non-empty"
  let fromGen := prior.generation
  let toGen := prior.generation + 1
  let overrideDetected :=
    proposal.baseProposal.capabilityExtensions.any (hasBuiltInSlotOverride builtInCapabilitySlots)
  if overrideDetected then
    return classifyGenerationTransition pid fromGen toGen true none none none none
  let anchoredBase : BaseContractProposal :=
    { proposal.baseProposal with
      capabilityExtensions :=
        builtInCapabilityExtensions ++ proposal.baseProposal.capabilityExtensions
      soundnessExtensions :=
        builtInSoundnessExtensions ++ proposal.baseProposal.soundnessExtensions }
  let anchoredProp : AdaptiveScopeProposal :=
    { proposal with baseProposal := anchoredBase }
  let scopeVerdict ← evaluateAdaptiveScopeE baseCatalog mixinCatalog anchoredProp ctx
  if !scopeVerdict.isAdmitted then
    return classifyGenerationTransition pid fromGen toGen false (some scopeVerdict) none none none
  let proposedNext : MixinGenerationState :=
    { generation := toGen
      inheritedBases := scopeVerdict.baseContractVerdict.compositionVerdict.inheritedBases
      adoptedMixins := scopeVerdict.baseContractVerdict.compositionVerdict.adoptedMixins
      mergedPrototype := scopeVerdict.baseContractVerdict.compositionVerdict.mergedPrototype }
  let diff := diffMixinObligations prior proposedNext priorBindings proposal.baseProposal.mixinDecisions
  let expected := expectedObligationsFromDiff diff bindingDigests specializedExpected
  let transferVerdict ←
    evaluateCertificateTransferE pid fromGen toGen priorLedger expected reproofs ctx
  return classifyGenerationTransition
    pid fromGen toGen false (some scopeVerdict) (some diff) (some transferVerdict) (some proposedNext)

/-- Convenience entry point anchoring atomic cross-generation transition
certification directly on an immutable compiled Lean `BaseContractSelf`. -/
def certifyDownstreamTransitionE
    (self : BaseContractSelf)
    (mixinCatalog : List MixinSlotSpec)
    (prior : MixinGenerationState)
    (priorBindings : Json)
    (priorLedger : List CertificateLedgerEntry)
    (proposal : AdaptiveScopeProposal)
    (bindingDigests : Json)
    (specializedExpected : List ExpectedObligation)
    (reproofs : List ReproofReceipt)
    (ctx : String := "base-contract-self.transition") : Except String GenerationTransitionVerdict :=
  certifyGenerationTransitionE
    self.builtInCapabilitySlots
    self.builtInCapabilityExtensions
    self.builtInSoundnessExtensions
    self.builtInBases
    mixinCatalog
    prior priorBindings priorLedger
    proposal bindingDigests specializedExpected reproofs ctx

/-! ## Constructive Zero-SMT Kernel Soundness Theorems -/

/-- **Theorem 1 (Built-In Slot Override Fails Closed Atomically)**: any attempt
to override an immutable built-in slot (`overrideDetected = true`) yields
`.rejectedBuiltInSlotOverride`, `isCertified = false`, `nextState = none`, and
`nextLedger = []`. -/
theorem classifyGenerationTransition_rejects_override
    (pid : String) (fg tg : Nat)
    (sv : Option AdaptiveScopeVerdict) (d : Option ObligationImpactDiff)
    (tv : Option CertificateTransferVerdict) (ns : Option MixinGenerationState) :
    let v := classifyGenerationTransition pid fg tg true sv d tv ns
    v.status = .rejectedBuiltInSlotOverride ∧
    v.isCertified = false ∧
    v.nextState = none ∧
    v.nextLedger = [] := by
  simp [classifyGenerationTransition, GenerationTransitionVerdict.isCertified,
        GenerationTransitionStatus.isCertified]

/-- **Theorem 2 (Base Contract or Adaptive Scope Failure Fails Closed Atomically)**:
whenever `sv.isAdmitted = false`, `classifyGenerationTransition` rejects as
`.rejectedBaseOrScope` with empty `nextLedger` and `nextState = none`. -/
theorem classifyGenerationTransition_rejects_scope_failure
    (pid : String) (fg tg : Nat)
    (sv : AdaptiveScopeVerdict) (d : Option ObligationImpactDiff)
    (tv : Option CertificateTransferVerdict) (ns : Option MixinGenerationState)
    (hScope : sv.isAdmitted = false) :
    let v := classifyGenerationTransition pid fg tg false (some sv) d tv ns
    v.status = .rejectedBaseOrScope ∧
    v.isCertified = false ∧
    v.nextState = none ∧
    v.nextLedger = [] := by
  simp [classifyGenerationTransition, hScope, GenerationTransitionVerdict.isCertified,
        GenerationTransitionStatus.isCertified]

/-- **Theorem 3 (Certificate Transfer Failure Fails Closed Atomically)**: even
when `sv.isAdmitted = true`, if `tv.isAdmitted = false` (stale/forged digest or
missing/vacuous re-proof), `classifyGenerationTransition` rejects as
`.rejectedCertificateTransfer` with empty `nextLedger` and `nextState = none`. -/
theorem classifyGenerationTransition_rejects_transfer_failure
    (pid : String) (fg tg : Nat)
    (sv : AdaptiveScopeVerdict) (d : Option ObligationImpactDiff)
    (tv : CertificateTransferVerdict) (ns : Option MixinGenerationState)
    (hScope : sv.isAdmitted = true) (hTrans : tv.isAdmitted = false) :
    let v := classifyGenerationTransition pid fg tg false (some sv) d (some tv) ns
    v.status = .rejectedCertificateTransfer ∧
    v.isCertified = false ∧
    v.nextState = none ∧
    v.nextLedger = [] := by
  simp [classifyGenerationTransition, hScope, hTrans, GenerationTransitionVerdict.isCertified,
        GenerationTransitionStatus.isCertified]

/-- **Theorem 4 (Indivisible Atomic Transition Completeness)**: `.certified`
holds ONLY when `overrideDetected = false`, `scopeVerdict = some sv` with
`sv.isAdmitted = true`, AND `transferVerdict = some tv` with
`tv.isAdmitted = true` (and `nextLedger = tv.nextLedger`). -/
theorem classifyGenerationTransition_certified_complete
    (pid : String) (fg tg : Nat) (ov : Bool)
    (svOpt : Option AdaptiveScopeVerdict) (d : Option ObligationImpactDiff)
    (tvOpt : Option CertificateTransferVerdict) (ns : Option MixinGenerationState)
    (hCert : (classifyGenerationTransition pid fg tg ov svOpt d tvOpt ns).status = .certified) :
    ov = false ∧
    (∃ sv, svOpt = some sv ∧ sv.isAdmitted = true) ∧
    (∃ tv, tvOpt = some tv ∧ tv.isAdmitted = true ∧
      (classifyGenerationTransition pid fg tg ov svOpt d tvOpt ns).nextLedger = tv.nextLedger) := by
  cases ov with
  | true =>
      simp [classifyGenerationTransition] at hCert
  | false =>
      cases svOpt with
      | none =>
          simp [classifyGenerationTransition] at hCert
      | some sv =>
          cases hSv : sv.isAdmitted with
          | false =>
              simp [classifyGenerationTransition, hSv] at hCert
          | true =>
              cases tvOpt with
              | none =>
                  simp [classifyGenerationTransition, hSv] at hCert
              | some tv =>
                  cases hTv : tv.isAdmitted with
                  | false =>
                      simp [classifyGenerationTransition, hSv, hTv] at hCert
                  | true =>
                      refine ⟨rfl, ⟨sv, rfl, hSv⟩, ⟨tv, rfl, hTv, ?_⟩⟩
                      simp [classifyGenerationTransition, hSv, hTv]

/-- **Theorem 5 (Certified Closure Implies Zero Uncovered Triggers & Zero Stale/Missing Proofs)**:
composes Theorem 4 with `AdaptiveScopeVerdict.isAdmitted` and
`CertificateTransferVerdict.isAdmitted` so any certified transition backed by
`classifyAdaptiveScope` and `classifyCertificateTransfer` guarantees zero
uncovered triggers, zero stale certificates, and zero missing re-proofs. -/
theorem classifyGenerationTransition_certified_zero_gaps
    (pid : String) (fg tg : Nat)
    (bc : BaseContractVerdict) (uncovered : List String) (specCount : Nat)
    (mixinCatalog : List MixinSlotSpec)
    (tr rp : List String) (sg mg : List ReproofObligationGuide)
    (nl : List CertificateLedgerEntry)
    (d : Option ObligationImpactDiff) (ns : Option MixinGenerationState)
    (hCert :
      (classifyGenerationTransition pid fg tg false
        (some (classifyAdaptiveScope bc uncovered specCount mixinCatalog))
        d
        (some (classifyCertificateTransfer pid fg tg tr rp sg mg nl))
        ns).status = .certified) :
    bc.isAdmitted = true ∧ uncovered = [] ∧ sg = [] ∧ mg = [] := by
  have hComp := classifyGenerationTransition_certified_complete
    pid fg tg false
    (some (classifyAdaptiveScope bc uncovered specCount mixinCatalog))
    d
    (some (classifyCertificateTransfer pid fg tg tr rp sg mg nl))
    ns hCert
  rcases hComp with ⟨_, ⟨sv, hSvEq, hSvAdm⟩, ⟨tv, hTvEq, hTvAdm, _⟩⟩
  cases hSvEq
  cases hTvEq
  have hScopeSt : (classifyAdaptiveScope bc uncovered specCount mixinCatalog).status = .admitted := by
    unfold AdaptiveScopeVerdict.isAdmitted at hSvAdm
    cases hS : (classifyAdaptiveScope bc uncovered specCount mixinCatalog).status <;>
      simp [hS, AdaptiveScopeStatus.isAdmitted] at hSvAdm ⊢
  have hTransSt : (classifyCertificateTransfer pid fg tg tr rp sg mg nl).status = .admitted := by
    unfold CertificateTransferVerdict.isAdmitted at hTvAdm
    cases hT : (classifyCertificateTransfer pid fg tg tr rp sg mg nl).status <;>
      simp [hT, CertificateTransferStatus.isAdmitted] at hTvAdm ⊢
  have hSc := classifyAdaptiveScope_admitted_sound bc uncovered specCount mixinCatalog hScopeSt
  have hTr := classifyCertificateTransfer_admitted_complete pid fg tg tr rp sg mg nl hTransSt
  exact ⟨hSc.1, hSc.2, hTr.1, hTr.2⟩

end LeanPoo.Evolution
