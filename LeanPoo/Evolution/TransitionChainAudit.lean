-- SPDX-FileCopyrightText: 2026 Tao3k and Contributors
--
-- SPDX-License-Identifier: LGPL-2.1-or-later

import LeanPoo.Evolution.CrossGenerationClosure

/-!
  # Inductive Multi-Generation Transition Chain & Ledger Continuity Certifier
    (`LeanPoo.Evolution.TransitionChainAudit`)

  Closes the multi-hop integrity gap between single-step atomic generation
  transitions (`CrossGenerationClosure`) and multi-generation evolution
  trajectories (`g_0 -> g_1 -> ... -> g_n`) managed by external reasoning
  runtimes:

  1. **Non-Empty Trajectory**: rejects empty chains (`.rejectedEmptyChain`).
  2. **Every Hop Certified**: rejects any hop whose status is not `.certified`
     (`.rejectedUncertifiedHop`), pinning `firstBreak.hopIndex`.
  3. **Contiguous Generation Progression**: requires `step.fromGeneration == expectedGen`
     and `step.toGeneration == step.fromGeneration + 1` at every hop; any gap,
     replay, or reorder fails closed as `.rejectedGenerationGap`.
  4. **Exact Inter-Hop Ledger Continuity**: requires `step.priorLedger == expectedLedger`
     at every hop; any out-of-band ledger tampering, entry stripping, or digest
     substitution between external agent steps fails closed as
     `.rejectedLedgerTamper`.
  5. **Inductive Per-Entry Obligation Provenance**: requires every entry in
     `step.nextLedger` to carry non-empty `(obligationId, bindingDigest,
     theoremRef, kernelHash)` AND trace either verbatim to `expectedLedger`
     (unchanged certificate transfer) or to an admitted ID in
     `step.reprovedObligations` (fresh non-vacuous re-proof); any forged
     unprovenanced entry fails closed as `.rejectedUnprovenancedEntry`.

  100% domain-agnostic: zero hardcoded domain/tool names, zero halting
  heuristics (search/abduction/compaction/halting policies belong in external
  runtimes). Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace LeanPoo.Evolution

open Lean (Json)

def transitionChainAuditSchema : String := "leanpoo.transition-chain-audit.v1"

inductive TransitionChainStatus where
  | certified
  | rejectedEmptyChain
  | rejectedUncertifiedHop
  | rejectedGenerationGap
  | rejectedLedgerTamper
  | rejectedUnprovenancedEntry
  deriving DecidableEq, Repr

def TransitionChainStatus.tag : TransitionChainStatus → String
  | .certified => "certified"
  | .rejectedEmptyChain => "rejected-empty-chain"
  | .rejectedUncertifiedHop => "rejected-uncertified-hop"
  | .rejectedGenerationGap => "rejected-generation-gap"
  | .rejectedLedgerTamper => "rejected-ledger-tamper"
  | .rejectedUnprovenancedEntry => "rejected-unprovenanced-entry"

def TransitionChainStatus.isCertified : TransitionChainStatus → Bool
  | .certified => true
  | _ => false

def decodeGenerationTransitionStatusE (s : String) (ctx : String) :
    Except String GenerationTransitionStatus :=
  match s with
  | "certified" => .ok .certified
  | "rejected-builtin-slot-override" => .ok .rejectedBuiltInSlotOverride
  | "rejected-base-or-scope" => .ok .rejectedBaseOrScope
  | "rejected-certificate-transfer" => .ok .rejectedCertificateTransfer
  | other => .error s!"{ctx}: unknown generation transition status '{other}'"

/-- One recorded generation transition hop `g -> g + 1` in a multi-generation
trajectory presented for inductive kernel chain auditing. -/
structure TransitionChainStep where
  fromGeneration : Nat
  toGeneration : Nat
  status : GenerationTransitionStatus
  priorLedger : List CertificateLedgerEntry
  nextLedger : List CertificateLedgerEntry
  transferredObligations : List String := []
  reprovedObligations : List String := []
  inheritedBases : List String := []
  adoptedMixins : List String := []
  deriving DecidableEq, Repr

/-- Pure Data JSON diagnostic pinpointing the exact first broken hop in a
multi-generation transition trajectory so external runtimes can deterministically
bisect or roll back. -/
structure ChainBreakDiagnostic where
  hopIndex : Nat
  expectedFromGeneration : Nat
  observedFromGeneration : Nat
  observedToGeneration : Nat
  reason : String
  offendingObligations : List String
  deriving DecidableEq, Repr

def ChainBreakDiagnostic.toJson (d : ChainBreakDiagnostic) : Json :=
  Json.mkObj
    [ ("hopIndex", Lean.toJson d.hopIndex),
      ("expectedFromGeneration", Lean.toJson d.expectedFromGeneration),
      ("observedFromGeneration", Lean.toJson d.observedFromGeneration),
      ("observedToGeneration", Lean.toJson d.observedToGeneration),
      ("reason", .str d.reason),
      ("offendingObligations", .arr (d.offendingObligations.map Json.str).toArray) ]

structure TransitionChainVerdict where
  projectId : String
  genesisGeneration : Nat
  finalGeneration : Nat
  hopCount : Nat
  status : TransitionChainStatus
  firstBreak : Option ChainBreakDiagnostic
  finalLedger : List CertificateLedgerEntry
  provenanceAttestedCount : Nat
  deriving DecidableEq, Repr

def TransitionChainVerdict.isCertified (v : TransitionChainVerdict) : Bool :=
  v.status.isCertified

def TransitionChainVerdict.toJson (v : TransitionChainVerdict) : Json :=
  let breakJson := match v.firstBreak with | some d => d.toJson | none => .null
  Json.mkObj
    [ ("schema", .str transitionChainAuditSchema),
      ("projectId", .str v.projectId),
      ("genesisGeneration", Lean.toJson v.genesisGeneration),
      ("finalGeneration", Lean.toJson v.finalGeneration),
      ("hopCount", Lean.toJson v.hopCount),
      ("status", .str v.status.tag),
      ("certified", .bool v.isCertified),
      ("firstBreak", breakJson),
      ("provenanceAttestedCount", Lean.toJson v.provenanceAttestedCount),
      ("finalLedger", .arr (v.finalLedger.map CertificateLedgerEntry.toJson).toArray) ]

/-- Inductive per-entry provenance predicate: an entry in `nextLedger` is valid
iff all attestation strings are non-empty AND either the exact entry is carried
verbatim from `priorLedger` or its `obligationId` appears in `reprovedIds`. -/
def entryHasProvenance
    (priorLedger : List CertificateLedgerEntry)
    (reprovedIds : List String)
    (e : CertificateLedgerEntry) : Bool :=
  (!e.obligationId.trimAscii.isEmpty) &&
  (!e.bindingDigest.trimAscii.isEmpty) &&
  (!e.theoremRef.trimAscii.isEmpty) &&
  (!e.kernelHash.trimAscii.isEmpty) &&
  (priorLedger.contains e || reprovedIds.contains e.obligationId)

/-- Inductive kernel chain verifier walking every hop `0, 1, ..., n - 1` from
`(expectedGen, expectedLedger)` and failing closed at the first broken hop. -/
def verifyStepsAux
    (idx expectedGen : Nat)
    (expectedLedger : List CertificateLedgerEntry) :
    List TransitionChainStep →
      Except (TransitionChainStatus × ChainBreakDiagnostic) (Nat × List CertificateLedgerEntry)
  | [] => .ok (expectedGen, expectedLedger)
  | step :: rest =>
      if step.status != .certified then
        .error (.rejectedUncertifiedHop,
          { hopIndex := idx
            expectedFromGeneration := expectedGen
            observedFromGeneration := step.fromGeneration
            observedToGeneration := step.toGeneration
            reason := s!"hop {idx} status is '{step.status.tag}' instead of 'certified'"
            offendingObligations := [] })
      else if step.fromGeneration != expectedGen || step.toGeneration != step.fromGeneration + 1 then
        .error (.rejectedGenerationGap,
          { hopIndex := idx
            expectedFromGeneration := expectedGen
            observedFromGeneration := step.fromGeneration
            observedToGeneration := step.toGeneration
            reason := s!"hop {idx} generation jump {step.fromGeneration}->{step.toGeneration} breaks expected contiguous progression {expectedGen}->{expectedGen + 1}"
            offendingObligations := [] })
      else if step.priorLedger != expectedLedger then
        let expectedIds := expectedLedger.map (·.obligationId)
        let observedIds := step.priorLedger.map (·.obligationId)
        let dropped := expectedIds.filter (fun oid => !observedIds.contains oid)
        let added := observedIds.filter (fun oid => !expectedIds.contains oid)
        let offending :=
          if !(dropped ++ added).isEmpty then dropped ++ added
          else expectedIds
        .error (.rejectedLedgerTamper,
          { hopIndex := idx
            expectedFromGeneration := expectedGen
            observedFromGeneration := step.fromGeneration
            observedToGeneration := step.toGeneration
            reason := s!"hop {idx} priorLedger diverges from previous certified ledger"
            offendingObligations := offending })
      else
        let unprovenanced := step.nextLedger.filter fun e =>
          !(entryHasProvenance expectedLedger step.reprovedObligations e)
        if !unprovenanced.isEmpty then
          .error (.rejectedUnprovenancedEntry,
            { hopIndex := idx
              expectedFromGeneration := expectedGen
              observedFromGeneration := step.fromGeneration
              observedToGeneration := step.toGeneration
              reason := s!"hop {idx} nextLedger contains entries without verified prior-ledger transfer or admitted re-proof provenance"
              offendingObligations := unprovenanced.map (·.obligationId) })
        else
          verifyStepsAux (idx + 1) step.toGeneration step.nextLedger rest

/-- Top-level multi-generation transition chain certifier. Emits a certified
`finalLedger` **if and only if** `steps` is non-empty, every hop is certified,
generation indices advance contiguously by `+1`, inter-hop ledgers chain
verbatim without tampering, and every emitted ledger entry has verified
inductive provenance. -/
def verifyTransitionChainE
    (projectId : String)
    (genesisGeneration : Nat)
    (genesisLedger : List CertificateLedgerEntry)
    (steps : List TransitionChainStep)
    (ctx : String := "transition-chain-audit") : Except String TransitionChainVerdict :=
  if projectId.trimAscii.isEmpty then
    .error s!"{ctx}: 'projectId' must be non-empty"
  else if steps.isEmpty then
    .ok {
      projectId, genesisGeneration, finalGeneration := genesisGeneration,
      hopCount := 0, status := .rejectedEmptyChain,
      firstBreak := some {
        hopIndex := 0, expectedFromGeneration := genesisGeneration,
        observedFromGeneration := genesisGeneration,
        observedToGeneration := genesisGeneration,
        reason := "transition chain must contain at least one certified hop",
        offendingObligations := [] },
      finalLedger := [], provenanceAttestedCount := 0 }
  else
    match verifyStepsAux 0 genesisGeneration genesisLedger steps with
    | .error (st, diag) =>
        .ok {
          projectId, genesisGeneration, finalGeneration := genesisGeneration,
          hopCount := steps.length, status := st,
          firstBreak := some diag, finalLedger := [], provenanceAttestedCount := 0 }
    | .ok (finalGen, finalLedger) =>
        .ok {
          projectId, genesisGeneration, finalGeneration := finalGen,
          hopCount := steps.length, status := .certified,
          firstBreak := none, finalLedger,
          provenanceAttestedCount := finalLedger.length }

/-! ## Constructive Zero-SMT Kernel Soundness Theorems -/

/-- **Theorem 1 (Empty Chain Fails Closed)**: an empty trajectory is rejected
as `.rejectedEmptyChain` with `isCertified = false` and `finalLedger = []`. -/
theorem verifyTransitionChain_rejects_empty
    (pid : String) (g0 : Nat) (L0 : List CertificateLedgerEntry) (ctx : String)
    (hPid : pid.trimAscii.isEmpty = false) :
    ∃ v, verifyTransitionChainE pid g0 L0 [] ctx = .ok v ∧
      v.status = .rejectedEmptyChain ∧
      v.isCertified = false ∧
      v.finalLedger = [] := by
  simp [verifyTransitionChainE, hPid, TransitionChainVerdict.isCertified,
        TransitionChainStatus.isCertified]

/-- **Theorem 2 (Uncertified Hop Fails Closed at Exact Index)**: any hop whose
status is not `.certified` immediately fails closed as `.rejectedUncertifiedHop`
with `hopIndex = idx`. -/
theorem verifyStepsAux_rejects_uncertified_head
    (idx expectedGen : Nat) (expectedLedger : List CertificateLedgerEntry)
    (step : TransitionChainStep) (rest : List TransitionChainStep)
    (hUncert : step.status ≠ .certified) :
    ∃ d, verifyStepsAux idx expectedGen expectedLedger (step :: rest) =
      .error (.rejectedUncertifiedHop, d) ∧ d.hopIndex = idx := by
  have hNe : (step.status != .certified) = true := bne_iff_ne.mpr hUncert
  simp [verifyStepsAux, hNe]

/-- **Theorem 3 (Generation Gap Fails Closed at Exact Index)**: any certified
hop whose `(fromGeneration, toGeneration)` breaks `expectedGen -> expectedGen + 1`
fails closed as `.rejectedGenerationGap` with `hopIndex = idx`. -/
theorem verifyStepsAux_rejects_generation_gap_head
    (idx expectedGen : Nat) (expectedLedger : List CertificateLedgerEntry)
    (step : TransitionChainStep) (rest : List TransitionChainStep)
    (hCert : step.status = .certified)
    (hGap : (step.fromGeneration != expectedGen || step.toGeneration != step.fromGeneration + 1) = true) :
    ∃ d, verifyStepsAux idx expectedGen expectedLedger (step :: rest) =
      .error (.rejectedGenerationGap, d) ∧ d.hopIndex = idx := by
  simp [verifyStepsAux, hCert, hGap]

/-- **Theorem 4 (Inter-Hop Ledger Tampering Fails Closed at Exact Index)**:
even when a hop is certified and contiguous, any mismatch between
`step.priorLedger` and `expectedLedger` fails closed as `.rejectedLedgerTamper`
with `hopIndex = idx`. -/
theorem verifyStepsAux_rejects_ledger_tamper_head
    (idx expectedGen : Nat) (expectedLedger : List CertificateLedgerEntry)
    (step : TransitionChainStep) (rest : List TransitionChainStep)
    (hCert : step.status = .certified)
    (hFrom : step.fromGeneration = expectedGen)
    (hTo : step.toGeneration = expectedGen + 1)
    (hTamper : step.priorLedger ≠ expectedLedger) :
    ∃ d, verifyStepsAux idx expectedGen expectedLedger (step :: rest) =
      .error (.rejectedLedgerTamper, d) ∧ d.hopIndex = idx := by
  have hNe : (step.priorLedger != expectedLedger) = true := bne_iff_ne.mpr hTamper
  simp [verifyStepsAux, hCert, hFrom, hTo, hNe]

/-- **Theorem 5 (Inductive Multi-Hop Soundness & Provenance Closure)**:
if `verifyStepsAux idx expectedGen expectedLedger steps = .ok (finalGen, finalLedger)`,
then `finalGen = expectedGen + steps.length` and EVERY hop `s ∈ steps` is
certified, advances generation by `+1`, and every entry in `s.nextLedger`
satisfies inductive provenance `entryHasProvenance s.priorLedger s.reprovedObligations e = true`. -/
theorem verifyStepsAux_ok_inductive_sound
    (steps : List TransitionChainStep) :
    ∀ (idx expectedGen : Nat) (expectedLedger : List CertificateLedgerEntry)
      (finalGen : Nat) (finalLedger : List CertificateLedgerEntry),
      verifyStepsAux idx expectedGen expectedLedger steps = .ok (finalGen, finalLedger) →
      finalGen = expectedGen + steps.length ∧
      (∀ s ∈ steps,
        s.status = .certified ∧
        s.toGeneration = s.fromGeneration + 1 ∧
        ∀ e ∈ s.nextLedger, entryHasProvenance s.priorLedger s.reprovedObligations e = true) := by
  induction steps with
  | nil =>
      intro idx expectedGen expectedLedger finalGen finalLedger hOk
      simp [verifyStepsAux] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      exact ⟨by simp, fun _ hMem => nomatch hMem⟩
  | cons step rest ih =>
      intro idx expectedGen expectedLedger finalGen finalLedger hOk
      unfold verifyStepsAux at hOk
      cases hSt : (step.status != .certified) with
      | true =>
          simp [hSt] at hOk
      | false =>
          have hCert : step.status = .certified := by
            cases hS : step.status <;> simp [hS] at hSt ⊢
          cases hGap : (step.fromGeneration != expectedGen || step.toGeneration != step.fromGeneration + 1) with
          | true =>
              simp [hSt, hGap] at hOk
          | false =>
              have hFrom : step.fromGeneration = expectedGen := by
                have h1 : (step.fromGeneration != expectedGen) = false := by
                  cases hA : (step.fromGeneration != expectedGen) <;> simp [hA] at hGap ⊢
                exact of_decide_eq_true (by simpa [bne] using h1)
              have hTo : step.toGeneration = step.fromGeneration + 1 := by
                have h2 : (step.toGeneration != step.fromGeneration + 1) = false := by
                  cases hB : (step.toGeneration != step.fromGeneration + 1) <;> simp [hB] at hGap ⊢
                exact of_decide_eq_true (by simpa [bne] using h2)
              cases hLed : (step.priorLedger != expectedLedger) with
              | true =>
                  simp [hSt, hGap, hLed] at hOk
              | false =>
                  have hPriorEq : step.priorLedger = expectedLedger := by
                    exact of_decide_eq_true (by simpa [bne] using hLed)
                  simp [hSt, hGap, hLed] at hOk
                  by_cases hUnp : ∃ x, x ∈ step.nextLedger ∧
                      entryHasProvenance expectedLedger step.reprovedObligations x = false
                  · simp [hUnp] at hOk
                  · simp [hUnp] at hOk
                    have hAllProv : ∀ e ∈ step.nextLedger,
                        entryHasProvenance step.priorLedger step.reprovedObligations e = true := by
                      intro e he
                      rw [hPriorEq]
                      cases hP : entryHasProvenance expectedLedger step.reprovedObligations e with
                      | true => rfl
                      | false => exact absurd ⟨e, he, hP⟩ hUnp
                    rcases ih (idx + 1) step.toGeneration step.nextLedger finalGen finalLedger hOk with
                      ⟨hGenRest, hRestProp⟩
                    refine ⟨?_, ?_⟩
                    · rw [hGenRest, hTo, hFrom, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]
                    · intro s hs
                      simp [List.mem_cons] at hs
                      rcases hs with rfl | hMemRest
                      · exact ⟨hCert, hTo, hAllProv⟩
                      · exact hRestProp s hMemRest

private theorem verifyStepsAux_error_ne_certified
    (steps : List TransitionChainStep) :
    ∀ (idx g : Nat) (L : List CertificateLedgerEntry)
      (st : TransitionChainStatus) (d : ChainBreakDiagnostic),
      verifyStepsAux idx g L steps = .error (st, d) → st ≠ .certified := by
  induction steps with
  | nil =>
      intro idx g L st d hE
      simp [verifyStepsAux] at hE
  | cons step rest ih =>
      intro idx g L st d hE
      unfold verifyStepsAux at hE
      split at hE
      · cases hE; decide
      · split at hE
        · cases hE; decide
        · split at hE
          · cases hE; decide
          · dsimp only at hE
            split at hE
            · cases hE; decide
            · exact ih (idx + 1) step.toGeneration step.nextLedger st d hE

/-- **Theorem 6 (Certified Chain Verdict Completeness)**: whenever
`verifyTransitionChainE` emits `.certified`, the trajectory is non-empty,
`finalGeneration = genesisGeneration + steps.length`, and every hop is
certified with inductive per-entry provenance. -/
theorem verifyTransitionChain_certified_complete
    (pid : String) (g0 : Nat) (L0 : List CertificateLedgerEntry)
    (steps : List TransitionChainStep) (ctx : String) (v : TransitionChainVerdict)
    (hOk : verifyTransitionChainE pid g0 L0 steps ctx = .ok v)
    (hCert : v.status = .certified) :
    steps ≠ [] ∧
    v.finalGeneration = g0 + steps.length ∧
    (∀ s ∈ steps,
      s.status = .certified ∧
      s.toGeneration = s.fromGeneration + 1 ∧
      ∀ e ∈ s.nextLedger, entryHasProvenance s.priorLedger s.reprovedObligations e = true) := by
  unfold verifyTransitionChainE at hOk
  cases hPid : pid.trimAscii.isEmpty with
  | true =>
      simp [hPid] at hOk
  | false =>
      cases hEmp : steps.isEmpty with
      | true =>
          simp [hPid, hEmp] at hOk
          cases hOk
          simp at hCert
      | false =>
          have hNeNil : steps ≠ [] := by
            intro hNil
            subst hNil
            simp at hEmp
          cases hAux : verifyStepsAux 0 g0 L0 steps with
          | error err =>
              rcases err with ⟨st, diag⟩
              simp [hPid, hEmp, hAux] at hOk
              cases hOk
              exact absurd hCert (verifyStepsAux_error_ne_certified steps 0 g0 L0 st diag hAux)
          | ok res =>
              rcases res with ⟨fg, fl⟩
              simp [hPid, hEmp, hAux] at hOk
              cases hOk
              rcases verifyStepsAux_ok_inductive_sound steps 0 g0 L0 fg fl hAux with ⟨hFg, hAll⟩
              exact ⟨hNeNil, hFg, hAll⟩

end LeanPoo.Evolution
