/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open Transactional Session & Deterministic Trajectory Replay Protocol
  (`LeanPoo.Evolution.Transaction`).

  Provides a pure, stateless, domain-agnostic multi-proposal transaction and
  trajectory replay verification layer atop `LeanPoo.Evolution.ReasoningProtocol`
  for external AI agentic labs, inference engines (such as KONT), and offline
  reasoning/AMRR data pipelines:

  - `TransactionMode`:
    - `.atomic`: all-or-nothing commit semantics; any rejected proposal rolls
      the entire `(EvolutionGraph, PrototypeRegistry)` back to the exact initial
      state while preserving the per-step `ReasoningFeedback` ledger up to and
      including the failing proposal.
    - `.bestEffort`: evaluates every proposal sequentially, admitting lawful
      refinements and recording exact kernel `FeedbackCode` diagnostics for
      rejected steps without neural reclassification.
  - `ProposalBatch` (`"leanpoo.reasoning-batch.v1"`) and lossless JSON codec
    `decodeProposalBatchE`.
  - `BatchOutcome` (`"leanpoo.reasoning-batch-outcome.v1"`): structured commit
    verdict, applied/rejected counts, per-step `ReasoningFeedback` ledger,
    monotonic `registryDiff`, `LineageCertificate`, and `nextContext?`.
  - `applyProposalBatch` and `verifyTrajectoryReplayE` (deterministic kernel
    replay certification of external multi-step proposal trajectories against
    a declared initial `(EvolutionGraph, PrototypeRegistry)`).
  - Constructive Lean 4 kernel proofs (`0 sorryAx`, `0 native_decide`,
    `0 Lean.ofReduceBool`):
    - `applyProposalBatch_rejects_wrong_schema`
    - `applyProposalBatch_atomic_rollback_on_reject`
    - `applyProposalBatch_refines_registry`
    - `applyProposalBatch_empty_preserves_state`
    - `verifyTrajectoryReplayE_refines_registry`

  Strict boundary: search loops, trajectory storage, dataset sampling, RL
  training, and halting policies remain outside `LeanPoo`.
-/

import LeanPoo.Evolution.ReasoningProtocol

namespace LeanPoo.Evolution

open Lean

/-! ## 1. Canonical Batch & Replay Schema Constants -/

/-- Canonical schema identifier for open multi-proposal transaction batches. -/
def proposalBatchSchema : String := "leanpoo.reasoning-batch.v1"

/-- Canonical schema identifier for open transactional batch outcomes. -/
def batchOutcomeSchema : String := "leanpoo.reasoning-batch-outcome.v1"

/-! ## 2. Transaction Modes & Open Batch Structures -/

/-- Execution semantics for a multi-proposal `ProposalBatch`. -/
inductive TransactionMode where
  /-- All-or-nothing: roll back to the initial `(g, reg)` on first rejection. -/
  | atomic
  /-- Apply lawful proposals in order while logging structured rejection codes. -/
  | bestEffort
  deriving Repr, DecidableEq, Inhabited

/-- Canonical wire tag for `TransactionMode`. -/
def TransactionMode.toTag : TransactionMode → String
  | .atomic     => "atomic"
  | .bestEffort => "best-effort"

/-- Lossless decoder for `TransactionMode` wire tags. -/
def TransactionMode.ofTagE (tag : String) (ctx : String := "transaction-mode") :
    Except String TransactionMode :=
  match tag with
  | "atomic"      => .ok .atomic
  | "best-effort" => .ok .bestEffort
  | other => .error s!"{ctx}: unsupported transaction mode '{other}'"

private def encodeArchiveRecordJson (r : ArchiveRecord) : Json :=
  Json.mkObj
    [ ("defectId", .str r.defectId),
      ("kernelCertified", .bool r.kernelCertified),
      ("eliminatedAfter", .bool r.eliminatedAfter) ]

private def encodeSweepBindingJson (b : SweepVariantBinding) : Json :=
  Json.mkObj
    [ ("childId", .str b.childId),
      ("protoName", .str b.protoName),
      ("reasoningTraceId", .str b.reasoningTraceId),
      ("rationale", .str b.rationale),
      ("sealVariant", .bool b.sealVariant),
      ("newlyDiscovered", .arr (b.newlyDiscovered.map encodeArchiveRecordJson).toArray),
      ("newlyRepairedCount", .num b.newlyRepairedCount) ]

/-- Lossless JSON encoding of a `ReasoningProposal` matching `decodeReasoningProposalE`. -/
def encodeReasoningProposalJson (p : ReasoningProposal) : Json :=
  let header : List (String × Json) :=
    [ ("schema", .str p.schema),
      ("reasoningTraceId", .str p.reasoningTraceId),
      ("rationale", .str p.rationale),
      ("kind", .str p.operation.tag) ]
  let body : List (String × Json) :=
    match p.operation with
    | .registerPrototype name proto sealAfter =>
        [ ("name", .str name),
          ("prototype", proto),
          ("sealAfter", .bool sealAfter) ]
    | .sealPrototype name =>
        [ ("name", .str name) ]
    | .admitRegistryEdge parentId childId baseProto candProto candDef ovPatch sealCand discovered repaired =>
        [ ("parentId", .str parentId),
          ("childId", .str childId),
          ("basePrototype", .str baseProto),
          ("candidatePrototype", .str candProto),
          ("candidateDefinition", candDef),
          ("overlayPatch", ovPatch),
          ("sealCandidate", .bool sealCand),
          ("newlyDiscovered", .arr (discovered.map encodeArchiveRecordJson).toArray),
          ("newlyRepairedCount", .num repaired) ]
    | .admitRegistryCrossover parentAId parentBId childId protoA protoB childProto childDef ovPatch sealChild discovered repaired =>
        [ ("parentAId", .str parentAId),
          ("parentBId", .str parentBId),
          ("childId", .str childId),
          ("parentPrototypeA", .str protoA),
          ("parentPrototypeB", .str protoB),
          ("childPrototype", .str childProto),
          ("childDefinition", childDef),
          ("overlayPatch", ovPatch),
          ("sealChild", .bool sealChild),
          ("newlyDiscovered", .arr (discovered.map encodeArchiveRecordJson).toArray),
          ("newlyRepairedCount", .num repaired) ]
    | .admitRegistrySweep parentId baseProto familySpec bindings =>
        [ ("parentId", .str parentId),
          ("basePrototype", .str baseProto),
          ("familySpec", familySpec),
          ("bindings", .arr (bindings.map encodeSweepBindingJson).toArray) ]
  Json.mkObj (header ++ body)

/-- Open declarative multi-proposal transaction batch submitted by an external
reasoning engine or trajectory replay pipeline. -/
structure ProposalBatch where
  schema    : String := proposalBatchSchema
  sessionId : String
  mode      : TransactionMode := .atomic
  proposals : List ReasoningProposal

/-- Lossless JSON encoding of `ProposalBatch`. -/
def ProposalBatch.toJson (b : ProposalBatch) : Json :=
  Json.mkObj
    [ ("schema", .str b.schema),
      ("sessionId", .str b.sessionId),
      ("mode", .str b.mode.toTag),
      ("proposals", .arr (b.proposals.map encodeReasoningProposalJson).toArray) ]

/-- Fail-closed JSON decoder for `"leanpoo.reasoning-batch.v1"` payloads. -/
def decodeProposalBatchE (j : Json) (ctx : String := "proposal-batch") :
    Except String ProposalBatch := do
  let schema ←
    match j.getObjVal? "schema" with
    | .ok (.str s) => pure s
    | .ok _ => .error s!"{ctx}.schema: expected string"
    | .error _ => pure proposalBatchSchema
  let sessionId ←
    match j.getObjVal? "sessionId" with
    | .ok (.str s) =>
        if s.trimAscii.toString.isEmpty then
          .error s!"{ctx}.sessionId: must be non-empty"
        else pure s
    | _ => .error s!"{ctx}.sessionId: expected non-empty string"
  let mode ←
    match j.getObjVal? "mode" with
    | .ok (.str m) => TransactionMode.ofTagE m s!"{ctx}.mode"
    | .ok _ => .error s!"{ctx}.mode: expected string"
    | .error _ => pure .atomic
  let proposals ←
    match j.getObjVal? "proposals" with
    | .ok (.arr arr) =>
        arr.toList.mapIdxM fun idx item =>
          decodeReasoningProposalE item s!"{ctx}.proposals[{idx}]"
    | _ => .error s!"{ctx}.proposals: expected array"
  pure { schema := schema, sessionId := sessionId, mode := mode, proposals := proposals }

/-- Structured outcome emitted by `applyProposalBatch`. -/
structure BatchOutcome where
  schema        : String := batchOutcomeSchema
  committed     : Bool
  sessionId     : String
  mode          : TransactionMode
  appliedCount  : Nat
  rejectedCount : Nat
  feedbacks     : List ReasoningFeedback
  registryDiff  : Json
  certificate?  : Option LineageCertificate := none
  nextContext?  : Option Json := none

/-- Lossless JSON encoding of `BatchOutcome`. -/
def BatchOutcome.toJson (o : BatchOutcome) : Json :=
  let base : List (String × Json) :=
    [ ("schema", .str o.schema),
      ("committed", .bool o.committed),
      ("sessionId", .str o.sessionId),
      ("mode", .str o.mode.toTag),
      ("appliedCount", .num o.appliedCount),
      ("rejectedCount", .num o.rejectedCount),
      ("feedbackCount", .num o.feedbacks.length),
      ("feedbacks", .arr (o.feedbacks.map ReasoningFeedback.toJson).toArray),
      ("registryDiff", o.registryDiff) ]
  let withCert :=
    match o.certificate? with
    | some c => base ++ [("certificate", c.toJson)]
    | none => base
  let withCtx :=
    match o.nextContext? with
    | some nc => withCert ++ [("nextContext", nc)]
    | none => withCert
  Json.mkObj withCtx

/-! ## 3. Pure Transactional Evaluators & Deterministic Trajectory Replay -/

/-- Execute proposals sequentially with fail-fast termination on the first
rejected step. Returns `(allAdmitted, feedbacks, gFinal, regFinal)`. -/
def runAtomicProposals
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (ps : List ReasoningProposal) (ctx : String) :
    Bool × List ReasoningFeedback × EvolutionGraph × PrototypeRegistry :=
  match ps with
  | [] => (true, [], g, reg)
  | p :: rest =>
      let (fb, g1, reg1) := applyReasoningProposal g reg p ctx
      if fb.admitted then
        let (okRest, fbs, g2, reg2) := runAtomicProposals g1 reg1 rest ctx
        (okRest, fb :: fbs, g2, reg2)
      else
        (false, [fb], g, reg)

/-- Execute every proposal sequentially, admitting lawful refinements while
retaining structured rejection diagnostics for unlawful proposals. -/
def runBestEffortProposals
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (ps : List ReasoningProposal) (ctx : String) :
    List ReasoningFeedback × EvolutionGraph × PrototypeRegistry :=
  match ps with
  | [] => ([], g, reg)
  | p :: rest =>
      let (fb, g1, reg1) := applyReasoningProposal g reg p ctx
      let (fbs, g2, reg2) := runBestEffortProposals g1 reg1 rest ctx
      (fb :: fbs, g2, reg2)

/-- Build a canonical `BatchOutcome` snapshot from execution results. -/
private def mkBatchOutcome
    (committed : Bool) (sessionId : String) (mode : TransactionMode)
    (appliedCount rejectedCount : Nat) (feedbacks : List ReasoningFeedback)
    (regBefore : PrototypeRegistry) (gAfter : EvolutionGraph)
    (regAfter : PrototypeRegistry) (ctx : String) : BatchOutcome :=
  { schema := batchOutcomeSchema,
    committed := committed,
    sessionId := sessionId,
    mode := mode,
    appliedCount := appliedCount,
    rejectedCount := rejectedCount,
    feedbacks := feedbacks,
    registryDiff := diffRegistriesJson regBefore regAfter,
    certificate? := (extractLineageCertificateE gAfter regAfter ctx).toOption,
    nextContext? := (reasoningEvolutionContextE gAfter regAfter ctx).toOption }

/-- Apply an open `ProposalBatch` against `(g, reg)` under either `.atomic`
(all-or-nothing rollback on rejection) or `.bestEffort` (per-step ledger)
semantics. -/
def applyProposalBatch
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (batch : ProposalBatch) (ctx : String := "reasoning-transaction") :
    BatchOutcome × EvolutionGraph × PrototypeRegistry :=
  if batch.schema != proposalBatchSchema then
    let fb : ReasoningFeedback :=
      { schema := reasoningFeedbackSchema,
        admitted := false,
        code := .invalidSchema,
        reason := s!"{ctx}: unsupported batch schema '{batch.schema}', expected '{proposalBatchSchema}'",
        reasoningTraceId := batch.sessionId,
        operationTag := "proposal-batch",
        registryDiff := diffRegistriesJson reg reg,
        nextContext? := (reasoningEvolutionContextE g reg ctx).toOption }
    (mkBatchOutcome false batch.sessionId batch.mode 0 1 [fb] reg g reg ctx, g, reg)
  else
    match batch.mode with
    | .atomic =>
        let (allOk, fbs, gFinal, regFinal) := runAtomicProposals g reg batch.proposals ctx
        if allOk then
          (mkBatchOutcome true batch.sessionId .atomic fbs.length 0 fbs reg gFinal regFinal ctx,
            gFinal, regFinal)
        else
          (mkBatchOutcome false batch.sessionId .atomic 0 1 fbs reg g reg ctx, g, reg)
    | .bestEffort =>
        let (fbs, gFinal, regFinal) := runBestEffortProposals g reg batch.proposals ctx
        let applied := (fbs.filter (·.admitted)).length
        let rejected := fbs.length - applied
        (mkBatchOutcome true batch.sessionId .bestEffort applied rejected fbs reg gFinal regFinal ctx,
          gFinal, regFinal)

/-- Deterministically replay a recorded multi-step proposal trajectory against
a declared initial `(g0, reg0)` under strict `.atomic` semantics.

Succeeds iff every proposal in `trajectory` is admitted by the Lean kernel,
returning the certified `(BatchOutcome, gFinal, regFinal)`. Fails closed with
the exact failing step's `FeedbackCode`, `reasoningTraceId`, and `reason`. -/
def verifyTrajectoryReplayE
    (g0 : EvolutionGraph) (reg0 : PrototypeRegistry)
    (sessionId : String) (trajectory : List ReasoningProposal)
    (ctx : String := "trajectory-replay") :
    Except String (BatchOutcome × EvolutionGraph × PrototypeRegistry) :=
  let batch : ProposalBatch :=
    { schema := proposalBatchSchema,
      sessionId := sessionId,
      mode := .atomic,
      proposals := trajectory }
  let res := applyProposalBatch g0 reg0 batch ctx
  if res.1.committed then
    .ok res
  else
    let failMsg :=
      match res.1.feedbacks.reverse.head? with
      | some fb =>
          s!"{ctx}: replay rejected at trace '{fb.reasoningTraceId}' [{fb.code.toTag}]: {fb.reason}"
      | none =>
          s!"{ctx}: replay rejected for session '{sessionId}'"
    .error failMsg

/-! ## 4. Constructive Kernel Theorems -/

/-- `runAtomicProposals` unconditionally preserves `registryRefines`. -/
theorem runAtomicProposals_refines
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (ps : List ReasoningProposal) (ctx : String) :
    registryRefines reg (runAtomicProposals g reg ps ctx).2.2.2 = true := by
  induction ps generalizing g reg with
  | nil =>
      exact registryRefines_refl reg
  | cons p rest ih =>
      unfold runAtomicProposals
      generalize hStep : applyReasoningProposal g reg p ctx = step
      rcases step with ⟨fb, g1, reg1⟩
      have hRef1 : registryRefines reg reg1 = true := by
        have h := applyReasoningProposal_refines_registry g reg p ctx
        rw [hStep] at h
        exact h
      dsimp only
      split
      · have hRef2 : registryRefines reg1 (runAtomicProposals g1 reg1 rest ctx).2.2.2 = true :=
          ih g1 reg1
        exact registryRefines_trans hRef1 hRef2
      · exact registryRefines_refl reg

/-- `runBestEffortProposals` unconditionally preserves `registryRefines`. -/
theorem runBestEffortProposals_refines
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (ps : List ReasoningProposal) (ctx : String) :
    registryRefines reg (runBestEffortProposals g reg ps ctx).2.2 = true := by
  induction ps generalizing g reg with
  | nil =>
      exact registryRefines_refl reg
  | cons p rest ih =>
      unfold runBestEffortProposals
      generalize hStep : applyReasoningProposal g reg p ctx = step
      rcases step with ⟨fb, g1, reg1⟩
      have hRef1 : registryRefines reg reg1 = true := by
        have h := applyReasoningProposal_refines_registry g reg p ctx
        rw [hStep] at h
        exact h
      have hRef2 : registryRefines reg1 (runBestEffortProposals g1 reg1 rest ctx).2.2 = true :=
        ih g1 reg1
      exact registryRefines_trans hRef1 hRef2

/-- **Schema Fail-Closed Theorem**: a `ProposalBatch` with a mismatched schema
never commits and leaves `(g, reg)` bit-for-bit unchanged. -/
theorem applyProposalBatch_rejects_wrong_schema
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (batch : ProposalBatch) (ctx : String)
    (hBad : batch.schema != proposalBatchSchema) :
    (applyProposalBatch g reg batch ctx).1.committed = false ∧
      (applyProposalBatch g reg batch ctx).2 = (g, reg) := by
  unfold applyProposalBatch
  simp [hBad, mkBatchOutcome]

/-- **Atomic All-or-Nothing Rollback Theorem**: in `.atomic` mode, whenever
`committed = false`, the returned `(EvolutionGraph, PrototypeRegistry)` is
guaranteed to equal the exact initial `(g, reg)`. -/
theorem applyProposalBatch_atomic_rollback_on_reject
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (batch : ProposalBatch) (ctx : String)
    (hMode : batch.mode = .atomic)
    (hRej : (applyProposalBatch g reg batch ctx).1.committed = false) :
    (applyProposalBatch g reg batch ctx).2 = (g, reg) := by
  unfold applyProposalBatch at hRej ⊢
  cases hSch : (batch.schema != proposalBatchSchema) with
  | true =>
      simp only [↓reduceIte]
  | false =>
      simp only [hSch, Bool.false_eq_true, ↓reduceIte, hMode] at hRej ⊢
      generalize hRun : runAtomicProposals g reg batch.proposals ctx = runRes at hRej ⊢
      rcases runRes with ⟨allOk, fbs, gF, regF⟩
      cases allOk with
      | true =>
          simp [mkBatchOutcome] at hRej
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]

/-- **Unconditional Compositional Batch Refinement Theorem**: for EVERY
`ProposalBatch` in EITHER `.atomic` OR `.bestEffort` mode, the resulting
`PrototypeRegistry` provably refines the starting registry. -/
theorem applyProposalBatch_refines_registry
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (batch : ProposalBatch) (ctx : String) :
    registryRefines reg (applyProposalBatch g reg batch ctx).2.2 = true := by
  unfold applyProposalBatch
  cases hSch : (batch.schema != proposalBatchSchema) with
  | true =>
      simp only [↓reduceIte]
      exact registryRefines_refl reg
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hMode : batch.mode with
      | atomic =>
          dsimp only
          generalize hRun : runAtomicProposals g reg batch.proposals ctx = runRes
          rcases runRes with ⟨allOk, fbs, gF, regF⟩
          cases allOk with
          | true =>
              simp only [↓reduceIte]
              have hRef := runAtomicProposals_refines g reg batch.proposals ctx
              rw [hRun] at hRef
              exact hRef
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact registryRefines_refl reg
      | bestEffort =>
          dsimp only
          generalize hRun : runBestEffortProposals g reg batch.proposals ctx = runRes
          rcases runRes with ⟨fbs, gF, regF⟩
          have hRef := runBestEffortProposals_refines g reg batch.proposals ctx
          rw [hRun] at hRef
          exact hRef

/-- **Empty Batch Identity Theorem**: a schema-valid empty batch always commits
and preserves `(g, reg)`. -/
theorem applyProposalBatch_empty_preserves_state
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (batch : ProposalBatch) (ctx : String)
    (hSch : batch.schema = proposalBatchSchema)
    (hEmpty : batch.proposals = []) :
    (applyProposalBatch g reg batch ctx).1.committed = true ∧
      (applyProposalBatch g reg batch ctx).2 = (g, reg) := by
  unfold applyProposalBatch
  have hNe : (batch.schema != proposalBatchSchema) = false := by
    simp [hSch]
  simp only [hNe, Bool.false_eq_true, ↓reduceIte, hEmpty]
  cases batch.mode <;> simp [runAtomicProposals, runBestEffortProposals, mkBatchOutcome]

/-- **Certified Trajectory Replay Soundness Theorem**: whenever
`verifyTrajectoryReplayE` returns `.ok (outcome, gFinal, regFinal)`, the replay
committed cleanly and `registryRefines reg0 regFinal = true`. -/
theorem verifyTrajectoryReplayE_refines_registry
    (g0 : EvolutionGraph) (reg0 : PrototypeRegistry)
    (sessionId : String) (trajectory : List ReasoningProposal) (ctx : String)
    (out : BatchOutcome) (gFinal : EvolutionGraph) (regFinal : PrototypeRegistry)
    (hOk : verifyTrajectoryReplayE g0 reg0 sessionId trajectory ctx = .ok (out, gFinal, regFinal)) :
    out.committed = true ∧ registryRefines reg0 regFinal = true := by
  unfold verifyTrajectoryReplayE at hOk
  dsimp only at hOk
  split at hOk
  · rename_i hC
    injection hOk with hEq
    have hRef := applyProposalBatch_refines_registry g0 reg0
      { schema := proposalBatchSchema, sessionId := sessionId, mode := .atomic, proposals := trajectory } ctx
    rw [hEq] at hC hRef
    exact ⟨hC, hRef⟩
  · cases hOk

end LeanPoo.Evolution
