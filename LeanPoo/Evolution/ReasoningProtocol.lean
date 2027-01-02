/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open Reasoning-Evolution Proposal & Structured Feedback Protocol
  (`LeanPoo.Evolution.ReasoningProtocol`).

  Pure declarative formal interface between external LLM reasoning runtimes
  (e.g., AI agentic labs, KONT inference engines, AMRR data pipelines, CI
  verifiers) and the immutable Lean 4 verification kernel:

  - **Owned strictly here**:
    1. Versioned open input schema `"leanpoo.reasoning-proposal.v1"`
       (`ProposalOperation`, `ReasoningProposal`, `decodeReasoningProposalE`)
       covering prototype registration, monotonic sealing, C3/C4 registry edge
       admission, dual-parent diamond crossover, and atomic `$variants` sweep.
    2. Versioned open output schema `"leanpoo.reasoning-feedback.v1"`
       (`FeedbackCode`, `ReasoningFeedback`) emitted on EVERY proposal with
       typed diagnostic codes, lossless `diffRegistriesJson`, tamper-evident
       `LineageCertificate`, and refreshed `reasoningEvolutionContextE`.
    3. Fail-closed transactional adjudicator `applyReasoningProposal` backed by
       constructive Lean 4 kernel theorems (`0 sorryAx`, `0 native_decide`,
       `0 Lean.ofReduceBool`):
       - `admitRegistryExtensionEdge_refines`
       - `admitRegistryCrossoverEdge_refines`
       - `applyReasoningProposal_rejects_wrong_schema`
       - `applyReasoningProposal_preserves_state_on_reject`
       - `applyReasoningProposal_refines_registry`
       - `applyReasoningProposal_admitted_iff_code_accepted`

  - **Explicitly excluded (owned by external runtimes)**:
    search loops, stopping/halting policies, prompt/model routing, RL trainers,
    and trajectory dataset orchestration.
-/

import LeanPoo.Evolution.LineageAudit

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Structured Feedback Taxonomy -/

/-- Canonical schema version for open Reasoning-Evolution proposals. -/
def reasoningProposalSchema : String := "leanpoo.reasoning-proposal.v1"

/-- Canonical schema version for open Reasoning-Evolution feedback responses. -/
def reasoningFeedbackSchema : String := "leanpoo.reasoning-feedback.v1"

/-- Machine-typed formal adjudication outcome so external reasoning engines
adapt algebraically without scraping prose error strings. -/
inductive FeedbackCode where
  | accepted
  | kernelTampered
  | floorWeakened
  | sealedViolation
  | ancestryOmitted
  | archiveRegressed
  | duplicateNode
  | unknownReference
  | invalidSchema
  | rejected
  deriving DecidableEq, Repr

namespace FeedbackCode

def toTag : FeedbackCode → String
  | .accepted => "accepted"
  | .kernelTampered => "kernel-tampered"
  | .floorWeakened => "floor-weakened"
  | .sealedViolation => "sealed-violation"
  | .ancestryOmitted => "ancestry-omitted"
  | .archiveRegressed => "archive-regressed"
  | .duplicateNode => "duplicate-node"
  | .unknownReference => "unknown-reference"
  | .invalidSchema => "invalid-schema"
  | .rejected => "rejected"

end FeedbackCode

private def strContainsSub (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Deterministically classify a formal error detail into a typed
`FeedbackCode`. Never returns `.accepted`. -/
def classifyErrorFeedback (err : String) : FeedbackCode :=
  if strContainsSub err "sealed" then .sealedViolation
  else if strContainsSub err "ancestor" || strContainsSub err "ancestry" || strContainsSub err "inherit" then .ancestryOmitted
  else if strContainsSub err "duplicate" then .duplicateNode
  else if strContainsSub err "unknown" || strContainsSub err "not found" || strContainsSub err "missing" then
    .unknownReference
  else if strContainsSub err "floor" || strContainsSub err "weak" then .floorWeakened
  else if strContainsSub err "kernel" || strContainsSub err "tamper" then .kernelTampered
  else if strContainsSub err "archive" || strContainsSub err "regress" then .archiveRegressed
  else .rejected

/-- Deterministically classify a rejected `EvolutionVerdict` + detail string.
Never returns `.accepted`. -/
def classifyRejectionVerdict (v : EvolutionVerdict) (reason : String) : FeedbackCode :=
  match v with
  | .kernelTampered =>
      if strContainsSub reason "sealed" then .sealedViolation
      else if strContainsSub reason "ancestor" || strContainsSub reason "ancestry" || strContainsSub reason "inherit" then .ancestryOmitted
      else .kernelTampered
  | .regressed =>
      if strContainsSub reason "duplicate" then .duplicateNode
      else if strContainsSub reason "missing" || strContainsSub reason "unknown" then .unknownReference
      else if strContainsSub reason "archive" then .archiveRegressed
      else if strContainsSub reason "floor" then .floorWeakened
      else .archiveRegressed
  | .weakened => .floorWeakened
  | .unchanged => .floorWeakened
  | .improved => .rejected

private theorem classifyErrorFeedback_ne_accepted (err : String) :
    classifyErrorFeedback err ≠ .accepted := by
  unfold classifyErrorFeedback
  repeat (split <;> try (intro h; cases h))

private theorem classifyRejectionVerdict_ne_accepted (v : EvolutionVerdict) (reason : String) :
    classifyRejectionVerdict v reason ≠ .accepted := by
  cases v <;> simp only [classifyRejectionVerdict] <;>
    (try (intro h; cases h)) <;>
    repeat (split <;> try (intro h; cases h))

/-! ## 2. Open Declarative Proposal & Feedback Data Structures -/

/-- Pure declarative evolution operations an external reasoning engine may
propose over `(EvolutionGraph, PrototypeRegistry)`. -/
inductive ProposalOperation where
  | registerPrototype
      (name : String)
      (prototype : Json)
      (sealAfter : Bool := false)
  | sealPrototype
      (name : String)
  | admitRegistryEdge
      (parentId childId basePrototype candidatePrototype : String)
      (candidateDefinition : Json)
      (overlayPatch : Json := Json.mkObj [])
      (sealCandidate : Bool := false)
      (newlyDiscovered : List ArchiveRecord := [])
      (newlyRepairedCount : Nat := 0)
  | admitRegistryCrossover
      (parentAId parentBId childId parentPrototypeA parentPrototypeB childPrototype : String)
      (childDefinition : Json)
      (overlayPatch : Json := Json.mkObj [])
      (sealChild : Bool := false)
      (newlyDiscovered : List ArchiveRecord := [])
      (newlyRepairedCount : Nat := 0)
  | admitRegistrySweep
      (parentId basePrototype : String)
      (familySpec : Json)
      (bindings : List SweepVariantBinding)

namespace ProposalOperation

def tag : ProposalOperation → String
  | .registerPrototype _ _ _ => "register-prototype"
  | .sealPrototype _ => "seal-prototype"
  | .admitRegistryEdge .. => "admit-registry-edge"
  | .admitRegistryCrossover .. => "admit-registry-crossover"
  | .admitRegistrySweep .. => "admit-registry-sweep"

end ProposalOperation

/-- Versioned open proposal envelope submitted by an external reasoning engine. -/
structure ReasoningProposal where
  schema : String := reasoningProposalSchema
  reasoningTraceId : String := ""
  rationale : String := ""
  operation : ProposalOperation

/-- Structured formal feedback envelope emitted for every proposal (accepted or
rejected), pairing typed `FeedbackCode`, exact `diffRegistriesJson`,
tamper-evident `LineageCertificate`, and refreshed `reasoningEvolutionContextE`. -/
structure ReasoningFeedback where
  schema : String := reasoningFeedbackSchema
  admitted : Bool
  code : FeedbackCode
  reason : String
  reasoningTraceId : String
  operationTag : String
  registryDiff : Json
  certificate? : Option LineageCertificate := none
  nextContext? : Option Json := none

namespace ReasoningFeedback

def toJson (fb : ReasoningFeedback) : Json :=
  let base : List (String × Json) :=
    [ ("schema", .str fb.schema),
      ("admitted", .bool fb.admitted),
      ("code", .str fb.code.toTag),
      ("reason", .str fb.reason),
      ("reasoningTraceId", .str fb.reasoningTraceId),
      ("operation", .str fb.operationTag),
      ("registryDiff", fb.registryDiff) ]
  let withCert :=
    match fb.certificate? with
    | some c => base ++ [("certificate", c.toJson)]
    | none => base
  let withCtx :=
    match fb.nextContext? with
    | some snap => withCert ++ [("nextContext", snap)]
    | none => withCert
  Json.mkObj withCtx

end ReasoningFeedback

/-! ## 3. Lossless Open JSON Decoder for `ReasoningProposal` -/

private def reqStrP (j : Json) (k ctx : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: field '{k}' must be a string"
  | .error _ => .error s!"{ctx}: missing required string field '{k}'"

private def reqFieldP (j : Json) (k ctx : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"{ctx}: missing required field '{k}'"

private def optStrP (j : Json) (k defaultVal : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => defaultVal

private def optBoolP (j : Json) (k : String) (defaultVal : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => defaultVal

private def optNatP (j : Json) (k ctx : String) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => .ok 0
  | .ok (.num n) =>
      if n.exponent == 0 && n.mantissa >= 0 then .ok n.mantissa.toNat
      else .error s!"{ctx}: field '{k}' must be a non-negative integer"
  | .ok _ => .error s!"{ctx}: field '{k}' must be a non-negative integer"

private def optArchiveP (j : Json) (k ctx : String) : Except String (List ArchiveRecord) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr xs) => xs.toList.mapM fun item => decodeArchiveRecordE item s!"{ctx}.{k}"
  | .ok _ => .error s!"{ctx}: field '{k}' must be an array"

/-- Decode a versioned `"leanpoo.reasoning-proposal.v1"` JSON payload. -/
def decodeReasoningProposalE (j : Json) (ctx : String := "reasoning-proposal") :
    Except String ReasoningProposal := do
  let schema := optStrP j "schema" reasoningProposalSchema
  if schema != reasoningProposalSchema then
    .error s!"{ctx}: unsupported schema '{schema}', expected '{reasoningProposalSchema}'"
  let traceId := optStrP j "reasoningTraceId" ""
  let rationale := optStrP j "rationale" ""
  let kind ← reqStrP j "kind" ctx
  let op ←
    match kind with
    | "register-prototype" => do
        let name ← reqStrP j "name" ctx
        let proto ← reqFieldP j "prototype" ctx
        pure <| ProposalOperation.registerPrototype name proto (optBoolP j "sealAfter" false)
    | "seal-prototype" => do
        let name ← reqStrP j "name" ctx
        pure <| ProposalOperation.sealPrototype name
    | "admit-registry-edge" => do
        let parentId ← reqStrP j "parentId" ctx
        let childId ← reqStrP j "childId" ctx
        let baseProto ← reqStrP j "basePrototype" ctx
        let candProto ← reqStrP j "candidatePrototype" ctx
        let candDef ← reqFieldP j "candidateDefinition" ctx
        let ovPatch := match j.getObjVal? "overlayPatch" with | .ok v => v | .error _ => Json.mkObj []
        let sealCand := optBoolP j "sealCandidate" false
        let discovered ← optArchiveP j "newlyDiscovered" ctx
        let repaired ← optNatP j "newlyRepairedCount" ctx
        pure <| ProposalOperation.admitRegistryEdge parentId childId baseProto candProto
          candDef ovPatch sealCand discovered repaired
    | "admit-registry-crossover" => do
        let parentAId ← reqStrP j "parentAId" ctx
        let parentBId ← reqStrP j "parentBId" ctx
        let childId ← reqStrP j "childId" ctx
        let protoA ← reqStrP j "parentPrototypeA" ctx
        let protoB ← reqStrP j "parentPrototypeB" ctx
        let childProto ← reqStrP j "childPrototype" ctx
        let childDef ← reqFieldP j "childDefinition" ctx
        let ovPatch := match j.getObjVal? "overlayPatch" with | .ok v => v | .error _ => Json.mkObj []
        let sealChild := optBoolP j "sealChild" false
        let discovered ← optArchiveP j "newlyDiscovered" ctx
        let repaired ← optNatP j "newlyRepairedCount" ctx
        pure <| ProposalOperation.admitRegistryCrossover parentAId parentBId childId
          protoA protoB childProto childDef ovPatch sealChild discovered repaired
    | "admit-registry-sweep" => do
        let parentId ← reqStrP j "parentId" ctx
        let baseProto ← reqStrP j "basePrototype" ctx
        let familySpec ← reqFieldP j "familySpec" ctx
        let bindings ←
          match j.getObjVal? "bindings" with
          | .ok (.arr xs) =>
              xs.toList.mapM fun item => decodeSweepVariantBindingE item s!"{ctx}.bindings"
          | .ok _ => .error s!"{ctx}: 'bindings' must be an array"
          | .error _ => .error s!"{ctx}: missing required array field 'bindings'"
        pure <| ProposalOperation.admitRegistrySweep parentId baseProto familySpec bindings
    | other =>
        .error s!"{ctx}: unsupported proposal kind '{other}'"
  pure
    { schema := schema
      reasoningTraceId := traceId
      rationale := rationale
      operation := op }

/-! ## 4. Constructive Refinement Lemmas for Registry Graph Transitions -/

private theorem evaluateRegistryOverlayTransition_refines
    (reg reg' : PrototypeRegistry) (baseProto candidateProto : String)
    (candDef ovPatch : Json) (sealCand : Bool) (digest : String) (gen : Nat)
    (prior newly : List ArchiveRecord) (repaired : Nat) (ctx : String)
    (hSome : (evaluateRegistryOverlayTransition reg baseProto candidateProto candDef
      ovPatch sealCand digest gen prior newly repaired ctx).registry? = some reg') :
    registryRefines reg reg' = true := by
  unfold evaluateRegistryOverlayTransition at hSome
  cases hBase : materializePrototypeE reg baseProto s!"{ctx}.base" with
  | error _ => rw [hBase] at hSome; cases hSome
  | ok baseMat =>
      rw [hBase] at hSome; dsimp only at hSome
      cases hBF : extractGenerationFloorE baseMat s!"{ctx}.baseFloor" with
      | error _ => rw [hBF] at hSome; cases hSome
      | ok baseFloor =>
          rw [hBF] at hSome; dsimp only at hSome
          cases hReg : registerPrototypeE reg candidateProto candDef sealCand ctx with
          | error _ => rw [hReg] at hSome; cases hSome
          | ok reg1 =>
              rw [hReg] at hSome; dsimp only at hSome
              cases hLin : linearizeProtoOrderE reg1.entries ctx (reg1.entries.length + 2) [] candidateProto with
              | error _ => rw [hLin] at hSome; cases hSome
              | ok order =>
                  rw [hLin] at hSome; dsimp only at hSome
                  split at hSome
                  · cases hSome
                  · cases hMat : materializeWithOverlayE reg1 candidateProto ovPatch ctx with
                    | error _ => rw [hMat] at hSome; cases hSome
                    | ok candMat =>
                        rw [hMat] at hSome; dsimp only at hSome
                        cases hAF : extractGenerationFloorE candMat s!"{ctx}.candFloor" with
                        | error _ => rw [hAF] at hSome; cases hSome
                        | ok afterFloor =>
                            rw [hAF] at hSome; dsimp only at hSome
                            cases hSome
                            exact registerPrototypeE_refines reg reg' candidateProto candDef sealCand ctx hReg

/-- **Registry-Edge Refinement Theorem**: any admitted registry-backed edge
produces a registry provably refining `reg`. -/
theorem admitRegistryExtensionEdge_refines
    (g g' : EvolutionGraph) (reg reg' : PrototypeRegistry)
    (parentId childId traceId rationale baseProto candProto : String)
    (candDef ovPatch : Json) (sealCand : Bool)
    (newly : List ArchiveRecord) (repaired : Nat) (ctx : String)
    (hAdm : g.admitRegistryExtensionEdge reg parentId childId traceId rationale
      baseProto candProto candDef ovPatch sealCand newly repaired ctx = (.admitted g', some reg')) :
    registryRefines reg reg' = true := by
  unfold EvolutionGraph.admitRegistryExtensionEdge at hAdm
  cases hP : g.findNode? parentId with
  | none => rw [hP] at hAdm; cases hAdm
  | some parent =>
      rw [hP] at hAdm; dsimp only at hAdm
      cases hE : g.admitEdge _ _ with
      | rejected _ _ => rw [hE] at hAdm; cases hAdm
      | admitted _ =>
          rw [hE] at hAdm
          have hRegEq := (Prod.mk.inj hAdm).2
          exact evaluateRegistryOverlayTransition_refines reg reg' baseProto candProto
            candDef ovPatch sealCand parent.kernelDigest (parent.generation + 1)
            parent.archive newly repaired ctx hRegEq

private theorem evaluateRegistryCrossover_refines
    (reg reg' : PrototypeRegistry) (protoA protoB childProto : String)
    (childDef ovPatch : Json) (sealChild : Bool) (digest : String) (gen : Nat)
    (archA archB newly : List ArchiveRecord) (repaired : Nat) (ctx : String)
    (hSome : (evaluateRegistryCrossover reg protoA protoB childProto childDef
      ovPatch sealChild digest gen archA archB newly repaired ctx).registry? = some reg') :
    registryRefines reg reg' = true := by
  unfold evaluateRegistryCrossover at hSome
  cases hA : materializePrototypeE reg protoA s!"{ctx}.parentA" with
  | error _ => rw [hA] at hSome; cases hSome
  | ok matA =>
      rw [hA] at hSome; dsimp only at hSome
      cases hFA : extractGenerationFloorE matA s!"{ctx}.floorA" with
      | error _ => rw [hFA] at hSome; cases hSome
      | ok floorA =>
          rw [hFA] at hSome; dsimp only at hSome
          cases hB : materializePrototypeE reg protoB s!"{ctx}.parentB" with
          | error _ => rw [hB] at hSome; cases hSome
          | ok matB =>
              rw [hB] at hSome; dsimp only at hSome
              cases hFB : extractGenerationFloorE matB s!"{ctx}.floorB" with
              | error _ => rw [hFB] at hSome; cases hSome
              | ok floorB =>
                  rw [hFB] at hSome; dsimp only at hSome
                  cases hReg : registerPrototypeE reg childProto childDef sealChild ctx with
                  | error _ => rw [hReg] at hSome; cases hSome
                  | ok reg1 =>
                      rw [hReg] at hSome; dsimp only at hSome
                      cases hLin : linearizeProtoOrderE reg1.entries ctx (reg1.entries.length + 2) [] childProto with
                      | error _ => rw [hLin] at hSome; cases hSome
                      | ok order =>
                          rw [hLin] at hSome; dsimp only at hSome
                          split at hSome
                          · cases hSome
                          · split at hSome
                            · cases hSome
                            · cases hMat : materializeWithOverlayE reg1 childProto ovPatch ctx with
                              | error _ => rw [hMat] at hSome; cases hSome
                              | ok childMat =>
                                  rw [hMat] at hSome; dsimp only at hSome
                                  cases hAF : extractGenerationFloorE childMat s!"{ctx}.childFloor" with
                                  | error _ => rw [hAF] at hSome; cases hSome
                                  | ok afterFloor =>
                                      rw [hAF] at hSome; dsimp only at hSome
                                      cases hSome
                                      exact registerPrototypeE_refines reg reg' childProto childDef sealChild ctx hReg

/-- **Registry-Crossover Refinement Theorem**: any admitted dual-parent diamond
crossover produces a registry provably refining `reg`. -/
theorem admitRegistryCrossoverEdge_refines
    (g g' : EvolutionGraph) (reg reg' : PrototypeRegistry)
    (parentAId parentBId childId traceId rationale protoA protoB childProto : String)
    (childDef ovPatch : Json) (sealChild : Bool)
    (newly : List ArchiveRecord) (repaired : Nat) (ctx : String)
    (hAdm : g.admitRegistryCrossoverEdge reg parentAId parentBId childId traceId rationale
      protoA protoB childProto childDef ovPatch sealChild newly repaired ctx = (.admitted g', some reg')) :
    registryRefines reg reg' = true := by
  unfold EvolutionGraph.admitRegistryCrossoverEdge at hAdm
  cases hA : g.findNode? parentAId with
  | none => rw [hA] at hAdm; cases hAdm
  | some pA =>
      rw [hA] at hAdm
      cases hB : g.findNode? parentBId with
      | none => rw [hB] at hAdm; cases hAdm
      | some pB =>
          rw [hB] at hAdm; dsimp only at hAdm
          split at hAdm
          · cases hAdm
          · split at hAdm
            · cases hAdm
            · cases hCross : g.admitCrossoverEdge parentAId parentBId childId traceId rationale _ _ _ _ with
              | rejected _ _ => rw [hCross] at hAdm; cases hAdm
              | admitted _ =>
                  rw [hCross] at hAdm
                  have hRegEq := (Prod.mk.inj hAdm).2
                  exact evaluateRegistryCrossover_refines reg reg' protoA protoB childProto
                    childDef ovPatch sealChild pA.kernelDigest (Nat.max pA.generation pB.generation + 1)
                    pA.archive pB.archive newly repaired ctx hRegEq

/-! ## 5. Fail-Closed Transactional Proposal Adjudicator -/

private def mkAcceptedFeedback (g' : EvolutionGraph) (reg reg' : PrototypeRegistry)
    (proposal : ReasoningProposal) (reason ctx : String) : ReasoningFeedback :=
  let cert? := (extractLineageCertificateE g' reg' s!"{ctx}.cert").toOption
  let nextCtx? := (reasoningEvolutionContextE g' reg' s!"{ctx}.context").toOption
  { admitted := true
    code := .accepted
    reason := reason
    reasoningTraceId := proposal.reasoningTraceId
    operationTag := proposal.operation.tag
    registryDiff := diffRegistriesJson reg reg'
    certificate? := cert?
    nextContext? := nextCtx? }

private def mkRejectedFeedback (g : EvolutionGraph) (reg : PrototypeRegistry)
    (proposal : ReasoningProposal) (code : FeedbackCode) (reason ctx : String) :
    ReasoningFeedback :=
  let cert? := (extractLineageCertificateE g reg s!"{ctx}.cert").toOption
  let nextCtx? := (reasoningEvolutionContextE g reg s!"{ctx}.context").toOption
  { admitted := false
    code := code
    reason := reason
    reasoningTraceId := proposal.reasoningTraceId
    operationTag := proposal.operation.tag
    registryDiff := diffRegistriesJson reg reg
    certificate? := cert?
    nextContext? := nextCtx? }

/-- Fail-closed transactional adjudicator for `"leanpoo.reasoning-proposal.v1"`.
Any invalid schema, sealed-prototype collision, ancestry omission, floor
weakening, or kernel drift rejects without mutating `(g, reg)` and emits a
structured `"leanpoo.reasoning-feedback.v1"` diagnostic envelope. -/
def applyReasoningProposal (g : EvolutionGraph) (reg : PrototypeRegistry)
    (proposal : ReasoningProposal) (ctx : String := "reasoning-protocol") :
    ReasoningFeedback × EvolutionGraph × PrototypeRegistry :=
  if proposal.schema != reasoningProposalSchema then
    (mkRejectedFeedback g reg proposal .invalidSchema
      s!"unsupported proposal schema '{proposal.schema}'" ctx, g, reg)
  else
    match proposal.operation with
    | .registerPrototype name proto sealAfter =>
        match registerPrototypeE reg name proto sealAfter ctx with
        | .ok reg' =>
            (mkAcceptedFeedback g reg reg' proposal s!"registered prototype '{name}'" ctx, g, reg')
        | .error err =>
            (mkRejectedFeedback g reg proposal (classifyErrorFeedback err) err ctx, g, reg)
    | .sealPrototype name =>
        match sealRegistryPrototypeE reg name ctx with
        | .ok reg' =>
            (mkAcceptedFeedback g reg reg' proposal s!"sealed prototype '{name}'" ctx, g, reg')
        | .error err =>
            (mkRejectedFeedback g reg proposal (classifyErrorFeedback err) err ctx, g, reg)
    | .admitRegistryEdge parentId childId baseProto candProto candDef ovPatch sealCand discovered repaired =>
        match g.admitRegistryExtensionEdge reg parentId childId proposal.reasoningTraceId
            proposal.rationale baseProto candProto candDef ovPatch sealCand discovered repaired ctx with
        | (.admitted g', some reg') =>
            (mkAcceptedFeedback g' reg reg' proposal s!"admitted registry edge '{parentId}' -> '{childId}'" ctx, g', reg')
        | (.admitted _, none) =>
            (mkRejectedFeedback g reg proposal .rejected "missing updated registry on admitted edge" ctx, g, reg)
        | (.rejected v reason, _) =>
            let detail :=
              match g.findNode? parentId with
              | some parent =>
                  let probe := evaluateRegistryOverlayTransition reg baseProto candProto candDef
                    ovPatch sealCand parent.kernelDigest (parent.generation + 1)
                    parent.archive discovered repaired ctx
                  probe.errorDetail?.getD reason
              | none => reason
            (mkRejectedFeedback g reg proposal (classifyRejectionVerdict v detail) detail ctx, g, reg)
    | .admitRegistryCrossover parentAId parentBId childId protoA protoB childProto childDef ovPatch sealChild discovered repaired =>
        match g.admitRegistryCrossoverEdge reg parentAId parentBId childId proposal.reasoningTraceId
            proposal.rationale protoA protoB childProto childDef ovPatch sealChild discovered repaired ctx with
        | (.admitted g', some reg') =>
            (mkAcceptedFeedback g' reg reg' proposal s!"admitted diamond crossover '{childId}'" ctx, g', reg')
        | (.admitted _, none) =>
            (mkRejectedFeedback g reg proposal .rejected "missing updated registry on admitted crossover" ctx, g, reg)
        | (.rejected v reason, _) =>
            (mkRejectedFeedback g reg proposal (classifyRejectionVerdict v reason) reason ctx, g, reg)
    | .admitRegistrySweep parentId baseProto familySpec bindings =>
        match g.admitRegistryVariantSweep reg parentId baseProto familySpec bindings ctx with
        | .ok res =>
            (mkAcceptedFeedback res.graph reg res.registry proposal
              s!"admitted atomic variant sweep from '{parentId}' ({res.sweep.variants.length} variants)" ctx,
              res.graph, res.registry)
        | .error err =>
            (mkRejectedFeedback g reg proposal (classifyErrorFeedback err) err ctx, g, reg)

/-! ## 6. Constructive Transactional & Monotonicity Soundness Theorems -/

/-- **Schema Guard Theorem**: any proposal with an unsupported schema version
is rejected with `.invalidSchema` and leaves `(g, reg)` untouched. -/
theorem applyReasoningProposal_rejects_wrong_schema
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (proposal : ReasoningProposal) (ctx : String)
    (hBad : proposal.schema ≠ reasoningProposalSchema) :
    let out := applyReasoningProposal g reg proposal ctx
    out.1.admitted = false ∧ out.1.code = .invalidSchema ∧ out.2 = (g, reg) := by
  dsimp only
  unfold applyReasoningProposal
  have hBne : (proposal.schema != reasoningProposalSchema) = true := by
    simp [bne, hBad]
  simp [hBne, mkRejectedFeedback]

/-- **Transactional Rollback Theorem**: whenever `applyReasoningProposal`
rejects a proposal (`admitted = false`), both `EvolutionGraph` and
`PrototypeRegistry` remain propositionally identical to `(g, reg)`. -/
theorem applyReasoningProposal_preserves_state_on_reject
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (proposal : ReasoningProposal) (ctx : String)
    (hRej : (applyReasoningProposal g reg proposal ctx).1.admitted = false) :
    (applyReasoningProposal g reg proposal ctx).2 = (g, reg) := by
  unfold applyReasoningProposal at hRej ⊢
  cases hSch : (proposal.schema != reasoningProposalSchema) with
  | true => simp
  | false =>
      simp only [hSch, Bool.false_eq_true, ↓reduceIte] at hRej ⊢
      cases hOp : proposal.operation with
      | registerPrototype name proto sealAfter =>
          simp only [hOp] at hRej ⊢
          cases hR : registerPrototypeE reg name proto sealAfter ctx with
          | ok reg' => simp [hR, mkAcceptedFeedback] at hRej
          | error err => simp
      | sealPrototype name =>
          simp only [hOp] at hRej ⊢
          cases hS : sealRegistryPrototypeE reg name ctx with
          | ok reg' => simp [hS, mkAcceptedFeedback] at hRej
          | error err => simp
      | admitRegistryEdge parentId childId baseProto candProto candDef ovPatch sealCand discovered repaired =>
          simp only [hOp] at hRej ⊢
          cases hA : g.admitRegistryExtensionEdge reg parentId childId proposal.reasoningTraceId
              proposal.rationale baseProto candProto candDef ovPatch sealCand discovered repaired ctx with
          | mk adm reg'? =>
              cases adm with
              | admitted g' =>
                  cases reg'? with
                  | some reg' => simp [hA, mkAcceptedFeedback] at hRej
                  | none => simp
              | rejected v reason => simp
      | admitRegistryCrossover parentAId parentBId childId protoA protoB childProto childDef ovPatch sealChild discovered repaired =>
          simp only [hOp] at hRej ⊢
          cases hA : g.admitRegistryCrossoverEdge reg parentAId parentBId childId proposal.reasoningTraceId
              proposal.rationale protoA protoB childProto childDef ovPatch sealChild discovered repaired ctx with
          | mk adm reg'? =>
              cases adm with
              | admitted g' =>
                  cases reg'? with
                  | some reg' => simp [hA, mkAcceptedFeedback] at hRej
                  | none => simp
              | rejected v reason => simp
      | admitRegistrySweep parentId baseProto familySpec bindings =>
          simp only [hOp] at hRej ⊢
          cases hW : g.admitRegistryVariantSweep reg parentId baseProto familySpec bindings ctx with
          | ok res => simp [hW, mkAcceptedFeedback] at hRej
          | error err => simp

/-- **Unconditional Monotonic Refinement Theorem**: for EVERY proposal
(accepted OR rejected), the resulting `PrototypeRegistry` provably refines the
starting registry (`registryRefines reg reg' = true`). -/
theorem applyReasoningProposal_refines_registry
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (proposal : ReasoningProposal) (ctx : String) :
    registryRefines reg (applyReasoningProposal g reg proposal ctx).2.2 = true := by
  unfold applyReasoningProposal
  cases hSch : (proposal.schema != reasoningProposalSchema) with
  | true =>
      simp only [↓reduceIte]
      exact registryRefines_refl reg
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hOp : proposal.operation with
      | registerPrototype name proto sealAfter =>
          dsimp only
          cases hR : registerPrototypeE reg name proto sealAfter ctx with
          | ok reg' => exact registerPrototypeE_refines reg reg' name proto sealAfter ctx hR
          | error _ => exact registryRefines_refl reg
      | sealPrototype name =>
          dsimp only
          cases hS : sealRegistryPrototypeE reg name ctx with
          | ok reg' => exact sealRegistryPrototypeE_refines reg reg' name ctx hS
          | error _ => exact registryRefines_refl reg
      | admitRegistryEdge parentId childId baseProto candProto candDef ovPatch sealCand discovered repaired =>
          dsimp only
          cases hA : g.admitRegistryExtensionEdge reg parentId childId proposal.reasoningTraceId
              proposal.rationale baseProto candProto candDef ovPatch sealCand discovered repaired ctx with
          | mk adm reg'? =>
              cases adm with
              | admitted g' =>
                  cases reg'? with
                  | some reg' =>
                      exact admitRegistryExtensionEdge_refines g g' reg reg' parentId childId
                        proposal.reasoningTraceId proposal.rationale baseProto candProto candDef
                        ovPatch sealCand discovered repaired ctx hA
                  | none => exact registryRefines_refl reg
              | rejected _ _ => exact registryRefines_refl reg
      | admitRegistryCrossover parentAId parentBId childId protoA protoB childProto childDef ovPatch sealChild discovered repaired =>
          dsimp only
          cases hA : g.admitRegistryCrossoverEdge reg parentAId parentBId childId proposal.reasoningTraceId
              proposal.rationale protoA protoB childProto childDef ovPatch sealChild discovered repaired ctx with
          | mk adm reg'? =>
              cases adm with
              | admitted g' =>
                  cases reg'? with
                  | some reg' =>
                      exact admitRegistryCrossoverEdge_refines g g' reg reg' parentAId parentBId
                        childId proposal.reasoningTraceId proposal.rationale protoA protoB childProto
                        childDef ovPatch sealChild discovered repaired ctx hA
                  | none => exact registryRefines_refl reg
              | rejected _ _ => exact registryRefines_refl reg
      | admitRegistrySweep parentId baseProto familySpec bindings =>
          dsimp only
          cases hW : g.admitRegistryVariantSweep reg parentId baseProto familySpec bindings ctx with
          | ok res =>
              exact admitRegistryVariantSweep_refines g reg parentId baseProto familySpec bindings ctx res hW
          | error _ => exact registryRefines_refl reg

/-- **Feedback Code Coherence Theorem**: `admitted = true` iff `code = .accepted`. -/
theorem applyReasoningProposal_admitted_iff_code_accepted
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (proposal : ReasoningProposal) (ctx : String) :
    (applyReasoningProposal g reg proposal ctx).1.admitted = true ↔
      (applyReasoningProposal g reg proposal ctx).1.code = .accepted := by
  unfold applyReasoningProposal
  cases hSch : (proposal.schema != reasoningProposalSchema) with
  | true => simp [mkRejectedFeedback]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hOp : proposal.operation with
      | registerPrototype name proto sealAfter =>
          dsimp only
          cases hR : registerPrototypeE reg name proto sealAfter ctx with
          | ok _ => simp [mkAcceptedFeedback]
          | error err => simp [mkRejectedFeedback, classifyErrorFeedback_ne_accepted err]
      | sealPrototype name =>
          dsimp only
          cases hS : sealRegistryPrototypeE reg name ctx with
          | ok _ => simp [mkAcceptedFeedback]
          | error err => simp [mkRejectedFeedback, classifyErrorFeedback_ne_accepted err]
      | admitRegistryEdge parentId childId baseProto candProto candDef ovPatch sealCand discovered repaired =>
          dsimp only
          cases hA : g.admitRegistryExtensionEdge reg parentId childId proposal.reasoningTraceId
              proposal.rationale baseProto candProto candDef ovPatch sealCand discovered repaired ctx with
          | mk adm reg'? =>
              cases adm with
              | admitted g' =>
                  cases reg'? with
                  | some _ => simp [mkAcceptedFeedback]
                  | none => simp [mkRejectedFeedback]
              | rejected v reason =>
                  simp [mkRejectedFeedback, classifyRejectionVerdict_ne_accepted v]
      | admitRegistryCrossover parentAId parentBId childId protoA protoB childProto childDef ovPatch sealChild discovered repaired =>
          dsimp only
          cases hA : g.admitRegistryCrossoverEdge reg parentAId parentBId childId proposal.reasoningTraceId
              proposal.rationale protoA protoB childProto childDef ovPatch sealChild discovered repaired ctx with
          | mk adm reg'? =>
              cases adm with
              | admitted g' =>
                  cases reg'? with
                  | some _ => simp [mkAcceptedFeedback]
                  | none => simp [mkRejectedFeedback]
              | rejected v reason =>
                  simp [mkRejectedFeedback, classifyRejectionVerdict_ne_accepted v]
      | admitRegistrySweep parentId baseProto familySpec bindings =>
          dsimp only
          cases hW : g.admitRegistryVariantSweep reg parentId baseProto familySpec bindings ctx with
          | ok _ => simp [mkAcceptedFeedback]
          | error err => simp [mkRejectedFeedback, classifyErrorFeedback_ne_accepted err]

end LeanPoo.Evolution
