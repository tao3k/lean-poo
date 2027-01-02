/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Digest-Bound Evolution Checkpoints & Cross-Session Replay Certification
  (`LeanPoo.Evolution.Checkpoint`).

  Open, stateless, model-agnostic checkpointing algebra for external AI agentic
  laboratories, inference engines (e.g., KONT), and synthetic trajectory
  pipelines (e.g., AMRR). External runtimes own storage, rollout scheduling,
  and halting policies; this module provides strictly the formal verification
  and digest-bound provenance boundary:

  1. **Canonical 128-bit Checkpoint Digest (`checkpointPayloadDigest`)**:
     Keyless, deterministic dual-lane 64-bit FNV-1a hex digest over the
     canonical JSON serialization of `(checkpointId, sessionId, graph,
     registry, certificate)` so any offline verifier can detect forged
     reasoning memory or tampered state with zero shared secrets.
  2. **Portable Checkpoint Envelope (`EvolutionCheckpoint`,
     `"leanpoo.evolution-checkpoint.v1"`)**:
     Bundles `graph`, `registry`, `certificate`, `kernelDigest`, and
     `checkpointDigest` with lossless JSON encoding/decoding
     (`EvolutionCheckpoint.toJson`, `decodeEvolutionCheckpointE`).
  3. **Fail-Closed Creation, Verification & Cross-Session Replay**:
     - `createCheckpointE`: certifies `(g, reg)` via `extractLineageCertificateE`
       and binds the canonical digest.
     - `verifyCheckpointE`: rejects mismatched schema, empty identifiers,
       uncertified graphs, kernel-digest drift, forged certificates, or
       tampered checkpoint digests.
     - `replayFromCheckpointE`: chains `verifyCheckpointE`, deterministic
       atomic `verifyTrajectoryReplayE`, and successor `createCheckpointE`
       while enforcing kernel-digest continuity.
  4. **Constructive Lean 4 Kernel Theorems** (`0 sorryAx`, `0 native_decide`,
     `0 Lean.ofReduceBool`):
     - `createCheckpointE_sound`
     - `createCheckpointE_verifies`
     - `verifyCheckpointE_rejects_wrong_schema`
     - `verifyCheckpointE_rejects_tampered_digest`
     - `verifyCheckpointE_rejects_uncertified_graph`
     - `replayFromCheckpointE_refines_and_certifies`
-/

import LeanPoo.Evolution.Transaction

namespace LeanPoo.Evolution

open Lean (Json)

/-! ## 1. Schema Identifier & Deterministic 128-bit Digest -/

def evolutionCheckpointSchema : String := "leanpoo.evolution-checkpoint.v1"

private def checkpointFnv64 (seed prime : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * prime) seed

private def checkpointHexDigit (n : UInt64) : Char :=
  let d := (n &&& 0xf).toNat
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def checkpointHex64 (x : UInt64) : String :=
  let rec go (i : Nat) (acc : List Char) : String :=
    match i with
    | 0 => String.ofList acc
    | k + 1 =>
        let shift := UInt64.ofNat (k * 4)
        go k (acc ++ [checkpointHexDigit (x >>> shift)])
  go 16 []

/-- Keyless deterministic 128-bit hex digest over an arbitrary UTF-8 string. -/
def checkpointDigest128 (s : String) : String :=
  let h1 := checkpointFnv64 14695981039346656037 1099511628211 s
  let h2 := checkpointFnv64 11400714819323198485 6364136223846793005
    (s ++ "\x00" ++ toString s.length)
  checkpointHex64 h1 ++ checkpointHex64 h2

/-- Canonical payload digest binding `(checkpointId, sessionId, graph, registry,
certificate)` to a single tamper-evident 128-bit hex string. -/
def checkpointPayloadDigest
    (checkpointId sessionId : String)
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (cert : LineageCertificate) : String :=
  let canonical := Json.mkObj
    [ ("schema", .str evolutionCheckpointSchema),
      ("checkpointId", .str checkpointId),
      ("sessionId", .str sessionId),
      ("kernelDigest", .str cert.kernelDigest),
      ("graph", g.toJson),
      ("registry", reg.toJson),
      ("certificate", cert.toJson) ]
  checkpointDigest128 canonical.compress

/-! ## 2. Portable Evolution Checkpoint & JSON Codec -/

/-- Self-contained, offline-verifiable checkpoint of a kernel-certified
`(EvolutionGraph, PrototypeRegistry)` state. -/
structure EvolutionCheckpoint where
  schema : String := evolutionCheckpointSchema
  checkpointId : String
  sessionId : String
  kernelDigest : String
  graph : EvolutionGraph
  registry : PrototypeRegistry
  certificate : LineageCertificate
  checkpointDigest : String

namespace EvolutionCheckpoint

def toJson (cp : EvolutionCheckpoint) : Json :=
  Json.mkObj
    [ ("schema", .str cp.schema),
      ("checkpointId", .str cp.checkpointId),
      ("sessionId", .str cp.sessionId),
      ("kernelDigest", .str cp.kernelDigest),
      ("graph", cp.graph.toJson),
      ("registry", cp.registry.toJson),
      ("certificate", cp.certificate.toJson),
      ("checkpointDigest", .str cp.checkpointDigest) ]

end EvolutionCheckpoint

private def reqCpFieldE (obj : Json) (field ctx : String) : Except String Json :=
  match obj.getObjVal? field with
  | .ok v => .ok v
  | .error _ => .error s!"{ctx}: missing required field '{field}'"

private def reqCpStrE (obj : Json) (field ctx : String) : Except String String := do
  let v ← reqCpFieldE obj field ctx
  match v.getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"{ctx}: field '{field}' must be a string"

private def reqCpNatE (obj : Json) (field ctx : String) : Except String Nat := do
  let v ← reqCpFieldE obj field ctx
  match v.getNat? with
  | .ok n => .ok n
  | .error _ => .error s!"{ctx}: field '{field}' must be a non-negative integer"

private def reqCpBoolE (obj : Json) (field ctx : String) : Except String Bool := do
  let v ← reqCpFieldE obj field ctx
  match v.getBool? with
  | .ok b => .ok b
  | .error _ => .error s!"{ctx}: field '{field}' must be a boolean"

private def reqCpStrListE (obj : Json) (field ctx : String) : Except String (List String) := do
  let v ← reqCpFieldE obj field ctx
  match v.getArr? with
  | .error _ => .error s!"{ctx}: field '{field}' must be an array of strings"
  | .ok arr =>
      arr.toList.mapM fun elem =>
        match elem.getStr? with
        | .ok s => .ok s
        | .error _ => .error s!"{ctx}: field '{field}' entries must be strings"

/-- Decode a `LineageCertificate` from JSON. -/
def decodeLineageCertificateE (j : Json)
    (ctx : String := "lineage-certificate") : Except String LineageCertificate := do
  let schema ← reqCpStrE j "schema" ctx
  let rootId ← reqCpStrE j "rootId" ctx
  let kernelDigest ← reqCpStrE j "kernelDigest" ctx
  let nodeCount ← reqCpNatE j "nodeCount" ctx
  let edgeCount ← reqCpNatE j "edgeCount" ctx
  let allEdgesCertified ← reqCpBoolE j "allEdgesCertified" ctx
  let paretoFrontierIds ← reqCpStrListE j "paretoFrontierIds" ctx
  let registrySummary ← reqCpFieldE j "registrySummary" ctx
  pure
    { schema := schema
      rootId := rootId
      kernelDigest := kernelDigest
      nodeCount := nodeCount
      edgeCount := edgeCount
      allEdgesCertified := allEdgesCertified
      paretoFrontierIds := paretoFrontierIds
      registrySummary := registrySummary }

/-- Decode an `EvolutionCheckpoint` from JSON (`"leanpoo.evolution-checkpoint.v1"`). -/
def decodeEvolutionCheckpointE (j : Json)
    (ctx : String := "evolution-checkpoint") : Except String EvolutionCheckpoint := do
  let schema ← reqCpStrE j "schema" ctx
  let checkpointId ← reqCpStrE j "checkpointId" ctx
  let sessionId ← reqCpStrE j "sessionId" ctx
  let kernelDigest ← reqCpStrE j "kernelDigest" ctx
  let graphJson ← reqCpFieldE j "graph" ctx
  let regJson ← reqCpFieldE j "registry" ctx
  let certJson ← reqCpFieldE j "certificate" ctx
  let checkpointDigest ← reqCpStrE j "checkpointDigest" ctx
  let graph ← decodeEvolutionGraphE graphJson s!"{ctx}.graph"
  let registry ← decodePrototypeRegistryE regJson s!"{ctx}.registry"
  let certificate ← decodeLineageCertificateE certJson s!"{ctx}.certificate"
  pure
    { schema := schema
      checkpointId := checkpointId
      sessionId := sessionId
      kernelDigest := kernelDigest
      graph := graph
      registry := registry
      certificate := certificate
      checkpointDigest := checkpointDigest }

/-! ## 3. Checkpoint Creation, Integrity Verification & Cross-Session Replay -/

/-- Create a tamper-evident `EvolutionCheckpoint` from `(g, reg)`.
Fails closed if `checkpointId` or `sessionId` is empty or if
`extractLineageCertificateE g reg ctx` rejects `(g, reg)`. -/
def createCheckpointE
    (checkpointId sessionId : String)
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (ctx : String := "evolution-checkpoint") : Except String EvolutionCheckpoint :=
  if checkpointId.isEmpty then
    .error s!"{ctx}: checkpointId must be non-empty"
  else if sessionId.isEmpty then
    .error s!"{ctx}: sessionId must be non-empty"
  else
    match extractLineageCertificateE g reg ctx with
    | .error e => .error e
    | .ok cert =>
        let digest := checkpointPayloadDigest checkpointId sessionId g reg cert
        .ok
          { schema := evolutionCheckpointSchema
            checkpointId := checkpointId
            sessionId := sessionId
            kernelDigest := cert.kernelDigest
            graph := g
            registry := reg
            certificate := cert
            checkpointDigest := digest }

/-- Independently verify an `EvolutionCheckpoint` without any shared secret key.
Recomputes the kernel `LineageCertificate` and canonical 128-bit digest directly
from `(cp.graph, cp.registry)` and fails closed on any schema, identifier,
certificate, kernel-digest, or payload-digest mismatch. -/
def verifyCheckpointE (cp : EvolutionCheckpoint)
    (ctx : String := "evolution-checkpoint-verify") : Except String LineageCertificate :=
  if cp.schema != evolutionCheckpointSchema then
    .error s!"{ctx}: unsupported checkpoint schema '{cp.schema}' (expected '{evolutionCheckpointSchema}')"
  else if cp.checkpointId.isEmpty || cp.sessionId.isEmpty then
    .error s!"{ctx}: checkpointId and sessionId must be non-empty"
  else
    match extractLineageCertificateE cp.graph cp.registry ctx with
    | .error e => .error e
    | .ok recomputed =>
        if recomputed.kernelDigest != cp.kernelDigest then
          .error s!"{ctx}: checkpoint kernelDigest '{cp.kernelDigest}' does not match recomputed '{recomputed.kernelDigest}'"
        else if recomputed.toJson.compress != cp.certificate.toJson.compress then
          .error s!"{ctx}: embedded LineageCertificate diverges from recomputed kernel certificate"
        else
          let expectedDigest :=
            checkpointPayloadDigest cp.checkpointId cp.sessionId cp.graph cp.registry recomputed
          if cp.checkpointDigest != expectedDigest then
            .error s!"{ctx}: checkpointDigest mismatch (tampered or stale checkpoint)"
          else
            .ok recomputed

/-- Deterministically replay a recorded proposal trajectory starting from a
verified `EvolutionCheckpoint`, returning the atomic `BatchOutcome` and a
freshly certified successor `EvolutionCheckpoint` anchored to the exact same
immutable `kernelDigest`. -/
def replayFromCheckpointE
    (cp : EvolutionCheckpoint)
    (nextCheckpointId nextSessionId : String)
    (trajectory : List ReasoningProposal)
    (ctx : String := "evolution-checkpoint-replay") :
    Except String (BatchOutcome × EvolutionCheckpoint) :=
  match verifyCheckpointE cp s!"{ctx}.verify-source" with
  | .error e => .error e
  | .ok _ =>
      match verifyTrajectoryReplayE cp.graph cp.registry nextSessionId trajectory s!"{ctx}.replay" with
      | .error e => .error e
      | .ok (outcome, gFinal, regFinal) =>
          match createCheckpointE nextCheckpointId nextSessionId gFinal regFinal s!"{ctx}.successor" with
          | .error e => .error e
          | .ok cpNext =>
              if cpNext.kernelDigest != cp.kernelDigest then
                .error s!"{ctx}: successor kernelDigest '{cpNext.kernelDigest}' drifted from source '{cp.kernelDigest}'"
              else
                .ok (outcome, cpNext)

/-! ## 4. Constructive Lean 4 Kernel Soundness Theorems -/

/-- **Checkpoint Creation Soundness**: every checkpoint admitted by
`createCheckpointE` carries the canonical schema, has an edge-certified graph,
and binds every node in `cp.graph.nodes` to `cp.kernelDigest`. -/
theorem createCheckpointE_sound
    (checkpointId sessionId : String)
    (g : EvolutionGraph) (reg : PrototypeRegistry) (ctx : String)
    (cp : EvolutionCheckpoint)
    (hOk : createCheckpointE checkpointId sessionId g reg ctx = .ok cp) :
    cp.schema = evolutionCheckpointSchema ∧
    cp.graph = g ∧
    cp.registry = reg ∧
    cp.graph.allEdgesCertified = true ∧
    cp.certificate.allEdgesCertified = true ∧
    ∀ n, n ∈ cp.graph.nodes → n.kernelDigest = cp.kernelDigest := by
  unfold createCheckpointE at hOk
  cases hId : checkpointId.isEmpty with
  | true => simp [hId] at hOk
  | false =>
      cases hSess : sessionId.isEmpty with
      | true => simp [hId, hSess] at hOk
      | false =>
          simp only [hId, hSess, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hCert : extractLineageCertificateE g reg ctx with
          | error _ => rw [hCert] at hOk; cases hOk
          | ok cert =>
              rw [hCert] at hOk
              cases hOk
              have hS := extractLineageCertificateE_sound g reg ctx cert hCert
              exact ⟨rfl, rfl, rfl, hS.2.2.1, hS.1, hS.2.2.2⟩

/-- **Lossless Verification Roundtrip**: any checkpoint created by
`createCheckpointE` unconditionally passes `verifyCheckpointE` and reproduces
its exact `LineageCertificate`. -/
theorem createCheckpointE_verifies
    (checkpointId sessionId : String)
    (g : EvolutionGraph) (reg : PrototypeRegistry) (ctx ctx' : String)
    (cp : EvolutionCheckpoint)
    (hOk : createCheckpointE checkpointId sessionId g reg ctx = .ok cp) :
    verifyCheckpointE cp ctx' = .ok cp.certificate := by
  unfold createCheckpointE at hOk
  cases hId : checkpointId.isEmpty with
  | true => simp [hId] at hOk
  | false =>
      cases hSess : sessionId.isEmpty with
      | true => simp [hId, hSess] at hOk
      | false =>
          simp only [hId, hSess, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hCert : extractLineageCertificateE g reg ctx with
          | error _ => rw [hCert] at hOk; cases hOk
          | ok cert =>
              rw [hCert] at hOk
              cases hOk
              have hRecomp : extractLineageCertificateE g reg ctx' = .ok cert := by
                unfold extractLineageCertificateE at hCert ⊢
                cases hR : g.findNode? g.rootId with
                | none => rw [hR] at hCert; cases hCert
                | some root =>
                    rw [hR] at hCert
                    dsimp only at hCert ⊢
                    cases hC : g.allEdgesCertified with
                    | false => simp [hC] at hCert
                    | true =>
                        simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCert ⊢
                        cases hAll : g.nodes.all (fun n => n.kernelDigest == root.kernelDigest) with
                        | false => simp [hAll] at hCert
                        | true =>
                            simp only [hAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCert ⊢
                            exact hCert
              unfold verifyCheckpointE
              simp [hId, hSess, hRecomp]

/-- **Schema Fail-Closed Theorem**: `verifyCheckpointE` rejects any checkpoint
with a non-canonical schema string. -/
theorem verifyCheckpointE_rejects_wrong_schema
    (cp : EvolutionCheckpoint) (ctx : String)
    (hBad : cp.schema != evolutionCheckpointSchema) :
    (verifyCheckpointE cp ctx).isOk = false := by
  unfold verifyCheckpointE
  simp [hBad, Except.isOk, Except.toBool]

/-- **Tampered-Digest Fail-Closed Theorem**: if `cp.checkpointDigest` diverges
from the recomputed canonical digest over `(cp.checkpointId, cp.sessionId,
cp.graph, cp.registry, recomputed)`, `verifyCheckpointE` unconditionally fails. -/
theorem verifyCheckpointE_rejects_tampered_digest
    (cp : EvolutionCheckpoint) (ctx : String) (recomputed : LineageCertificate)
    (hCert : extractLineageCertificateE cp.graph cp.registry ctx = .ok recomputed)
    (hTampered : cp.checkpointDigest !=
      checkpointPayloadDigest cp.checkpointId cp.sessionId cp.graph cp.registry recomputed) :
    (verifyCheckpointE cp ctx).isOk = false := by
  unfold verifyCheckpointE
  cases hSch : (cp.schema != evolutionCheckpointSchema) with
  | true => simp [Except.isOk, Except.toBool]
  | false =>
      cases hId : (cp.checkpointId.isEmpty || cp.sessionId.isEmpty) with
      | true => simp [Except.isOk, Except.toBool]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hCert]
          cases hK : (recomputed.kernelDigest != cp.kernelDigest) with
          | true => simp [Except.isOk, Except.toBool]
          | false =>
              cases hJ : (recomputed.toJson.compress != cp.certificate.toJson.compress) with
              | true => simp [Except.isOk, Except.toBool]
              | false => simp [hTampered, Except.isOk, Except.toBool]

/-- **Uncertified-Graph Fail-Closed Theorem**: `verifyCheckpointE` never admits
a checkpoint whose graph contains uncertified edges. -/
theorem verifyCheckpointE_rejects_uncertified_graph
    (cp : EvolutionCheckpoint) (ctx : String)
    (hUncert : cp.graph.allEdgesCertified = false) :
    (verifyCheckpointE cp ctx).isOk = false := by
  unfold verifyCheckpointE
  cases hSch : (cp.schema != evolutionCheckpointSchema) with
  | true => simp [Except.isOk, Except.toBool]
  | false =>
      cases hId : (cp.checkpointId.isEmpty || cp.sessionId.isEmpty) with
      | true => simp [Except.isOk, Except.toBool]
      | false =>
          have hFail := extractLineageCertificateE_rejects_uncertified cp.graph cp.registry ctx hUncert
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hExt : extractLineageCertificateE cp.graph cp.registry ctx with
          | error _ => rfl
          | ok _ => rw [hExt] at hFail; cases hFail

/-- **Cross-Session Replay Refinement & Certification Theorem**: whenever
`replayFromCheckpointE` succeeds, the replay committed atomically, the
successor registry provably refines `cp.registry`, the immutable `kernelDigest`
is preserved identically, `cpNext.graph.allEdgesCertified = true`, and every
node in `cpNext.graph.nodes` shares `cp.kernelDigest`. -/
theorem replayFromCheckpointE_refines_and_certifies
    (cp : EvolutionCheckpoint)
    (nextCheckpointId nextSessionId : String)
    (trajectory : List ReasoningProposal) (ctx : String)
    (out : BatchOutcome) (cpNext : EvolutionCheckpoint)
    (hOk : replayFromCheckpointE cp nextCheckpointId nextSessionId trajectory ctx = .ok (out, cpNext)) :
    out.committed = true ∧
    registryRefines cp.registry cpNext.registry = true ∧
    cpNext.kernelDigest = cp.kernelDigest ∧
    cpNext.graph.allEdgesCertified = true ∧
    ∀ n, n ∈ cpNext.graph.nodes → n.kernelDigest = cp.kernelDigest := by
  unfold replayFromCheckpointE at hOk
  cases hV : verifyCheckpointE cp s!"{ctx}.verify-source" with
  | error _ => rw [hV] at hOk; cases hOk
  | ok _ =>
      rw [hV] at hOk
      dsimp only at hOk
      cases hRep : verifyTrajectoryReplayE cp.graph cp.registry nextSessionId trajectory s!"{ctx}.replay" with
      | error _ => rw [hRep] at hOk; cases hOk
      | ok triple =>
          rcases triple with ⟨out0, gFinal, regFinal⟩
          rw [hRep] at hOk
          dsimp only at hOk
          cases hCp : createCheckpointE nextCheckpointId nextSessionId gFinal regFinal s!"{ctx}.successor" with
          | error _ => rw [hCp] at hOk; cases hOk
          | ok cp1 =>
              rw [hCp] at hOk
              dsimp only at hOk
              cases hK : (cp1.kernelDigest != cp.kernelDigest) with
              | true =>
                  simp only [hK, ↓reduceIte] at hOk
                  cases hOk
              | false =>
                  simp only [hK, Bool.false_eq_true, ↓reduceIte] at hOk
                  cases hOk
                  have hRepSound :=
                    verifyTrajectoryReplayE_refines_registry cp.graph cp.registry nextSessionId
                      trajectory s!"{ctx}.replay" out gFinal regFinal hRep
                  have hCpSound :=
                    createCheckpointE_sound nextCheckpointId nextSessionId gFinal regFinal
                      s!"{ctx}.successor" cpNext hCp
                  have hKEq : cpNext.kernelDigest = cp.kernelDigest := by
                    cases hBeq : (cpNext.kernelDigest == cp.kernelDigest) with
                    | true => exact eq_of_beq hBeq
                    | false => simp [bne, hBeq] at hK
                  refine ⟨hRepSound.1, ?_, hKEq, hCpSound.2.2.2.1, ?_⟩
                  · rw [hCpSound.2.2.1]
                    exact hRepSound.2
                  · intro n hMem
                    have hn := hCpSound.2.2.2.2.2 n hMem
                    exact hn.trans hKEq

end LeanPoo.Evolution
