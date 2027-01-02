/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Modular C11/JSON FFI Exports for Deterministic Trajectory Replay &
  Digest-Bound Evolution Checkpoints (`LeanPoo.FFI.EvolutionCheckpointExports`).

  Kept separate from `LeanPoo.FFI.EvolutionExports` so every FFI module stays
  compact and modular while exposing:
  - `leanpoo_ffi_evolution_verify_trajectory_replay` (20th evolution C11 symbol)
  - `leanpoo_ffi_evolution_checkpoint` (21st evolution C11 symbol: `"create"`,
    `"verify"`, and `"replay"` actions over `"leanpoo.evolution-checkpoint.v1"`).
-/

import LeanPoo.Evolution.Checkpoint

namespace LeanPoo.FFI

open Lean (Json)
open LeanPoo.Evolution

private def cpFfiErrJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def cpFfiOkJson (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

private def cpReqFieldE (obj : Json) (field ctx : String) : Except String Json :=
  match obj.getObjVal? field with
  | .ok v => .ok v
  | .error _ => .error s!"{ctx}: missing required field '{field}'"

private def cpReqStrE (obj : Json) (field ctx : String) : Except String String := do
  let v ← cpReqFieldE obj field ctx
  match v.getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"{ctx}: field '{field}' must be a string"

private def cpOptStrE (obj : Json) (field ctx fallback : String) : Except String String :=
  match obj.getObjVal? field with
  | .error _ => .ok fallback
  | .ok .null => .ok fallback
  | .ok v =>
      match v.getStr? with
      | .ok s => .ok s
      | .error _ => .error s!"{ctx}: field '{field}' must be a string"

private def decodeTrajectoryProposalsE (j : Json) (ctx : String) :
    Except String (List ReasoningProposal) :=
  match j.getArr? with
  | .error _ => .error s!"{ctx}: field 'proposals' must be an array"
  | .ok arr =>
      arr.toList.mapM fun p => decodeReasoningProposalE p s!"{ctx}.proposal"

/-- Deterministically replay a recorded proposal trajectory from `(graph,
registry)` under strict `.atomic` semantics, failing closed if any step is
rejected. -/
@[export leanpoo_ffi_evolution_verify_trajectory_replay_json]
def evolutionVerifyTrajectoryReplayJson (req : Json) : Json :=
  let parsed : Except String (BatchOutcome × EvolutionGraph × PrototypeRegistry) := do
    let graphJson ← cpReqFieldE req "graph" "evolution.verify_trajectory_replay"
    let regJson ← cpReqFieldE req "registry" "evolution.verify_trajectory_replay"
    let sessionId ← cpReqStrE req "sessionId" "evolution.verify_trajectory_replay"
    let propsJson ← cpReqFieldE req "proposals" "evolution.verify_trajectory_replay"
    let ctx ← cpOptStrE req "context" "evolution.verify_trajectory_replay" "trajectory-replay"
    let g ← decodeEvolutionGraphE graphJson "evolution.verify_trajectory_replay.graph"
    let reg ← decodePrototypeRegistryE regJson "evolution.verify_trajectory_replay.registry"
    let props ← decodeTrajectoryProposalsE propsJson "evolution.verify_trajectory_replay"
    verifyTrajectoryReplayE g reg sessionId props ctx
  match parsed with
  | .error e => cpFfiErrJson e
  | .ok (outcome, gFinal, regFinal) =>
      cpFfiOkJson
        [ ("committed", .bool outcome.committed),
          ("appliedCount", .num outcome.appliedCount),
          ("rejectedCount", .num outcome.rejectedCount),
          ("outcome", outcome.toJson),
          ("graph", gFinal.toJson),
          ("registry", regFinal.toJson) ]

/-- Open checkpoint entrypoint supporting three pure actions:
- `"create"`: certify `(graph, registry)` and emit `"leanpoo.evolution-checkpoint.v1"`.
- `"verify"`: recompute certificate & canonical 128-bit digest from `checkpoint`.
- `"replay"`: verify source `checkpoint`, replay `proposals` atomically, and emit
  a certified successor `checkpoint` bound to the same immutable `kernelDigest`. -/
@[export leanpoo_ffi_evolution_checkpoint_json]
def evolutionCheckpointJson (req : Json) : Json :=
  let parsed : Except String (List (String × Json)) := do
    let action ← cpReqStrE req "action" "evolution.checkpoint"
    let ctx ← cpOptStrE req "context" "evolution.checkpoint" "evolution-checkpoint"
    match action with
    | "create" =>
        let checkpointId ← cpReqStrE req "checkpointId" "evolution.checkpoint.create"
        let sessionId ← cpReqStrE req "sessionId" "evolution.checkpoint.create"
        let graphJson ← cpReqFieldE req "graph" "evolution.checkpoint.create"
        let regJson ← cpReqFieldE req "registry" "evolution.checkpoint.create"
        let g ← decodeEvolutionGraphE graphJson "evolution.checkpoint.create.graph"
        let reg ← decodePrototypeRegistryE regJson "evolution.checkpoint.create.registry"
        let cp ← createCheckpointE checkpointId sessionId g reg ctx
        pure
          [ ("action", .str "create"),
            ("checkpointDigest", .str cp.checkpointDigest),
            ("kernelDigest", .str cp.kernelDigest),
            ("checkpoint", cp.toJson) ]
    | "verify" =>
        let cpJson ← cpReqFieldE req "checkpoint" "evolution.checkpoint.verify"
        let cp ← decodeEvolutionCheckpointE cpJson "evolution.checkpoint.verify.checkpoint"
        let cert ← verifyCheckpointE cp ctx
        pure
          [ ("action", .str "verify"),
            ("valid", .bool true),
            ("checkpointDigest", .str cp.checkpointDigest),
            ("kernelDigest", .str cert.kernelDigest),
            ("certificate", cert.toJson) ]
    | "replay" =>
        let cpJson ← cpReqFieldE req "checkpoint" "evolution.checkpoint.replay"
        let nextId ← cpReqStrE req "nextCheckpointId" "evolution.checkpoint.replay"
        let nextSess ← cpReqStrE req "nextSessionId" "evolution.checkpoint.replay"
        let propsJson ← cpReqFieldE req "proposals" "evolution.checkpoint.replay"
        let cp ← decodeEvolutionCheckpointE cpJson "evolution.checkpoint.replay.checkpoint"
        let props ← decodeTrajectoryProposalsE propsJson "evolution.checkpoint.replay"
        let (outcome, cpNext) ← replayFromCheckpointE cp nextId nextSess props ctx
        pure
          [ ("action", .str "replay"),
            ("committed", .bool outcome.committed),
            ("appliedCount", .num outcome.appliedCount),
            ("checkpointDigest", .str cpNext.checkpointDigest),
            ("kernelDigest", .str cpNext.kernelDigest),
            ("outcome", outcome.toJson),
            ("checkpoint", cpNext.toJson) ]
    | other =>
        .error s!"evolution.checkpoint: unsupported action '{other}' (expected 'create', 'verify', or 'replay')"
  match parsed with
  | .error e => cpFfiErrJson e
  | .ok fields => cpFfiOkJson fields

/-! ## UTF-8 Boundary Adapters for C11 String-ABI Callers -/

@[export leanpoo_ffi_evolution_verify_trajectory_replay]
def exportEvolutionVerifyTrajectoryReplay (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (cpFfiErrJson e).compress
  | .ok req => (evolutionVerifyTrajectoryReplayJson req).compress

@[export leanpoo_ffi_evolution_checkpoint]
def exportEvolutionCheckpoint (reqJson : String) : String :=
  match Json.parse reqJson with
  | .error e => (cpFfiErrJson e).compress
  | .ok req => (evolutionCheckpointJson req).compress

end LeanPoo.FFI
