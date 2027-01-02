/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Universal Zero-CLI Persistent Quint Bridge (`LeanPoo.Quint.Bridge`).

  Eliminates per-spec `quint` CLI cold-boot overhead (~350-500ms Node+antlr4ts
  startup per call) for ALL `LeanPoo` verification domains (protocols, C3/C4
  caches, lock-order/concurrency models, Linux kernel state machines, and
  financial/business specs) with ZERO dependency on `LeanPoo.Business`.

  All NDJSON frames use native nested `Lean.Data.Json` (`Lean.Json`, `ToJson`,
  `FromJson`) — ZERO JSON-in-String double serialization!
-/

import Lean.Data.Json
import LeanPoo.Quint.Ir
import LeanPoo.Quint.Itf
import LeanPoo.Quint.Emit
import LeanPoo.Quint.Policy

namespace LeanPoo.Quint.Bridge

set_option genSizeOf false
set_option genInjectivity false

open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Itf
open LeanPoo.Verification

/-! ## 1. Pure Wire-Protocol Data Model (`Lean.Data.Json`) -/

/-- Simulation backend executed by the persistent Quint worker:
- `.ts`: pure in-memory TypeScript evaluator (~1-5ms per small/medium spec)
- `.rust`: Quint's native Rust `quint_evaluator` driven directly via JSON stdin
  (no `quint` CLI wrapper) for high-sample randomized fuzzing. -/
inductive BridgeSimBackend where
  | ts
  | rust
  deriving DecidableEq, Repr, Inhabited

def BridgeSimBackend.asString : BridgeSimBackend → String
  | .ts   => "ts"
  | .rust => "rust"

def BridgeSimBackend.ofString? : String → Option BridgeSimBackend
  | "ts"   => some .ts
  | "rust" => some .rust
  | _      => none

instance : Lean.ToJson BridgeSimBackend where
  toJson b := .str b.asString

instance : Lean.FromJson BridgeSimBackend where
  fromJson? j := do
    let s : String ← Lean.fromJson? j
    match BridgeSimBackend.ofString? s with
    | some b => .ok b
    | none => .error s!"unknown BridgeSimBackend '{s}'"

/-- Configuration for a persistent Zero-CLI Quint worker session. -/
structure QuintBridgeConfig where
  /-- Explicit JS runtime (`"bun"` or `"node"`); `none` auto-prefers `bun` then `node`. -/
  runtimeBin : Option String := none
  /-- Path to `ffi/quint_worker.mjs`. -/
  workerScript : System.FilePath := System.FilePath.mk "ffi/quint_worker.mjs"
  /-- Optional explicit `@informalsystems/quint` package root (`QUINT_PACKAGE_DIR`). -/
  quintPackageDir : Option String := none
  deriving Repr

/-- Simulation request sent over NDJSON to the persistent worker. -/
structure BridgeSimRequest where
  source : String
  sourceName : String := "mem.qnt"
  baseDir : String := "."
  main : String := ""
  init : String := "init"
  step : String := "step"
  invariant : String := "true"
  maxSamples : Nat := 100
  maxSteps : Nat := 10
  seed : Nat := 42
  backend : BridgeSimBackend := .ts
  deriving BEq, Repr

/-- Structured typecheck + IR extraction result decoded directly from `Lean.Json`. -/
structure BridgeTypecheckResult where
  modules : List String
  ir : Lean.Json
  doc : QntIrDocument
  elapsedMs : Float

/-- Structured simulation + ITF counterexample result decoded directly from `Lean.Json`. -/
structure BridgeSimResult where
  main : String
  backend : BridgeSimBackend
  status : String
  samples : Nat
  ir : Lean.Json
  doc : QntIrDocument
  itf? : Option Lean.Json
  trace? : Option ItfTrace
  elapsedMs : Float

/-- End-to-end closed-loop audit + simulation + witness report. -/
structure BridgeAuditReport where
  moduleName : String
  features : QntIrFeatures
  findings : List IrAuditFinding
  simStatus : String
  samples : Nat
  trace? : Option ItfTrace
  stepDiffs : List ItfStepDiff
  witness? : Option CounterexampleWitness
  elapsedMs : Float

/-! ## 2. Native `Lean.Data.Json` Frame Encoders & Single-Pass Decoders -/

private def optPkgField (cfg : QuintBridgeConfig) : List (String × Lean.Json) :=
  match cfg.quintPackageDir with
  | some d => [("quintPackageDir", .str d)]
  | none => []

def encodePingRequest (id : Nat) (cfg : QuintBridgeConfig := {}) : Lean.Json :=
  Lean.Json.mkObj ([("id", Lean.toJson id), ("op", .str "ping")] ++ optPkgField cfg)

def encodeShutdownRequest (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("id", Lean.toJson id), ("op", .str "shutdown")]

def encodeTypecheckRequest (id : Nat) (source sourceName baseDir : String)
    (cfg : QuintBridgeConfig := {}) : Lean.Json :=
  Lean.Json.mkObj
    ([ ("id", Lean.toJson id),
       ("op", .str "typecheck"),
       ("source", .str source),
       ("sourceName", .str sourceName),
       ("baseDir", .str baseDir) ] ++ optPkgField cfg)

def encodeSimulateRequest (id : Nat) (req : BridgeSimRequest)
    (cfg : QuintBridgeConfig := {}) : Lean.Json :=
  Lean.Json.mkObj
    ([ ("id", Lean.toJson id),
       ("op", .str "simulate"),
       ("source", .str req.source),
       ("sourceName", .str req.sourceName),
       ("baseDir", .str req.baseDir),
       ("main", .str req.main),
       ("init", .str req.init),
       ("step", .str req.step),
       ("invariant", .str req.invariant),
       ("maxSamples", Lean.toJson req.maxSamples),
       ("maxSteps", Lean.toJson req.maxSteps),
       ("seed", Lean.toJson req.seed),
       ("backend", Lean.toJson req.backend) ] ++ optPkgField cfg)

private def formatWorkerErrors (j : Lean.Json) : String :=
  match j.getObjValAs? String "error" with
  | .ok msg => msg
  | .error _ =>
      match j.getObjValAs? (Array Lean.Json) "errors" with
      | .ok xs =>
          let msgs := xs.toList.map fun e =>
            let code := (e.getObjValAs? String "code").toOption.getD "QNT_ERR"
            let msg := (e.getObjValAs? String "message").toOption.getD e.compress
            s!"[{code}] {msg}"
          if msgs.isEmpty then "quint worker returned ok=false"
          else String.intercalate "; " msgs
      | .error _ => "quint worker returned ok=false"

private def getFloatD (j : Lean.Json) (field : String) : Float :=
  match j.getObjVal? field with
  | .ok (.num n) => n.toFloat
  | _ => 0.0

/-- Capabilities reported by the persistent Zero-CLI Quint worker. -/
structure BridgeCapabilities where
  runtime : String
  quintPackageDir : String
  rustEvaluatorAvailable : Bool := false
  rustEvaluatorVersion : String := "unknown"
  deriving BEq, Repr

instance : Lean.ToJson BridgeCapabilities where
  toJson c :=
    Lean.Json.mkObj
      [ ("runtime", .str c.runtime),
        ("quintPackageDir", .str c.quintPackageDir),
        ("rustEvaluatorAvailable", Lean.toJson c.rustEvaluatorAvailable),
        ("rustEvaluatorVersion", .str c.rustEvaluatorVersion) ]

/-- Decode a `Lean.Json` worker `ping` response into full `BridgeCapabilities`. -/
def decodeCapabilitiesResponseJsonE (j : Lean.Json) : Except String BridgeCapabilities := do
  match j.getObjValAs? Bool "ok" with
  | .ok true =>
      pure
        { runtime := (j.getObjValAs? String "runtime").toOption.getD "unknown"
          quintPackageDir := (j.getObjValAs? String "quintPackageDir").toOption.getD ""
          rustEvaluatorAvailable := (j.getObjValAs? Bool "rustEvaluatorAvailable").toOption.getD false
          rustEvaluatorVersion := (j.getObjValAs? String "rustEvaluatorVersion").toOption.getD "unknown" }
  | _ => .error (formatWorkerErrors j)

/-- Decode a `Lean.Json` worker `ping` response frame directly. -/
def decodePingResponseJsonE (j : Lean.Json) : Except String (String × String) := do
  let cap ← decodeCapabilitiesResponseJsonE j
  pure (cap.runtime, cap.quintPackageDir)

/-- Decode a `Lean.Json` worker `typecheck` response frame in a single pass
(native nested `ir` object -> `QntIrDocument`). -/
def decodeTypecheckResponseJsonE (j : Lean.Json) : Except String BridgeTypecheckResult := do
  match j.getObjValAs? Bool "ok" with
  | .ok true =>
      let ir ← j.getObjVal? "ir"
      let doc : QntIrDocument ← Lean.fromJson? ir
      let mods := (j.getObjValAs? (List String) "modules").toOption.getD []
      pure
        { modules := mods
          ir := ir
          doc := doc
          elapsedMs := getFloatD j "elapsedMs" }
  | _ => .error (formatWorkerErrors j)

/-- Decode a `Lean.Json` worker `simulate` response frame in a single pass
(native nested `ir` & `itf` objects -> `QntIrDocument` + `Option ItfTrace`). -/
def decodeSimulateResponseJsonE (j : Lean.Json) : Except String BridgeSimResult := do
  match j.getObjValAs? Bool "ok" with
  | .ok true =>
      let ir ← j.getObjVal? "ir"
      let doc : QntIrDocument ← Lean.fromJson? ir
      let (itf?, trace?) ←
        match j.getObjVal? "itf" with
        | .error _ | .ok .null => pure (none, none)
        | .ok itfVal =>
            let tr : ItfTrace ← Lean.fromJson? itfVal
            pure (some itfVal, some tr)
      let backend := (j.getObjValAs? BridgeSimBackend "backend").toOption.getD .ts
      pure
        { main := (j.getObjValAs? String "main").toOption.getD ""
          backend := backend
          status := (j.getObjValAs? String "status").toOption.getD "unknown"
          samples := (j.getObjValAs? Nat "samples").toOption.getD 0
          ir := ir
          doc := doc
          itf? := itf?
          trace? := trace?
          elapsedMs := getFloatD j "elapsedMs" }
  | _ => .error (formatWorkerErrors j)

/-! ## 3. Persistent Worker Process Lifecycle -/

/-- Live handle to a persistent Zero-CLI Quint NDJSON worker process. -/
structure QuintBridgeSession where
  cfg : QuintBridgeConfig
  runtimeBin : String
  child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .null }
  nextIdRef : IO.Ref Nat

private def cmdAvailable (bin : String) : IO Bool := do
  try
    let out ← IO.Process.output { cmd := "which", args := #[bin] }
    pure (out.exitCode == 0)
  catch _ => pure false

/-- Auto-detect the fastest installed JS runtime (`bun` preferred over `node`). -/
def detectJsRuntime (cfg : QuintBridgeConfig) : IO (Except String String) := do
  match cfg.runtimeBin with
  | some bin => pure (.ok bin)
  | none =>
      if ← cmdAvailable "bun" then
        pure (.ok "bun")
      else if ← cmdAvailable "node" then
        pure (.ok "node")
      else
        pure (.error "QuintBridge: neither `bun` nor `node` was found on PATH")

private def sendRpcJson (s : QuintBridgeSession) (payload : Lean.Json) :
    IO (Except String Lean.Json) := do
  try
    s.child.stdin.putStr s!"{payload.compress}\n"
    s.child.stdin.flush
    let line ← s.child.stdout.getLine
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      pure (.error "QuintBridge: worker closed stdout unexpectedly")
    else
      pure (Lean.Json.parse trimmed)
  catch err =>
    pure (.error s!"QuintBridge I/O error: {err}")

private def allocReqId (s : QuintBridgeSession) : IO Nat :=
  s.nextIdRef.modifyGet fun n => (n, n + 1)

private def defaultWorkerCandidates (configured : System.FilePath)
    (envOverride : Option String) : List System.FilePath :=
  let envList := match envOverride with
    | some p => if p.isEmpty then [] else [System.FilePath.mk p]
    | none => []
  [configured] ++ envList ++
    [ System.FilePath.mk ".lake/packages/LeanPoo/ffi/quint_worker.mjs",
      System.FilePath.mk "../ffi/quint_worker.mjs",
      System.FilePath.mk "../../ffi/quint_worker.mjs" ]

/-- Locate `ffi/quint_worker.mjs` from explicit config, `LEANPOO_QUINT_WORKER`,
or standard Lake package dependency paths. -/
def resolveWorkerScript (cfg : QuintBridgeConfig) : IO (Except String System.FilePath) := do
  let envOverride ← IO.getEnv "LEANPOO_QUINT_WORKER"
  let candidates := defaultWorkerCandidates cfg.workerScript envOverride
  for c in candidates do
    if ← c.pathExists then
      return .ok c
  return .error s!"QuintBridge: worker script not found (checked {candidates.map System.FilePath.toString})"

/-- Spawn a persistent Zero-CLI Quint worker session. -/
def QuintBridgeSession.start (cfg : QuintBridgeConfig := {}) :
    IO (Except String QuintBridgeSession) := do
  match ← resolveWorkerScript cfg with
  | .error e => return .error e
  | .ok scriptPath =>
      match ← detectJsRuntime cfg with
      | .error e => return .error e
      | .ok bin =>
          try
            let args :=
              if bin == "bun" then #["--no-install", scriptPath.toString]
              else #[scriptPath.toString]
            let child ← IO.Process.spawn
              { cmd := bin
                args := args
                stdin := .piped
                stdout := .piped
                stderr := .null }
            let ref ← IO.mkRef 1
            pure (.ok { cfg := { cfg with workerScript := scriptPath }, runtimeBin := bin, child := child, nextIdRef := ref })
          catch err =>
            pure (.error s!"QuintBridge: failed to spawn '{bin} {scriptPath}': {err}")

/-- Gracefully stop the persistent worker and reap its OS process. -/
def QuintBridgeSession.close (s : QuintBridgeSession) : IO Unit := do
  try
    let id ← allocReqId s
    let _ ← sendRpcJson s (encodeShutdownRequest id)
  catch _ => pure ()
  try
    let _ ← s.child.wait
  catch _ =>
    try s.child.kill catch _ => pure ()

/-- Bracketed session runner guaranteeing clean worker shutdown on normal exit
or exception. -/
def QuintBridgeSession.withSession {α : Type}
    (cfg : QuintBridgeConfig := {})
    (f : QuintBridgeSession → IO α) : IO (Except String α) := do
  match ← QuintBridgeSession.start cfg with
  | .error e => return .error e
  | .ok sess =>
      try
        let res ← f sess
        pure (.ok res)
      finally
        sess.close

/-- Warm up `@informalsystems/quint` and probe worker runtime & native Rust
evaluator availability without triggering network downloads. -/
def QuintBridgeSession.probeCapabilities (s : QuintBridgeSession) :
    IO (Except String BridgeCapabilities) := do
  let id ← allocReqId s
  match ← sendRpcJson s (encodePingRequest id s.cfg) with
  | .error e => pure (.error e)
  | .ok frame => pure (decodeCapabilitiesResponseJsonE frame)

/-- Warm up `@informalsystems/quint` in memory and verify worker readiness. -/
def QuintBridgeSession.ping (s : QuintBridgeSession) :
    IO (Except String (String × String)) := do
  match ← s.probeCapabilities with
  | .error e => pure (.error e)
  | .ok cap => pure (.ok (cap.runtime, cap.quintPackageDir))

/-- Typecheck & effect-check Quint source completely in memory (0 CLI spawns). -/
def QuintBridgeSession.typecheckSource (s : QuintBridgeSession)
    (source : String) (sourceName : String := "mem.qnt") (baseDir : String := ".") :
    IO (Except String BridgeTypecheckResult) := do
  let id ← allocReqId s
  let req := encodeTypecheckRequest id source sourceName baseDir s.cfg
  match ← sendRpcJson s req with
  | .error e => pure (.error e)
  | .ok frame => pure (decodeTypecheckResponseJsonE frame)

/-- Typecheck a `.qnt` file on disk via the persistent worker (0 CLI spawns). -/
def QuintBridgeSession.typecheckFile (s : QuintBridgeSession)
    (path : System.FilePath) : IO (Except String BridgeTypecheckResult) := do
  let src ← IO.FS.readFile path
  let baseDir := (path.parent.map System.FilePath.toString).getD "."
  let name := path.fileName.getD path.toString
  s.typecheckSource src name baseDir

/-- Parse, typecheck, and simulate a Quint spec via the persistent worker,
decoding both the official JSON IR and ITF trace directly into Lean values in
a single `Lean.Data.Json` pass. -/
def QuintBridgeSession.simulateSource (s : QuintBridgeSession)
    (req : BridgeSimRequest) : IO (Except String BridgeSimResult) := do
  let id ← allocReqId s
  let payload := encodeSimulateRequest id req s.cfg
  match ← sendRpcJson s payload with
  | .error e => pure (.error e)
  | .ok frame => pure (decodeSimulateResponseJsonE frame)

/-- Universal closed-loop verification on any `QntSpec` or raw `.qnt` source:
in-memory Quint parse/typecheck + Lean `extractIrFeatures` + Lean `auditIrModule`
+ in-memory Quint simulation + Lean `ItfTrace.stateDiffs` &
`leanpoo.counterexample.v1` witness synthesis. -/
def QuintBridgeSession.auditAndSimulate (s : QuintBridgeSession)
    (policy : IrAuditPolicy) (req : BridgeSimRequest) :
    IO (Except String BridgeAuditReport) := do
  match ← s.simulateSource req with
  | .error e => return .error e
  | .ok sim =>
      let modOpt :=
        if sim.main.isEmpty then sim.doc.modules.head?
        else sim.doc.modules.find? fun m => m.name == sim.main
      match modOpt with
      | none => return .error s!"QuintBridge: module '{sim.main}' not found in IR"
      | some m =>
          let feat := extractIrFeatures m
          let findings := auditIrModule policy m
          let diffs := (sim.trace?.map ItfTrace.stateDiffs).getD []
          let witness? := sim.trace?.map fun tr =>
            tr.toCounterexampleWitness req.invariant s!"quint-{sim.backend.asString}-bridge"
          pure (.ok
            { moduleName := m.name
              features := feat
              findings := findings
              simStatus := sim.status
              samples := sim.samples
              trace? := sim.trace?
              stepDiffs := diffs
              witness? := witness?
              elapsedMs := sim.elapsedMs })

/-- Convenience helper: emit any `LeanPoo.Quint.QntSpec` directly into the
persistent bridge without writing a temporary `.qnt` file. -/
def QuintBridgeSession.auditAndSimulateSpec (s : QuintBridgeSession)
    (spec : QntSpec) (policy : IrAuditPolicy := {})
    (invariant : String := "true")
    (maxSamples : Nat := 100) (maxSteps : Nat := 10)
    (backend : BridgeSimBackend := .ts) :
    IO (Except String BridgeAuditReport) :=
  s.auditAndSimulate policy
    { source := spec.emitModule
      sourceName := s!"{spec.moduleName}.qnt"
      main := spec.moduleName
      init := "init"
      step := "step"
      invariant := invariant
      maxSamples := maxSamples
      maxSteps := maxSteps
      backend := backend }

/-- Convenience helper: load an authoritative `.qnt` file from disk and run
full Zero-CLI IR audit + simulation + ITF witness synthesis. -/
def QuintBridgeSession.auditAndSimulateFile (s : QuintBridgeSession)
    (path : System.FilePath) (main : String)
    (policy : IrAuditPolicy := {})
    (init : String := "init") (step : String := "step")
    (invariant : String := "true")
    (maxSamples : Nat := 200) (maxSteps : Nat := 12)
    (seed : Nat := 42)
    (backend : BridgeSimBackend := .ts) :
    IO (Except String BridgeAuditReport) := do
  let src ← IO.FS.readFile path
  let baseDir := (path.parent.map System.FilePath.toString).getD "."
  let name := path.fileName.getD path.toString
  s.auditAndSimulate policy
    { source := src
      sourceName := name
      baseDir := baseDir
      main := main
      init := init
      step := step
      invariant := invariant
      maxSamples := maxSamples
      maxSteps := maxSteps
      seed := seed
      backend := backend }

instance : Lean.ToJson BridgeAuditReport where
  toJson r :=
    Lean.Json.mkObj
      [ ("moduleName", .str r.moduleName),
        ("features", Lean.toJson r.features),
        ("findingCount", Lean.toJson r.findings.length),
        ("findings", Lean.toJson r.findings),
        ("simStatus", .str r.simStatus),
        ("samples", Lean.toJson r.samples),
        ("stepDiffCount", Lean.toJson r.stepDiffs.length),
        ("stepDiffs", Lean.toJson r.stepDiffs),
        ("hasWitness", Lean.toJson r.witness?.isSome),
        ("elapsedMs", Lean.toJson r.elapsedMs) ]

/-! ## 4. Kernel-Proved Wire-Protocol Soundness Theorems (`0 sorryAx`) -/

/-- `BridgeSimBackend` string codec roundtrips exactly for every backend. -/
theorem bridgeSimBackend_roundtrip (b : BridgeSimBackend) :
    BridgeSimBackend.ofString? b.asString = some b := by
  cases b <;> rfl

/-- `BridgeSimBackend` `ToJson` / `FromJson` roundtrips exactly for every backend. -/
theorem bridgeSimBackend_json_roundtrip (b : BridgeSimBackend) :
    (Lean.fromJson? (Lean.toJson b) : Except String BridgeSimBackend) = .ok b := by
  cases b <;> rfl

/-- Unknown backend strings are rejected fail-closed. -/
theorem bridgeSimBackend_rejects_unknown :
    BridgeSimBackend.ofString? "invalid" = none := rfl

end LeanPoo.Quint.Bridge
