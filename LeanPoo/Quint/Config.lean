/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Lightweight Quint Multi-Backend Configuration Model (`LeanPoo.Quint.Config`).

  Defines `VerificationBackend` and `OrchestratorConfig` (with `Lean.Data.Json`
  serialization) without pulling in the Quint IR, runner, or bridge modules so
  lightweight contracts (such as `LeanPoo.Challenge.Contract`) stay small and
  fast to import.
-/

import Lean.Data.Json

namespace LeanPoo.Quint.Orchestrator

open Lean (Json)

/-- Supported verification backends in unified multi-backend orchestration. -/
inductive VerificationBackend where
  | zeroCliTs
  | zeroCliRust
  | tlc
  | apalache
  deriving DecidableEq, Repr, Inhabited

def VerificationBackend.asString : VerificationBackend → String
  | .zeroCliTs   => "zero-cli-ts"
  | .zeroCliRust => "zero-cli-rust"
  | .tlc         => "tlc"
  | .apalache    => "apalache"

def VerificationBackend.ofString? : String → Option VerificationBackend
  | "zero-cli-ts"   => some .zeroCliTs
  | "zero-cli-rust" => some .zeroCliRust
  | "tlc"           => some .tlc
  | "apalache"      => some .apalache
  | _               => none

def VerificationBackend.isZeroCli : VerificationBackend → Bool
  | .zeroCliTs | .zeroCliRust => true
  | .tlc | .apalache => false

instance : Lean.ToJson VerificationBackend where
  toJson b := .str b.asString

instance : Lean.FromJson VerificationBackend where
  fromJson? j := do
    let s : String ← Lean.fromJson? j
    match VerificationBackend.ofString? s with
    | some b => .ok b
    | none => .error s!"unknown VerificationBackend '{s}'"

/-- Dynamic JSON-configurable orchestration policy (zero hardcoded domain rules). -/
structure OrchestratorConfig where
  enableZeroCli : Bool := true
  preferRustFuzz : Bool := false
  enableTlcEscalation : Bool := false
  enableApalacheEscalation : Bool := false
  forceSmtOnNonlinear : Bool := false
  stopOnFirstViolation : Bool := true
  maxSamples : Nat := 300
  maxSteps : Nat := 14
  seed : Nat := 42
  tlcTimeoutSec : Nat := 60
  apalacheMaxSteps : Nat := 10
  apalacheServerEndpoint : Option String := none
  useApalacheServerPool : Bool := true
  deriving DecidableEq, Repr

instance : Lean.ToJson OrchestratorConfig where
  toJson c :=
    Json.mkObj
      [ ("enableZeroCli", Lean.toJson c.enableZeroCli),
        ("preferRustFuzz", Lean.toJson c.preferRustFuzz),
        ("enableTlcEscalation", Lean.toJson c.enableTlcEscalation),
        ("enableApalacheEscalation", Lean.toJson c.enableApalacheEscalation),
        ("forceSmtOnNonlinear", Lean.toJson c.forceSmtOnNonlinear),
        ("stopOnFirstViolation", Lean.toJson c.stopOnFirstViolation),
        ("maxSamples", Lean.toJson c.maxSamples),
        ("maxSteps", Lean.toJson c.maxSteps),
        ("seed", Lean.toJson c.seed),
        ("tlcTimeoutSec", Lean.toJson c.tlcTimeoutSec),
        ("apalacheMaxSteps", Lean.toJson c.apalacheMaxSteps),
        ("apalacheServerEndpoint", match c.apalacheServerEndpoint with
          | some ep => .str ep
          | none => .null),
        ("useApalacheServerPool", Lean.toJson c.useApalacheServerPool) ]

instance : Lean.FromJson OrchestratorConfig where
  fromJson? j := do
    let d : OrchestratorConfig := {}
    let ep? : Option String :=
      match j.getObjVal? "apalacheServerEndpoint" with
      | .ok (.str s) => if s.isEmpty then none else some s
      | _ => none
    pure
      { enableZeroCli := (j.getObjValAs? Bool "enableZeroCli").toOption.getD d.enableZeroCli
        preferRustFuzz := (j.getObjValAs? Bool "preferRustFuzz").toOption.getD d.preferRustFuzz
        enableTlcEscalation := (j.getObjValAs? Bool "enableTlcEscalation").toOption.getD d.enableTlcEscalation
        enableApalacheEscalation := (j.getObjValAs? Bool "enableApalacheEscalation").toOption.getD d.enableApalacheEscalation
        forceSmtOnNonlinear := (j.getObjValAs? Bool "forceSmtOnNonlinear").toOption.getD d.forceSmtOnNonlinear
        stopOnFirstViolation := (j.getObjValAs? Bool "stopOnFirstViolation").toOption.getD d.stopOnFirstViolation
        maxSamples := (j.getObjValAs? Nat "maxSamples").toOption.getD d.maxSamples
        maxSteps := (j.getObjValAs? Nat "maxSteps").toOption.getD d.maxSteps
        seed := (j.getObjValAs? Nat "seed").toOption.getD d.seed
        tlcTimeoutSec := (j.getObjValAs? Nat "tlcTimeoutSec").toOption.getD d.tlcTimeoutSec
        apalacheMaxSteps := (j.getObjValAs? Nat "apalacheMaxSteps").toOption.getD d.apalacheMaxSteps
        apalacheServerEndpoint := ep?
        useApalacheServerPool := (j.getObjValAs? Bool "useApalacheServerPool").toOption.getD d.useApalacheServerPool }

end LeanPoo.Quint.Orchestrator
