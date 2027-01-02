import LeanPoo.Business.Projection
import LeanPoo.Quint.Ir
import LeanPoo.Quint.Itf

/-!
  Agent-Driven Dynamic JSON-POO Business Verification Strategy Engine
  (`LeanPoo.Business.Strategy`).

  Separates two orthogonal concerns that static solver flags conflate:
  1. **Proof TCB (Lean 4 Kernel)**: remains 100% Zero-SMT (`0 sorryAx`,
     `0 native_decide`). Soundness of every `BusinessSpec` / `Metatheory` proof
     never depends on Z3.
  2. **Adversarial Refutation & Model-Checking Backends (`sim` / `tlc` / `apalache`)**:
     dynamically configured per case by AI agents or engineers through composable
     JSON-POO prototypes (`LeanPoo.Quint.Policy` + `LeanPoo.Verification.JsonProtoIO`),
     using C3 diamond inheritance (`extends`) and C4 non-bypassable contracts
     (`$sealed`, `$min`, `$max`, `$appendOnly`).

  An agent can dynamically enable `apalache` (Z3 symbolic BMC) for narrow
  nonlinear arithmetic or overflow corner cases, enable `tlc` for bounded
  exhaustive Linux/financial state-machine races, or tune `simSamples`/`maxSteps`
  per module—while C4 contracts guarantee no overlay can silently weaken sealed
  safety floors below minimum budgets.
-/

namespace LeanPoo.Business

open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Verification

/-! ## 1. Built-In Composable JSON-POO Strategy Prototype Hierarchy -/

/-- Base JSON-POO `QuintSuitePolicy` defining four C3-composable business
verification strategies guarded by C4 `$sealed` and `$min` contracts:
- `business-fast-sim`: fast concrete Rust simulation (inner loop).
- `business-state-race` (`extends: "business-fast-sim"`): adds `tlc` BFS for
  multi-step TOCTOU / lifecycle / concurrency races.
- `business-symbolic-arith` (`extends: "business-fast-sim"`): dynamically
  enables `apalache` (Z3 symbolic BMC) for nonlinear arithmetic & narrow guards.
- `business-full-audit` (`extends: ["business-state-race", "business-symbolic-arith"]`):
  C3 diamond combining `sim` + `tlc` + `apalache` + mutants. -/
def baseBusinessStrategyJson : Lean.Json :=
  Lean.Json.mkObj
    [ ("defaultProfile", .str "business-fast-sim"),
      ("noisePolicy", .str "strict"),
      ("scanRoots", .arr #[]),
      ("profiles", Lean.Json.mkObj
        [ ("business-fast-sim", Lean.Json.mkObj
            [ ("$sealed", .arr #[.str "includeTest", .str "includeSim"]),
              ("$min", Lean.Json.mkObj
                [ ("simSamples", Lean.Json.num 100),
                  ("simSteps", Lean.Json.num 4),
                  ("maxSteps", Lean.Json.num 4) ]),
              ("includeTest", .bool true),
              ("includeSim", .bool true),
              ("includeTlc", .bool false),
              ("includeApalache", .bool false),
              ("includeMutants", .bool true),
              ("simSamples", Lean.Json.num 2000),
              ("simSteps", Lean.Json.num 25),
              ("mutantSimSamples", Lean.Json.num 500),
              ("mutantSimSteps", Lean.Json.num 20),
              ("maxSteps", Lean.Json.num 10),
              ("mutantBackend", .str "sim") ]),
          ("business-state-race", Lean.Json.mkObj
            [ ("extends", .str "business-fast-sim"),
              ("includeTlc", .bool true),
              ("maxSteps", Lean.Json.num 14),
              ("mutantBackend", .str "tlc") ]),
          ("business-symbolic-arith", Lean.Json.mkObj
            [ ("extends", .str "business-fast-sim"),
              ("includeApalache", .bool true),
              ("simSamples", Lean.Json.num 5000),
              ("maxSteps", Lean.Json.num 10),
              ("mutantBackend", .str "sim") ]),
          ("business-full-audit", Lean.Json.mkObj
            [ ("extends", .arr #[.str "business-state-race", .str "business-symbolic-arith"]),
              ("includeTlc", .bool true),
              ("includeApalache", .bool true),
              ("simSamples", Lean.Json.num 10000),
              ("simSteps", Lean.Json.num 40),
              ("maxSteps", Lean.Json.num 16),
              ("mutantBackend", .str "tlc") ]) ]),
      ("rules", .arr #[]) ]

/-- Materialize `baseBusinessStrategyJson` optionally layered with an Agent's
JSON-POO overlay patch (enforcing C3 linearization and C4 `$sealed`/`$min`/`$max`
contracts fail-closed). -/
def materializeBusinessStrategyJsonE (agentOverlay? : Option Lean.Json := none)
    (ctx : String := "business-strategy") : Except String QuintSuitePolicy := do
  let merged ←
    match agentOverlay? with
    | none => .ok baseBusinessStrategyJson
    | some ov => jsonCheckedMergeE baseBusinessStrategyJson ov ctx
  parseQuintSuitePolicyJsonE merged ctx

/-- String-input convenience wrapper for Agent JSON overlays (also suitable for
direct FFI / CLI JSON dispatch). -/
def materializeBusinessStrategyE (agentOverlayJson? : Option String := none)
    (ctx : String := "business-strategy") : Except String QuintSuitePolicy := do
  let ov? ←
    match agentOverlayJson? with
    | none => .ok none
    | some raw => some <$> Lean.Json.parse raw
  materializeBusinessStrategyJsonE ov? ctx

/-- Look up a named `QuintPolicyProfile` in a materialized `QuintSuitePolicy`. -/
def lookupStrategyProfile? (policy : QuintSuitePolicy) (name : String) :
    Option QuintPolicyProfile :=
  (policy.profiles.find? fun kv => kv.1 == name).map Prod.snd

/-! ## 2. IR-Feature-Driven Automatic Strategy Routing -/

/-- Select the optimal built-in JSON-POO strategy profile for a Quint module
from its official typed IR structural features (`QntIrFeatures`):
- Nonlinear arithmetic + nondeterministic state machine → `business-full-audit`
  (`sim` + `tlc` + `apalache`)
- Nonlinear arithmetic → `business-symbolic-arith` (`sim` + `apalache`)
- Bounded nondeterministic state machine (`varCount ≤ 20`) → `business-state-race`
  (`sim` + `tlc`)
- Otherwise → `business-fast-sim` (`sim`). -/
def recommendProfileForIr (feat : QntIrFeatures) : String :=
  if feat.hasNonlinearArith && feat.hasNondet then
    "business-full-audit"
  else if feat.hasNonlinearArith then
    "business-symbolic-arith"
  else if feat.hasNondet && feat.varCount ≤ 20 then
    "business-state-race"
  else
    "business-fast-sim"

/-- Synthesize a concrete JSON-POO Agent overlay selecting the IR-recommended
profile for `feat`, optionally enabling extra domain-specific `rules`. -/
def buildIrAdaptiveOverlay (feat : QntIrFeatures)
    (extraRuleOverrides : List (String × Lean.Json) := []) : Lean.Json :=
  let prof := recommendProfileForIr feat
  let ruleObj := Lean.Json.mkObj
    ([("name", .str s!"ir-adaptive-{feat.moduleName}"),
      ("match", .str feat.moduleName),
      ("profile", .str prof)] ++ extraRuleOverrides)
  Lean.Json.mkObj
    [ ("defaultProfile", .str prof),
      ("rules", .arr #[ruleObj]) ]

/-- Materialize an IR-adaptive strategy, optionally layered with a further
Agent JSON overlay (e.g. toggling `includeApalache`, dialing `maxSteps`, or
overriding `simSamples` on demand). -/
def materializeIrAdaptiveStrategyE (feat : QntIrFeatures)
    (agentOverlay? : Option Lean.Json := none) : Except String QuintSuitePolicy := do
  let autoOv := buildIrAdaptiveOverlay feat
  let baseWithAuto ← jsonCheckedMergeE baseBusinessStrategyJson autoOv "ir-auto-strategy"
  let finalDoc ←
    match agentOverlay? with
    | none => .ok baseWithAuto
    | some ov => jsonCheckedMergeE baseWithAuto ov "agent-strategy-overlay"
  parseQuintSuitePolicyJsonE finalDoc "business-ir-adaptive-strategy"

/-! ## 3. Kernel-Proved Strategy Routing Guarantees (`0 sorryAx`) -/

/-- Any module containing nonlinear arithmetic (`imul`/`idiv`/`imod`) is ALWAYS
routed to a profile that enables symbolic BMC (`apalache`). -/
theorem recommendProfileForIr_nonlinear_uses_symbolic (feat : QntIrFeatures)
    (hNonlin : feat.hasNonlinearArith = true) :
    recommendProfileForIr feat = "business-full-audit" ∨
      recommendProfileForIr feat = "business-symbolic-arith" := by
  unfold recommendProfileForIr
  rw [hNonlin]
  cases feat.hasNondet <;> simp

/-- Any bounded nondeterministic state machine (`hasNondet = true`, `varCount ≤ 20`)
is ALWAYS routed to a profile that enables explicit-state BFS (`tlc`). -/
theorem recommendProfileForIr_state_race_uses_tlc (feat : QntIrFeatures)
    (hNondet : feat.hasNondet = true) (hBound : feat.varCount ≤ 20) :
    recommendProfileForIr feat = "business-full-audit" ∨
      recommendProfileForIr feat = "business-state-race" := by
  unfold recommendProfileForIr
  rw [hNondet]
  cases feat.hasNonlinearArith <;> simp [hBound]

end LeanPoo.Business
