import LeanPoo.Business.Strategy
import LeanPoo.Quint.Emit

/-!
  Tests for Official Quint JSON IR Parsing, Static Frame-Aware Effect Auditing,
  ITF Counterexample Trace Parsing, and Agent-Driven Dynamic JSON-POO Business
  Verification Strategies (`Tests/QuintIrAndStrategy.lean`).

  Zero dependency on `Examples/`: verifies all new core abstractions strictly
  inside the Lean 4 kernel (`0 sorryAx`, `0 native_decide`).
-/

namespace LeanPoo.Tests.QuintIrAndStrategy

open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Itf
open LeanPoo.Business
open LeanPoo.Verification

/-! ## 1. Official Quint 0.33 Typecheck JSON IR Fixture & Static Effect Audit -/

/-- Realistic Quint 0.33 `quint typecheck --out` JSON IR fixture containing:
- `badWrite`: mutates `bal` (`bal' = bal - amt`) and frames `auth' = auth`
  WITHOUT reading `auth` in any guard (classic unchecked sensitive write!);
- `safeWrite`: checks `auth` in guard AND mutates `bal` (`bal' = bal - amt`),
  plus frames `auth' = auth`;
- `tenantA_step`: erroneously mutates `tenantB_bal` (cross-boundary leak!);
- `invNonNeg`: safety invariant reading `bal` only. -/
def sampleQuintIrJson : String :=
  "{
    \"stage\": \"typechecking\",
    \"errors\": [],
    \"warnings\": [],
    \"modules\": [{
      \"id\": 1,
      \"name\": \"clearing_audit\",
      \"declarations\": [
        { \"id\": 2, \"kind\": \"var\", \"name\": \"bal\", \"typeAnnotation\": { \"kind\": \"int\" } },
        { \"id\": 3, \"kind\": \"var\", \"name\": \"auth\", \"typeAnnotation\": { \"kind\": \"bool\" } },
        { \"id\": 4, \"kind\": \"var\", \"name\": \"tenantB_bal\", \"typeAnnotation\": { \"kind\": \"int\" } },
        {
          \"id\": 10, \"kind\": \"def\", \"name\": \"badWrite\", \"qualifier\": \"action\",
          \"expr\": {
            \"id\": 11, \"kind\": \"lambda\", \"qualifier\": \"action\",
            \"params\": [{ \"id\": 12, \"name\": \"amt\" }],
            \"expr\": {
              \"id\": 13, \"kind\": \"app\", \"opcode\": \"actionAll\",
              \"args\": [
                { \"id\": 14, \"kind\": \"app\", \"opcode\": \"igt\",
                  \"args\": [{ \"id\": 15, \"kind\": \"name\", \"name\": \"amt\" }, { \"id\": 16, \"kind\": \"int\", \"value\": 0 }] },
                { \"id\": 17, \"kind\": \"app\", \"opcode\": \"assign\",
                  \"args\": [
                    { \"id\": 18, \"kind\": \"name\", \"name\": \"bal\" },
                    { \"id\": 19, \"kind\": \"app\", \"opcode\": \"isub\",
                      \"args\": [{ \"id\": 20, \"kind\": \"name\", \"name\": \"bal\" }, { \"id\": 21, \"kind\": \"name\", \"name\": \"amt\" }] }
                  ] },
                { \"id\": 22, \"kind\": \"app\", \"opcode\": \"assign\",
                  \"args\": [{ \"id\": 23, \"kind\": \"name\", \"name\": \"auth\" }, { \"id\": 24, \"kind\": \"name\", \"name\": \"auth\" }] },
                { \"id\": 25, \"kind\": \"app\", \"opcode\": \"assign\",
                  \"args\": [{ \"id\": 26, \"kind\": \"name\", \"name\": \"tenantB_bal\" }, { \"id\": 27, \"kind\": \"name\", \"name\": \"tenantB_bal\" }] }
              ]
            }
          }
        },
        {
          \"id\": 30, \"kind\": \"def\", \"name\": \"safeWrite\", \"qualifier\": \"action\",
          \"expr\": {
            \"id\": 31, \"kind\": \"lambda\", \"qualifier\": \"action\",
            \"params\": [{ \"id\": 32, \"name\": \"amt\" }],
            \"expr\": {
              \"id\": 33, \"kind\": \"app\", \"opcode\": \"actionAll\",
              \"args\": [
                { \"id\": 34, \"kind\": \"name\", \"name\": \"auth\" },
                { \"id\": 35, \"kind\": \"app\", \"opcode\": \"assign\",
                  \"args\": [
                    { \"id\": 36, \"kind\": \"name\", \"name\": \"bal\" },
                    { \"id\": 37, \"kind\": \"app\", \"opcode\": \"idiv\",
                      \"args\": [
                        { \"id\": 38, \"kind\": \"app\", \"opcode\": \"imul\",
                          \"args\": [{ \"id\": 39, \"kind\": \"name\", \"name\": \"bal\" }, { \"id\": 40, \"kind\": \"name\", \"name\": \"amt\" }] },
                        { \"id\": 41, \"kind\": \"int\", \"value\": 100 }
                      ] }
                  ] },
                { \"id\": 42, \"kind\": \"app\", \"opcode\": \"assign\",
                  \"args\": [{ \"id\": 43, \"kind\": \"name\", \"name\": \"auth\" }, { \"id\": 44, \"kind\": \"name\", \"name\": \"auth\" }] }
              ]
            }
          }
        },
        {
          \"id\": 50, \"kind\": \"def\", \"name\": \"tenantA_step\", \"qualifier\": \"action\",
          \"expr\": {
            \"id\": 51, \"kind\": \"app\", \"opcode\": \"actionAll\",
            \"args\": [
              { \"id\": 52, \"kind\": \"app\", \"opcode\": \"assign\",
                \"args\": [{ \"id\": 53, \"kind\": \"name\", \"name\": \"tenantB_bal\" }, { \"id\": 54, \"kind\": \"int\", \"value\": 0 }] }
            ]
          }
        },
        {
          \"id\": 60, \"kind\": \"def\", \"name\": \"invNonNeg\", \"qualifier\": \"val\",
          \"expr\": {
            \"id\": 61, \"kind\": \"app\", \"opcode\": \"ige\",
            \"args\": [{ \"id\": 62, \"kind\": \"name\", \"name\": \"bal\" }, { \"id\": 63, \"kind\": \"int\", \"value\": 0 }]
          }
        }
      ]
    }],
    \"effects\": {
      \"60\": {
        \"effect\": {
          \"kind\": \"concrete\",
          \"components\": [{ \"kind\": \"read\", \"entity\": { \"kind\": \"concrete\", \"stateVariables\": [{ \"name\": \"bal\", \"reference\": 2 }] } }]
        }
      }
    }
  }"

def sampleAuditPolicy : IrAuditPolicy :=
  { sensitiveGuards := [("bal", ["auth"])]
    boundaryRules := [("tenantA_", ["tenantB_bal"])]
    requireInvariantCoverage := true }

-- Frame-aware IR audit catches ALL THREE distinct static business-logic issues:
-- 1. `badWrite` mutates `bal` without reading `auth` (ignores identity frame `auth' = auth`!)
-- 2. `safeWrite` is CLEAN (reads `auth` in guard!)
-- 3. `tenantA_step` violates cross-tenant boundary by mutating `tenantB_bal`
-- 4. `tenantB_bal` is mutated by domain actions yet read by zero invariants!
#guard match parseQuintIrE sampleQuintIrJson with
  | .ok doc =>
      match doc.modules.head? with
      | some m =>
          let findings := auditIrModule sampleAuditPolicy m
          findings.contains (.uncheckedSensitiveMutation "badWrite" "bal" ["auth"]) &&
          !(findings.any fun f => match f with | .uncheckedSensitiveMutation "safeWrite" _ _ => true | _ => false) &&
          findings.contains (.crossBoundaryMutation "tenantA_step" "tenantB_bal") &&
          findings.contains (.uncoveredMutation "tenantB_bal")
      | none => false
  | .error _ => false

-- IR feature extraction detects nonlinear arithmetic (`imul`/`idiv`) and routes
-- directly to `business-symbolic-arith` (dynamically enabling `apalache`!).
#guard match parseQuintIrE sampleQuintIrJson with
  | .ok doc =>
      match doc.modules.head? with
      | some m =>
          let feat := extractIrFeatures m
          feat.hasNonlinearArith == true &&
          recommendProfileForIr feat == "business-symbolic-arith" &&
          match materializeIrAdaptiveStrategyE feat none with
          | .ok pol =>
              pol.defaultProfile == "business-symbolic-arith" &&
              match lookupStrategyProfile? pol "business-symbolic-arith" with
              | some prof => prof.includeApalache == true && prof.includeSim == true
              | none => false
          | .error _ => false
      | none => false
  | .error _ => false

/-! ## 2. Agent-Driven Dynamic JSON-POO Strategy Overlays + C4 Safety Rails -/

-- Base strategy materializes all 4 C3 prototypes cleanly (including diamond `business-full-audit`).
#guard match materializeBusinessStrategyE none with
  | .ok pol =>
      match lookupStrategyProfile? pol "business-fast-sim",
            lookupStrategyProfile? pol "business-state-race",
            lookupStrategyProfile? pol "business-symbolic-arith",
            lookupStrategyProfile? pol "business-full-audit" with
      | some pFast, some pRace, some pSym, some pFull =>
          !pFast.includeTlc && !pFast.includeApalache &&
          pRace.includeTlc && !pRace.includeApalache &&
          !pSym.includeTlc && pSym.includeApalache &&
          pFull.includeTlc && pFull.includeApalache && pFull.simSamples == 10000
      | _, _, _, _ => false
  | .error _ => false

-- Agent dynamically creates a custom overlay extending `business-state-race` AND turning ON
-- `apalache` with custom `maxSteps = 20` and `simSamples = 15000` -> ACCEPTED!
def agentEscalateOverlay : String :=
  "{
    \"defaultProfile\": \"agent-custom-audit\",
    \"profiles\": {
      \"agent-custom-audit\": {
        \"extends\": \"business-state-race\",
        \"includeApalache\": true,
        \"maxSteps\": 20,
        \"simSamples\": 15000
      }
    }
  }"

#guard match materializeBusinessStrategyE (some agentEscalateOverlay) with
  | .ok pol =>
      pol.defaultProfile == "agent-custom-audit" &&
      match lookupStrategyProfile? pol "agent-custom-audit" with
      | some prof => prof.includeTlc == true && prof.includeApalache == true &&
                     prof.maxSteps == 20 && prof.simSamples == 15000
      | none => false
  | .error _ => false

-- Agent attempts to bypass C4 `$sealed` (`includeSim: false`) -> FAIL-CLOSED REJECTED!
def agentBypassSealedOverlay : String :=
  "{ \"profiles\": { \"business-fast-sim\": { \"includeSim\": false } } }"

#guard match materializeBusinessStrategyE (some agentBypassSealedOverlay) with
  | .error _ => true
  | .ok _ => false

-- Agent attempts to violate C4 `$min` (`simSamples: 5 < 100`) -> FAIL-CLOSED REJECTED!
def agentBelowMinOverlay : String :=
  "{ \"profiles\": { \"business-fast-sim\": { \"simSamples\": 5 } } }"

#guard match materializeBusinessStrategyE (some agentBelowMinOverlay) with
  | .error _ => true
  | .ok _ => false

/-! ## 3. ITF Counterexample Trace Parsing, State Diffs & Wire Round-Trip -/

def sampleItfJson : String :=
  "{
    \"#meta\": { \"format\": \"ITF\", \"status\": \"violation\", \"source\": \"probe.qnt\" },
    \"vars\": [\"auth\", \"bal\", \"caps\"],
    \"states\": [
      { \"#meta\": { \"index\": 0 }, \"auth\": false, \"bal\": { \"#bigint\": \"10\" }, \"caps\": { \"#set\": [\"read\"] } },
      { \"#meta\": { \"index\": 1 }, \"auth\": false, \"bal\": { \"#bigint\": \"-5\" }, \"caps\": { \"#set\": [\"read\"] } }
    ]
  }"

#guard match parseItfTraceE sampleItfJson with
  | .ok tr =>
      tr.isViolation == true &&
      tr.states.length == 2 &&
      (tr.finalState?.bind fun s => s.getInt? "bal") == some (-5) &&
      let diffs := tr.stateDiffs
      diffs.length == 1 &&
      (diffs.head?.map fun d => d.changedVars.map Prod.fst) == some ["bal"] &&
      (CounterexampleWitness.fromJson? (tr.toCounterexampleWitness "invNonNeg" "apalache").toJson).isSome
  | .error _ => false

/-! ## 4. Kernel Axiom Audit (`0 sorryAx`, `0 native_decide`) -/

#print axioms trueMutatedVars_ignores_identity_frame
#print axioms guardReadVars_ignores_identity_frame
#print axioms trueMutatedVars_detects_app_assign
#print axioms ItfTrace.stateDiffs_length
#print axioms recommendProfileForIr_nonlinear_uses_symbolic
#print axioms recommendProfileForIr_state_race_uses_tlc

end LeanPoo.Tests.QuintIrAndStrategy
