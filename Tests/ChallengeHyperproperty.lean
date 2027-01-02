/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Kernel Verification & Axiom Hygiene Suite for 2-Safety Relational
  Hyperproperties (`LeanPoo.Challenge.Hyperproperty` & `"non-interference"`).

  Verifies three domain-agnostic hyperproperty refutation classes:
  1. Cross-tenant / secret-leakage non-interference (implicit control-flow leak).
  2. Temporal non-interference / look-ahead freedom over prefix-equivalent histories.
  3. Authority-preserving compositional taint non-interference.
  4. End-to-end JSON-POO `"prototypes+": ["non-interference"]` scheduling plus
     C4 `$sealed` anti-weakening rejection and `#print axioms` (`0 sorryAx`,
     `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Hyperproperty
import LeanPoo.Challenge.Extensions
import LeanPoo.Challenge.JsonSchedule

namespace Tests.ChallengeHyperproperty

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Challenge.Hyperproperty

/-! ## 1. Cross-Tenant / Implicit-Flow Secret Non-Interference -/

private structure TwoLevelState where
  pubVal : Nat
  secret : Nat
  deriving DecidableEq, Repr

private def lowEq (a b : TwoLevelState) : Bool := a.pubVal == b.pubVal
private def lowObs (s : TwoLevelState) : Nat := s.pubVal

private def buggyImplicitLeakStep (s : TwoLevelState) : TwoLevelState :=
  if s.secret == 0 then { s with pubVal := s.pubVal + 1 }
  else { s with pubVal := s.pubVal + 2 }

private def hardenedIsolatedStep (s : TwoLevelState) : TwoLevelState :=
  { s with pubVal := s.pubVal + 1 }

private def encTwoLevel (s : TwoLevelState) : Json :=
  Json.mkObj [("pubVal", Lean.toJson s.pubVal), ("secret", Lean.toJson s.secret)]

private def encNat (n : Nat) : Json := Lean.toJson n

private def secretPairs : List (TwoLevelState × TwoLevelState) :=
  [(⟨10, 0⟩, ⟨10, 7⟩), (⟨10, 1⟩, ⟨10, 2⟩)]

private def secretLeakWitness? : Option (NonInterferenceWitness TwoLevelState Nat) :=
  searchBreakage lowEq buggyImplicitLeakStep lowObs (· == ·) secretPairs

/-- **Kernel 2-Safety Disproof (`0 sorryAx`)**: implicit control-flow branching
on `secret` constructively disproves cross-tenant non-interference. -/
theorem secret_leak_nonInterference_disproved :
    ¬ (∀ s₁ s₂, lowEq s₁ s₂ = true →
        (lowObs (buggyImplicitLeakStep s₁) == lowObs (buggyImplicitLeakStep s₂)) = true) := by
  cases h : secretLeakWitness? with
  | some w =>
      exact verifyBreakage_disproves_nonInterference
        lowEq buggyImplicitLeakStep lowObs (· == ·) w
        (searchBreakage_sound lowEq buggyImplicitLeakStep lowObs (· == ·) secretPairs w h)
  | none =>
      have hSome : secretLeakWitness?.isSome = true := by decide
      rw [h] at hSome; cases hSome

#guard (searchBreakage lowEq hardenedIsolatedStep lowObs (· == ·) secretPairs).isNone == true

/-! ## 2. Temporal Non-Interference (Look-Ahead Freedom) -/

private structure EpochHistory where
  pastValue : Nat
  futureValue : Nat
  decision : Bool
  deriving DecidableEq, Repr

private def prefixEq (a b : EpochHistory) : Bool := a.pastValue == b.pastValue
private def decisionObs (h : EpochHistory) : Bool := h.decision

private def buggyLookAheadStep (h : EpochHistory) : EpochHistory :=
  { h with decision := decide (h.futureValue > h.pastValue) }

private def causalOnlyStep (h : EpochHistory) : EpochHistory :=
  { h with decision := decide (h.pastValue ≥ 100) }

private def historyPairs : List (EpochHistory × EpochHistory) :=
  [(⟨100, 120, false⟩, ⟨100, 80, false⟩)]

private def lookAheadWitness? : Option (NonInterferenceWitness EpochHistory Bool) :=
  searchBreakage prefixEq buggyLookAheadStep decisionObs (· == ·) historyPairs

/-- **Kernel Temporal Non-Interference Disproof (`0 sorryAx`)**: a decision
function inspecting `futureValue` breaks prefix-equivalence look-ahead freedom. -/
theorem temporal_lookahead_leak_disproved :
    ¬ (∀ h₁ h₂, prefixEq h₁ h₂ = true →
        (decisionObs (buggyLookAheadStep h₁) == decisionObs (buggyLookAheadStep h₂)) = true) := by
  cases h : lookAheadWitness? with
  | some w =>
      exact verifyBreakage_disproves_nonInterference
        prefixEq buggyLookAheadStep decisionObs (· == ·) w
        (searchBreakage_sound prefixEq buggyLookAheadStep decisionObs (· == ·) historyPairs w h)
  | none =>
      have hSome : lookAheadWitness?.isSome = true := by decide
      rw [h] at hSome; cases hSome

#guard (searchBreakage prefixEq causalOnlyStep decisionObs (· == ·) historyPairs).isNone == true

/-! ## 3. Authority-Preserving Compositional Taint Non-Interference -/

private structure AuthorityContext where
  grantedScope : Nat
  untrustedInput : Nat
  privilegedAction : Nat
  deriving DecidableEq, Repr

private def authorityEq (a b : AuthorityContext) : Bool := a.grantedScope == b.grantedScope
private def privilegedObs (c : AuthorityContext) : Nat := c.privilegedAction

private def buggyConfusedDeputyStep (c : AuthorityContext) : AuthorityContext :=
  { c with privilegedAction := c.grantedScope + c.untrustedInput }

private def isolatedAuthorityStep (c : AuthorityContext) : AuthorityContext :=
  { c with privilegedAction := c.grantedScope }

private def authorityPairs : List (AuthorityContext × AuthorityContext) :=
  [(⟨1, 0, 0⟩, ⟨1, 9, 0⟩)]

private def taintWitness? : Option (NonInterferenceWitness AuthorityContext Nat) :=
  searchBreakage authorityEq buggyConfusedDeputyStep privilegedObs (· == ·) authorityPairs

/-- **Kernel Authority Non-Interference Disproof (`0 sorryAx`)**: allowing
untrusted input to alter `privilegedAction` disproves authority isolation. -/
theorem compositional_taint_escalation_disproved :
    ¬ (∀ c₁ c₂, authorityEq c₁ c₂ = true →
        (privilegedObs (buggyConfusedDeputyStep c₁) == privilegedObs (buggyConfusedDeputyStep c₂)) = true) := by
  cases h : taintWitness? with
  | some w =>
      exact verifyBreakage_disproves_nonInterference
        authorityEq buggyConfusedDeputyStep privilegedObs (· == ·) w
        (searchBreakage_sound authorityEq buggyConfusedDeputyStep privilegedObs (· == ·) authorityPairs w h)
  | none =>
      have hSome : taintWitness?.isSome = true := by decide
      rw [h] at hSome; cases hSome

#guard (searchBreakage authorityEq isolatedAuthorityStep privilegedObs (· == ·) authorityPairs).isNone == true

/-! ## 4. Open JSON-POO `prototypes+: ["non-interference"]` & C4 Anti-Weakening -/

private def nonInterferenceOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "hyperproperty-non-interference-audit"),
      ("prototypes+", .arr #[.str "non-interference"]),
      ("tags+", .arr #[.str "hyperproperty-2-safety"]) ]

private def mkTarget (name : String) (probes : List NonInterferenceProbe) : Target :=
  { name := name
    positiveWitnesses := [("nominal-execution", true)]
    backwardProbes := [BackwardProbe.ofOptionSearch "clean-single-trace" (fun _ _ => none)]
    mutants := [{ name := "single-trace-mutant", mandatory := true, killed := true }]
    nonInterferenceProbes := probes }

private def buggyProbe : NonInterferenceProbe :=
  NonInterferenceProbe.ofStepPair "implicit-secret-leak"
    lowEq buggyImplicitLeakStep lowObs (· == ·) secretPairs encTwoLevel encNat

private def hardenedProbe : NonInterferenceProbe :=
  NonInterferenceProbe.ofStepPair "isolated-secret-step"
    lowEq hardenedIsolatedStep lowObs (· == ·) secretPairs encTwoLevel encNat

#guard match runJsonPrototypeChain defaultPipeline
    (mkTarget "buggy-secret-leak" [buggyProbe])
    [nonInterferenceOverlay] defaultScheduleRegistry with
  | .ok rep =>
      !rep.overallPassed &&
      rep.results.any (fun s => s.name == "non-interference" && !s.verdict.isPassed)
  | .error _ => false

#guard match runJsonPrototypeChain defaultPipeline
    (mkTarget "hardened-isolated" [hardenedProbe])
    [nonInterferenceOverlay] defaultScheduleRegistry with
  | .ok rep =>
      rep.overallPassed &&
      rep.results.any (fun s => s.name == "non-interference" && s.verdict.isPassed)
  | .error _ => false

#guard !(applyJsonPrototypeChain defaultPipeline
    [nonInterferenceOverlay, Json.mkObj [("requireMutantKill", .bool false)]]
    defaultScheduleRegistry).isOk

#print axioms verifyBreakage_disproves_nonInterference
#print axioms searchBreakage_sound
#print axioms nonInterferenceStage_rejects_leak
#print axioms secret_leak_nonInterference_disproved
#print axioms temporal_lookahead_leak_disproved
#print axioms compositional_taint_escalation_disproved

end Tests.ChallengeHyperproperty
