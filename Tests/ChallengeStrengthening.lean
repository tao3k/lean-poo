/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verification & Metatheory Audit Suite for Counterexample-Guided Specification
  Strengthening (`LeanPoo.Challenge.Strengthening`) and Constructive Oracles
  (`LeanPoo.Challenge.Oracle`).

  Exercises:
  1. Monotonic CEGIS specification strengthening (`Strengthening.runLoop`):
     starts from an under-constrained base spec that misses a second fault
     mutant, rejects a vacuous over-broad proposal (`isAttack := fun _ => true`)
     in round 0, and certifies a strict non-vacuous `ThreatGoal` strengthening
     in round 1 while preserving all previously killed mutants.
  2. Hybrid backward-search oracle (`Oracle.fromBackwardSearch` +
     `Oracle.fromBackwardSearch_sound`): constructively synthesizes a 3-step
     attack trace from a finite mutant transition function and passes
     `verifyAttackTrace` inside the Lean kernel.
  3. Zero-trust external ITF replay (`Oracle.verifyItf` +
     `Oracle.verifyItf_disproves_safety`): decodes a Quint/TLC ITF trace into a
     kernel-checked safety refutation without trusting any external checker.
  4. Full `#print axioms` audit (`0 sorryAx`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Strengthening
import LeanPoo.Challenge.Oracle

namespace Tests.ChallengeStrengthening

open LeanPoo.Challenge
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint.Itf

/-! ## 1. Finite State Fixture With Two Distinct Fault Mutants -/

private structure GateState where
  verified : Bool
  frozen : Bool
  replayHit : Bool
  freezeBypassed : Bool
  deriving DecidableEq, Repr

private inductive GateAction where
  | verify
  | freeze
  | execSafe
  | buggyReplay
  | buggyFreezeBypass
  deriving DecidableEq, Repr

private def allGateStates : List GateState :=
  let bs := [false, true]
  bs.flatMap fun v =>
    bs.flatMap fun f =>
      bs.flatMap fun r =>
        bs.map fun b => ⟨v, f, r, b⟩

private def gateInit (s : GateState) : Bool :=
  !s.verified && !s.frozen && !s.replayHit && !s.freezeBypassed

private def initGate : GateState := ⟨false, false, false, false⟩

private def safeGateStep (s : GateState) : List (GateAction × GateState) :=
  [ (.verify, { s with verified := true }),
    (.freeze, { s with frozen := true }) ] ++
  (if s.verified && !s.frozen then [(.execSafe, s)] else [])

private def replayMutantStep (s : GateState) : List (GateAction × GateState) :=
  safeGateStep s ++
  (if s.verified then [(.buggyReplay, { s with replayHit := true })] else [])

private def freezeMutantStep (s : GateState) : List (GateAction × GateState) :=
  safeGateStep s ++
  (if s.verified && s.frozen then [(.buggyFreezeBypass, { s with freezeBypassed := true })] else [])

private def safeGateSys : CheckedSystem GateState GateAction :=
  CheckedSystem.ofForwardStep "safe-gate" gateInit safeGateStep

private def replayMutant : CheckedSystem GateState GateAction :=
  CheckedSystem.ofForwardStep "replay-mutant" gateInit replayMutantStep

private def freezeMutant : CheckedSystem GateState GateAction :=
  CheckedSystem.ofForwardStep "freeze-bypass-mutant" gateInit freezeMutantStep

/-- Intentionally under-constrained base spec: catches `replayHit`, but omits
`freezeBypassed` so `freezeMutant` survives. -/
private def weakGateSpec : BusinessSpec GateState GateAction where
  name := "gate-weak-base-spec"
  protocol :=
    { inv := fun s => !s.replayHit && !s.freezeBypassed
      authorized := fun _ _ => True
      transition := fun s a s' => (a, s') ∈ safeGateStep s
      step_sound := by
        intro s a s' hInv _ hStep
        simp only [safeGateStep, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hStep
        rcases hStep with (h1 | h2) | h3
        · cases h1; exact hInv
        · cases h2; exact hInv
        · split at h3
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
            rcases h3 with ⟨_, rfl⟩
            exact hInv
          · cases h3 }
  threats :=
    [ { name := "replay-hit", isAttack := fun s => s.replayHit } ]

private def positiveGateTrace : AttackTrace GateState GateAction :=
  { initial := initGate
    steps :=
      [ (.verify, ⟨true, false, false, false⟩),
        (.execSafe, ⟨true, false, false, false⟩) ] }

private def replayAttackTrace : AttackTrace GateState GateAction :=
  { initial := initGate
    steps :=
      [ (.verify, ⟨true, false, false, false⟩),
        (.buggyReplay, ⟨true, false, true, false⟩) ] }

private def freezeAttackTrace : AttackTrace GateState GateAction :=
  { initial := initGate
    steps :=
      [ (.verify, ⟨true, false, false, false⟩),
        (.freeze, ⟨true, true, false, false⟩),
        (.buggyFreezeBypass, ⟨true, true, false, true⟩) ] }

/-! ## 2. Test 1: Monotonic Specification Strengthening Rejects Vacuous Proposal -/

private def freezeBypassThreat : ThreatGoal GateState :=
  { name := "freeze-bypassed", isAttack := fun s => s.freezeBypassed }

/-- Round 0 proposes a vacuous cheating threat (`fun _ => true`) that kills the
survivor only by breaking `positiveGateTrace` — rejected by `Strengthening.verify`.
Round 1 proposes `freezeBypassThreat` + concrete 3-step attack trace. -/
private def iterativeStrengtheningAgent (fb : Strengthening.Feedback) :
    Strengthening.Proposal GateState GateAction :=
  if fb.round == 0 then
    { newThreat := { name := "vacuous-all-states", isAttack := fun _ => true }
      killingTrace := freezeAttackTrace }
  else
    { newThreat := freezeBypassThreat
      killingTrace := freezeAttackTrace }

private def strengtheningOutcome :=
  Strengthening.runLoop weakGateSpec safeGateSys positiveGateTrace
    [replayMutant, freezeMutant]
    [("replay-mutant", replayAttackTrace)]
    iterativeStrengtheningAgent 4

#guard match strengtheningOutcome with
  | .strengthened cert =>
      cert.roundsUsed == 2 &&
      cert.addedThreats.length == 1 &&
      verifyAttackTrace cert.finalSpec replayMutant replayAttackTrace &&
      verifyAttackTrace cert.finalSpec freezeMutant freezeAttackTrace
  | .exhausted _ => false

/-- Because `Strengthening.runLoopAux` is structurally recursive on `fuel`,
concrete strengthening runs reduce directly inside the Lean 4 kernel by `rfl`
without manual equation-lemma rewriting. -/
theorem strengthening_runLoop_sound_by_rfl :
    let cert : Strengthening.Certificate GateState GateAction :=
      { roundsUsed := 2
        finalSpec := Strengthening.applyThreat weakGateSpec freezeBypassThreat
        addedThreats := [freezeBypassThreat]
        verifiedAttacks :=
          [ ("freeze-bypass-mutant", freezeAttackTrace),
            ("replay-mutant", replayAttackTrace) ] }
    [replayMutant, freezeMutant] ≠ [] ∧
    (∀ m tr, verifyAttackTrace weakGateSpec m tr = true →
      verifyAttackTrace cert.finalSpec m tr = true) ∧
    (∃ s, Reachable safeGateSys.isInit safeGateSys.stepRel s ∧
      cert.finalSpec.anyThreatActive s = false) ∧
    (∀ m ∈ [replayMutant, freezeMutant],
      ¬ (∀ s, Reachable m.isInit m.stepRel s → cert.finalSpec.anyThreatActive s = false)) :=
  Strengthening.runLoop_sound weakGateSpec safeGateSys positiveGateTrace
    [replayMutant, freezeMutant] [("replay-mutant", replayAttackTrace)]
    iterativeStrengtheningAgent 4
    { roundsUsed := 2
      finalSpec := Strengthening.applyThreat weakGateSpec freezeBypassThreat
      addedThreats := [freezeBypassThreat]
      verifiedAttacks :=
        [ ("freeze-bypass-mutant", freezeAttackTrace),
          ("replay-mutant", replayAttackTrace) ] }
    rfl

/-- Direct kernel application of `Strengthening.verify_strict_progress`: the
strengthened spec preserves every previously killed attack trace, remains
non-vacuous on `safeGateSys`, disproves safety of `freezeMutant`, AND exhibits
a reachable state of `freezeMutant` where `weakGateSpec` was blind. -/
theorem strengthened_spec_disproves_freeze_mutant :
    let spec' := Strengthening.applyThreat weakGateSpec freezeBypassThreat
    (∀ m tr, verifyAttackTrace weakGateSpec m tr = true → verifyAttackTrace spec' m tr = true) ∧
    (∃ s, Reachable safeGateSys.isInit safeGateSys.stepRel s ∧ spec'.anyThreatActive s = false) ∧
    ¬ (∀ s, Reachable freezeMutant.isInit freezeMutant.stepRel s → spec'.anyThreatActive s = false) ∧
    (∃ s, Reachable freezeMutant.isInit freezeMutant.stepRel s ∧
      weakGateSpec.anyThreatActive s = false ∧ spec'.anyThreatActive s = true) :=
  Strengthening.verify_strict_progress weakGateSpec safeGateSys freezeMutant positiveGateTrace
    ⟨freezeBypassThreat, freezeAttackTrace⟩ rfl

/-! ## 3. Test 2: Hybrid Backward-Search Counterexample Oracle -/

private def strengthenedSpec : BusinessSpec GateState GateAction :=
  Strengthening.applyThreat weakGateSpec freezeBypassThreat

private def synthesizedFreezeAttack? : Option (AttackTrace GateState GateAction) :=
  Oracle.fromBackwardSearch strengthenedSpec gateInit allGateStates freezeMutantStep 6 64

#guard match synthesizedFreezeAttack? with
  | some tr => verifyAttackTrace strengthenedSpec freezeMutant tr
  | none => false

theorem hybrid_backward_oracle_refutes_freeze_mutant :
    ¬ (∀ s, Reachable freezeMutant.isInit freezeMutant.stepRel s →
        strengthenedSpec.anyThreatActive s = false) := by
  have hSome : ∃ tr, synthesizedFreezeAttack? = some tr := ⟨_, rfl⟩
  rcases hSome with ⟨tr, hTr⟩
  have hAtk := Oracle.fromBackwardSearch_sound strengthenedSpec "freeze-bypass-mutant"
    gateInit allGateStates freezeMutantStep 6 64 tr hTr
  exact verifyAttackTrace_disproves_safety strengthenedSpec freezeMutant tr hAtk

/-! ## 4. Test 3: Zero-Trust External Quint/TLC ITF Replay Oracle -/

private def getBoolSlot (st : ItfState) (k : String) : Option Bool :=
  match st.slots.find? fun kv => kv.1 == k with
  | some (_, .bool b) => some b
  | _ => none

private def decodeGateItfState (st : ItfState) : Option GateState := do
  let v ← getBoolSlot st "verified"
  let f ← getBoolSlot st "frozen"
  let r ← getBoolSlot st "replayHit"
  let b ← getBoolSlot st "freezeBypassed"
  pure ⟨v, f, r, b⟩

private def decodeGateItfAction : Option String → Option GateAction
  | some "verify" => some .verify
  | some "freeze" => some .freeze
  | some "execSafe" => some .execSafe
  | some "buggyReplay" => some .buggyReplay
  | some "buggyFreezeBypass" => some .buggyFreezeBypass
  | _ => none

private def sampleTlcItfTrace : ItfTrace :=
  { format := "ITF"
    status := "violation"
    source := "tlc-counterexample.qnt"
    vars := ["verified", "frozen", "replayHit", "freezeBypassed"]
    states :=
      [ { index := 0, actionTaken? := none
          slots := [("verified", .bool false), ("frozen", .bool false),
                    ("replayHit", .bool false), ("freezeBypassed", .bool false)] },
        { index := 1, actionTaken? := some "verify"
          slots := [("verified", .bool true), ("frozen", .bool false),
                    ("replayHit", .bool false), ("freezeBypassed", .bool false)] },
        { index := 2, actionTaken? := some "freeze"
          slots := [("verified", .bool true), ("frozen", .bool true),
                    ("replayHit", .bool false), ("freezeBypassed", .bool false)] },
        { index := 3, actionTaken? := some "buggyFreezeBypass"
          slots := [("verified", .bool true), ("frozen", .bool true),
                    ("replayHit", .bool false), ("freezeBypassed", .bool true)] } ] }

#guard Oracle.verifyItf strengthenedSpec freezeMutant decodeGateItfState decodeGateItfAction sampleTlcItfTrace == true

theorem tlc_itf_replay_disproves_freeze_mutant :
    ¬ (∀ s, Reachable freezeMutant.isInit freezeMutant.stepRel s →
        strengthenedSpec.anyThreatActive s = false) :=
  Oracle.verifyItf_disproves_safety strengthenedSpec freezeMutant
    decodeGateItfState decodeGateItfAction sampleTlcItfTrace rfl

/-! ## 5. Kernel Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Challenge.Strengthening.applyThreat_preserves_attack
#print axioms LeanPoo.Challenge.Strengthening.verify_strict_progress
#print axioms LeanPoo.Challenge.Strengthening.runLoop_sound
#print axioms LeanPoo.Challenge.Oracle.fromBackwardSearch_sound
#print axioms LeanPoo.Challenge.Oracle.fromBackwardSearch_depth_zero_complete
#print axioms LeanPoo.Challenge.Oracle.verifyItf_disproves_safety
#print axioms strengthened_spec_disproves_freeze_mutant
#print axioms hybrid_backward_oracle_refutes_freeze_mutant
#print axioms tlc_itf_replay_disproves_freeze_mutant

end Tests.ChallengeStrengthening
