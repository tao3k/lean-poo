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
import LeanPoo.Challenge.JsonSchedule
import LeanPoo.Business.Syntax

namespace Tests.ChallengeStrengthening

open LeanPoo.Challenge
open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Verification
open LeanPoo.Quint.Itf
open Lean (Json)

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

/-! ## 5. Test 4: AI-Amplified Business-Logic Design Challenge (Split Bypass, Replay Arbitrage & Workflow Liveness) -/

private structure PayoutState where
  balance : Nat
  withdrawn : Nat
  txLimit : Nat
  refunded : Nat
  refundDone : Bool
  deriving DecidableEq, Repr

private inductive PayoutAction where
  | withdraw (amt : Nat)
  | refund (amt : Nat)
  deriving DecidableEq, Repr

private def payoutInitState : PayoutState :=
  { balance := 200, withdrawn := 0, txLimit := 100, refunded := 0, refundDone := false }

private def payoutIsInit (s : PayoutState) : Bool :=
  s == payoutInitState

/-- Buggy per-step payout design: enforces `amt ≤ s.txLimit` on each individual
call, so `withdraw 150` is rejected — yet splitting into `withdraw 80; withdraw 70`
bypasses the daily limit, and `refund` lacks idempotency so replay double-credits. -/
private def buggyPayoutStep (s : PayoutState) : List (PayoutAction × PayoutState) :=
  let ws := [70, 80, 150].filterMap fun amt =>
    if amt ≤ s.txLimit && amt ≤ s.balance then
      some (.withdraw amt, { s with balance := s.balance - amt, withdrawn := s.withdrawn + amt })
    else none
  let rs :=
    if 25 ≤ s.balance then
      [(.refund 25, { s with balance := s.balance - 25, refunded := s.refunded + 25, refundDone := true })]
    else []
  ws ++ rs

/-- Fixed cumulative-window + idempotent payout design. -/
private def fixedPayoutStep (s : PayoutState) : List (PayoutAction × PayoutState) :=
  let ws := [70, 80, 150].filterMap fun amt =>
    if s.withdrawn + amt ≤ s.txLimit && amt ≤ s.balance then
      some (.withdraw amt, { s with balance := s.balance - amt, withdrawn := s.withdrawn + amt })
    else none
  let rs :=
    if !s.refundDone && 25 ≤ s.balance then
      [(.refund 25, { s with balance := s.balance - 25, refunded := s.refunded + 25, refundDone := true })]
    else []
  ws ++ rs

/-- Over-constrained ("fake-safe") AI patch that eliminates bugs by blocking all
payout actions — caught immediately by `workflow_goal` liveness checking. -/
private def overConstrainedPayoutStep (_s : PayoutState) : List (PayoutAction × PayoutState) :=
  []

private def payoutSpec : BusinessSpec PayoutState PayoutAction where
  name := "payout-business-spec"
  protocol :=
    { inv := fun s => s.withdrawn ≤ s.txLimit
      authorized := fun _ _ => True
      transition := fun s a s' => (a, s') ∈ fixedPayoutStep s
      step_sound := by
        intro s a s' hInv _ hStep
        simp only [fixedPayoutStep, List.mem_append, List.mem_filterMap, List.mem_cons,
          List.not_mem_nil, or_false] at hStep
        rcases hStep with ⟨amt, _, hEq⟩ | hRef
        · split at hEq
          · rename_i hCond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            simp only [Option.some.injEq, Prod.mk.injEq] at hEq
            rcases hEq with ⟨_, rfl⟩
            exact hCond.1
          · cases hEq
        · split at hRef
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRef
            rcases hRef with ⟨_, rfl⟩
            exact hInv
          · cases hRef }
  threats :=
    [ threat_query "daily-cap-breached" (s : PayoutState)
        severity: "critical"
        ?- (s.withdrawn > s.txLimit) ]

private def dailyCapSplitLaw : SplitBypassLaw PayoutState PayoutAction :=
  split_law "daily-cap-smurfing" (s0 : PayoutState) (s1 : PayoutState) (big : PayoutAction)
    severity: "critical"
    ?- match big with
      | .withdraw bigAmt => decide (s1.withdrawn - s0.withdrawn ≥ bigAmt)
      | .refund _ => false

private def refundReplayLaw : SequenceArbitrageLaw PayoutState PayoutAction :=
  arbitrage_law "refund-replay-double-credit" (_s0 : PayoutState) (s1 : PayoutState) (s2 : PayoutState)
    kind: "replay-vulnerability"
    severity: "critical"
    ?- decide (s2.refunded > s1.refunded)

private def legitimatePayoutGoal : WorkflowGoal PayoutState :=
  workflow_goal "legitimate-payout-completes" (s : PayoutState)
    description: "a legitimate within-limit withdrawal succeeds without threats"
    ?- decide (s.withdrawn ≥ 70 && s.withdrawn ≤ s.txLimit)

private def payoutSeedTraces : List (AttackTrace PayoutState PayoutAction) :=
  [ { initial := payoutInitState, steps := [] } ]

private def encodeSplitWitness (w : Oracle.SplitBypassWitness PayoutState PayoutAction) : Json :=
  Json.mkObj
    [ ("baseWithdrawn", Lean.toJson w.baseState.withdrawn),
      ("finalWithdrawn", Lean.toJson w.splitFinalState.withdrawn),
      ("splitSteps", Lean.toJson w.splitSteps.length) ]

private def encodeArbitrageWitness (w : Oracle.SequenceArbitrageWitness PayoutState PayoutAction) : Json :=
  Json.mkObj
    [ ("branchARefunded", Lean.toJson w.finalA.refunded),
      ("branchBRefunded", Lean.toJson w.finalB.refunded) ]

private def buggySplitProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSplitBypass "payout-split-smurfing"
    dailyCapSplitLaw "buggy-payout" payoutIsInit buggyPayoutStep
    payoutSeedTraces [(.withdraw 150, [.withdraw 80, .withdraw 70])] encodeSplitWitness

private def fixedSplitProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSplitBypass "payout-split-smurfing"
    dailyCapSplitLaw "fixed-payout" payoutIsInit fixedPayoutStep
    payoutSeedTraces [(.withdraw 150, [.withdraw 80, .withdraw 70])] encodeSplitWitness

private def buggyReplayProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSequenceArbitrage "payout-refund-replay"
    refundReplayLaw "buggy-payout" payoutIsInit buggyPayoutStep
    payoutSeedTraces (Oracle.commutationAndReplayPairs [.refund 25, .withdraw 70]) encodeArbitrageWitness

private def fixedReplayProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSequenceArbitrage "payout-refund-replay"
    refundReplayLaw "fixed-payout" payoutIsInit fixedPayoutStep
    payoutSeedTraces (Oracle.commutationAndReplayPairs [.refund 25, .withdraw 70]) encodeArbitrageWitness

private def overConstrainedLivenessProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness "payout-liveness"
    payoutSpec "over-constrained-payout" payoutIsInit overConstrainedPayoutStep
    [payoutInitState] legitimatePayoutGoal

private def fixedLivenessProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness "payout-liveness"
    payoutSpec "fixed-payout" payoutIsInit fixedPayoutStep
    [payoutInitState] legitimatePayoutGoal

-- 1. Split-order smurfing caught on buggy per-step design; survives on fixed cumulative design.
#guard match buggySplitProbe.run {} with | .refuted "split-order-bypass" _ _ => true | _ => false
#guard match fixedSplitProbe.run {} with | .survived _ (_ :: _) => true | _ => false

-- 2. Double-refund replay caught on buggy design; survives on idempotent fixed design.
#guard match buggyReplayProbe.run {} with | .refuted "replay-vulnerability" _ _ => true | _ => false
#guard match fixedReplayProbe.run {} with | .survived _ (_ :: _) => true | _ => false

-- 3. Over-constrained AI "fake-safe" patch rejected by mandatory workflow liveness; fixed design passes.
#guard match overConstrainedLivenessProbe.run {} with | .livenessBroken "legitimate-payout-completes" _ _ => true | _ => false
#guard match fixedLivenessProbe.run {} with | .survived _ (_ :: _) => true | _ => false

-- 4. Kernel disproof theorems (0 sorryAx, 0 native_decide).
theorem buggy_payout_split_smurfing_disproved :
    ∃ w : Oracle.SplitBypassWitness PayoutState PayoutAction,
      Oracle.verifySplitBypass dailyCapSplitLaw
        (CheckedSystem.ofForwardStep "buggy-payout" payoutIsInit buggyPayoutStep)
        (Oracle.forwardActionBlocked buggyPayoutStep) w = true :=
  Strengthening.DesignChallengeProbe.ofSplitBypass_refuted_disproves
    "payout-split-smurfing" dailyCapSplitLaw "buggy-payout" payoutIsInit buggyPayoutStep
    payoutSeedTraces [(.withdraw 150, [.withdraw 80, .withdraw 70])] encodeSplitWitness {} _ _ _ rfl

theorem buggy_payout_refund_replay_disproved :
    ∃ w : Oracle.SequenceArbitrageWitness PayoutState PayoutAction,
      Oracle.verifySequenceArbitrage refundReplayLaw
        (CheckedSystem.ofForwardStep "buggy-payout" payoutIsInit buggyPayoutStep) w = true :=
  Strengthening.DesignChallengeProbe.ofSequenceArbitrage_refuted_disproves
    "payout-refund-replay" refundReplayLaw "buggy-payout" payoutIsInit buggyPayoutStep
    payoutSeedTraces (Oracle.commutationAndReplayPairs [.refund 25, .withdraw 70]) encodeArbitrageWitness {} _ _ _ rfl

theorem fixed_payout_liveness_certified :
    ∃ s, Reachable payoutIsInit (fun s a s' => (a, s') ∈ fixedPayoutStep s) s ∧
      payoutSpec.anyThreatActive s = false ∧ legitimatePayoutGoal.isReached s = true :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness_survived_certifies
    "payout-liveness" payoutSpec "fixed-payout" payoutIsInit fixedPayoutStep
    [payoutInitState] legitimatePayoutGoal {} _ _ rfl

-- 5. Dynamic JSON-POO scheduling via `"prototypes+": ["design-challenge"]`.
private def mkPayoutTarget (name : String) (probes : List Strengthening.DesignChallengeProbe) : Target :=
  { name := name
    positiveWitnesses := [("within-limit-withdrawal", true)]
    backwardProbes := [BackwardProbe.ofOptionSearch "clean-backward" (fun _ _ => none)]
    mutants := [{ name := "cap-omitted-mutant", mandatory := true, killed := true }]
    designChallenges := probes }

private def designChallengeOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "ai-business-design-challenge"),
      ("prototypes+", .arr #[.str "design-challenge"]) ]

#guard match runJsonPrototypeChain defaultPipeline
    (mkPayoutTarget "buggy-payout" [buggySplitProbe, buggyReplayProbe])
    [designChallengeOverlay] with
  | .ok rep => !rep.overallPassed
  | .error _ => false

#guard match runJsonPrototypeChain defaultPipeline
    (mkPayoutTarget "fixed-payout" [fixedSplitProbe, fixedReplayProbe, fixedLivenessProbe])
    [designChallengeOverlay] with
  | .ok rep => rep.overallPassed && rep.results.any fun s => s.name == "design-challenge"
  | .error _ => false

/-! ## 5b. Native Design-Challenge Probes: Rounding-Dust Arbitrage, Reentrancy Callback & Zero-Trust ITF -/

private structure FeeVaultState where
  deposited : Nat
  released : Nat
  feesCollected : Nat
  locked : Bool
  deriving DecidableEq, Repr

private inductive FeeVaultAction where
  | payWithFee (amount : Nat)
  | enterRelease (amount : Nat)
  | callbackRelease (amount : Nat)
  | exitRelease
  deriving DecidableEq, Repr

private def feeVaultInit : FeeVaultState :=
  { deposited := 100, released := 0, feesCollected := 0, locked := false }

private def feeVaultIsInit (s : FeeVaultState) : Bool := s == feeVaultInit

-- Buggy floor-division fee (`amount / 10`) + unguarded reentrant callback!
private def buggyFeeVaultStep (s : FeeVaultState) : List (FeeVaultAction × FeeVaultState) :=
  let payActs := [10, 5, 4].map fun amt =>
    (.payWithFee amt, { s with feesCollected := s.feesCollected + amt / 10 })
  let enterActs :=
    if s.released + 60 <= s.deposited then
      [(.enterRelease 60, { s with released := s.released + 60, locked := true })]
    else []
  let cbActs :=
    if s.locked then
      [(.callbackRelease 60, { s with released := s.released + 60 })]
    else []
  let exitActs := if s.locked then [(.exitRelease, { s with locked := false })] else []
  payActs ++ enterActs ++ cbActs ++ exitActs

-- Hardened ceiling-division fee (`(amount + 9) / 10`) + checks-effects-interactions (no callback release while locked).
private def fixedFeeVaultStep (s : FeeVaultState) : List (FeeVaultAction × FeeVaultState) :=
  let payActs := [10, 5, 4].map fun amt =>
    (.payWithFee amt, { s with feesCollected := s.feesCollected + (amt + 9) / 10 })
  let enterActs :=
    if !s.locked && s.released + 60 <= s.deposited then
      [(.enterRelease 60, { s with released := s.released + 60, locked := true })]
    else []
  let exitActs := if s.locked then [(.exitRelease, { s with locked := false })] else []
  payActs ++ enterActs ++ exitActs

private def feeDustLaw : RoundingArbitrageLaw FeeVaultState FeeVaultAction :=
  rounding_law "floor-fee-dust-underpayment" (s : FeeVaultState)
    metric: (Int.ofNat s.feesCollected)
    direction: lower
    severity: "critical"

private def callbackDoubleReleaseLaw : ReentrancyInteractionLaw FeeVaultState FeeVaultAction :=
  reentrancy_law "vault-callback-double-release" (a : FeeVaultAction) (s0 : FeeVaultState) (s1 : FeeVaultState)
    callback: (match a with | .callbackRelease _ => true | _ => false)
    severity: "critical"
    ?- (s1.released > s0.deposited)

private def feeVaultSeeds : List (AttackTrace FeeVaultState FeeVaultAction) :=
  [{ initial := feeVaultInit, steps := [] }]

private def encodeRoundingWit (w : Oracle.RoundingArbitrageWitness FeeVaultState FeeVaultAction) : Json :=
  Json.mkObj [("splitLen", Lean.toJson w.splitSteps.length)]

private def encodeReentrancyWit (w : Oracle.ReentrancyWitness FeeVaultState FeeVaultAction) : Json :=
  Json.mkObj [("steps", Lean.toJson w.interleavedSteps.length)]

private def buggyRoundingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage
    "vault-fee-dust" feeDustLaw "buggy-fee-vault" feeVaultIsInit buggyFeeVaultStep
    feeVaultSeeds [(.payWithFee 10, [.payWithFee 5, .payWithFee 5])] encodeRoundingWit

private def fixedRoundingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage
    "vault-fee-dust" feeDustLaw "fixed-fee-vault" feeVaultIsInit fixedFeeVaultStep
    feeVaultSeeds [(.payWithFee 10, [.payWithFee 5, .payWithFee 5])] encodeRoundingWit

private def buggyReentrancyProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass
    "vault-reentrancy" callbackDoubleReleaseLaw "buggy-fee-vault" feeVaultIsInit buggyFeeVaultStep
    feeVaultSeeds [[.enterRelease 60, .callbackRelease 60, .exitRelease]] encodeReentrancyWit

private def fixedReentrancyProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass
    "vault-reentrancy" callbackDoubleReleaseLaw "fixed-fee-vault" feeVaultIsInit fixedFeeVaultStep
    feeVaultSeeds [[.enterRelease 60, .callbackRelease 60, .exitRelease]] encodeReentrancyWit

private def itfFreezeProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofItfRefutation
    "tlc-itf-freeze-probe" strengthenedSpec freezeMutant decodeGateItfState decodeGateItfAction [sampleTlcItfTrace]

#guard match buggyRoundingProbe.run {} with | .refuted "rounding-dust-arbitrage" _ _ => true | _ => false
#guard match fixedRoundingProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match buggyReentrancyProbe.run {} with | .refuted "reentrancy-callback-bypass" _ _ => true | _ => false
#guard match fixedReentrancyProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match itfFreezeProbe.run {} with | .refuted "external-itf-refutation" _ _ => true | _ => false

theorem buggy_vault_fee_dust_disproved :
    ∃ w : Oracle.RoundingArbitrageWitness FeeVaultState FeeVaultAction,
      Oracle.verifyRoundingArbitrage feeDustLaw
        (CheckedSystem.ofForwardStep "buggy-fee-vault" feeVaultIsInit buggyFeeVaultStep) w = true :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage_refuted_disproves
    "vault-fee-dust" feeDustLaw "buggy-fee-vault" feeVaultIsInit buggyFeeVaultStep
    feeVaultSeeds [(.payWithFee 10, [.payWithFee 5, .payWithFee 5])] encodeRoundingWit {} _ _ _ rfl

theorem buggy_vault_reentrancy_disproved :
    ∃ w : Oracle.ReentrancyWitness FeeVaultState FeeVaultAction,
      Oracle.verifyReentrancyBypass callbackDoubleReleaseLaw
        (CheckedSystem.ofForwardStep "buggy-fee-vault" feeVaultIsInit buggyFeeVaultStep) w = true :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass_refuted_disproves
    "vault-reentrancy" callbackDoubleReleaseLaw "buggy-fee-vault" feeVaultIsInit buggyFeeVaultStep
    feeVaultSeeds [[.enterRelease 60, .callbackRelease 60, .exitRelease]] encodeReentrancyWit {} _ _ _ rfl

theorem itf_probe_disproves_freeze_mutant :
    ¬ (∀ s, Reachable freezeMutant.isInit freezeMutant.stepRel s →
        strengthenedSpec.anyThreatActive s = false) :=
  Strengthening.DesignChallengeProbe.ofItfRefutation_refuted_disproves
    "tlc-itf-freeze-probe" strengthenedSpec freezeMutant decodeGateItfState decodeGateItfAction
    [sampleTlcItfTrace] {} _ _ _ rfl

/-! ## 6. Kernel Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Challenge.Strengthening.applyThreat_preserves_attack
#print axioms LeanPoo.Challenge.Strengthening.verify_strict_progress
#print axioms LeanPoo.Challenge.Strengthening.runLoop_sound
#print axioms LeanPoo.Challenge.Oracle.fromBackwardSearch_sound
#print axioms LeanPoo.Challenge.Oracle.fromBackwardSearch_depth_zero_complete
#print axioms LeanPoo.Challenge.Oracle.verifyItf_disproves_safety
#print axioms LeanPoo.Challenge.Oracle.verifySplitBypass_disproves_splitSafety
#print axioms LeanPoo.Challenge.Oracle.searchSplitBypass_sound
#print axioms LeanPoo.Challenge.Oracle.verifySequenceArbitrage_disproves_equivalence
#print axioms LeanPoo.Challenge.Oracle.searchSequenceArbitrage_sound
#print axioms LeanPoo.Challenge.Oracle.verifyWorkflowWitness_certifies_reachability
#print axioms LeanPoo.Challenge.Oracle.searchWorkflowWitness_sound
#print axioms LeanPoo.Challenge.Oracle.verifyRoundingArbitrage_disproves_roundingSafety
#print axioms LeanPoo.Challenge.Oracle.searchRoundingArbitrage_sound
#print axioms LeanPoo.Challenge.Oracle.verifyReentrancyBypass_disproves_isolation
#print axioms LeanPoo.Challenge.Oracle.searchReentrancyBypass_sound
#print axioms LeanPoo.Challenge.Strengthening.DesignChallengeProbe.ofSplitBypass_refuted_disproves
#print axioms LeanPoo.Challenge.Strengthening.DesignChallengeProbe.ofSequenceArbitrage_refuted_disproves
#print axioms LeanPoo.Challenge.Strengthening.DesignChallengeProbe.ofWorkflowLiveness_survived_certifies
#print axioms LeanPoo.Challenge.Strengthening.DesignChallengeProbe.ofRoundingArbitrage_refuted_disproves
#print axioms LeanPoo.Challenge.Strengthening.DesignChallengeProbe.ofReentrancyBypass_refuted_disproves
#print axioms LeanPoo.Challenge.Strengthening.DesignChallengeProbe.ofItfRefutation_refuted_disproves
#print axioms strengthened_spec_disproves_freeze_mutant
#print axioms hybrid_backward_oracle_refutes_freeze_mutant
#print axioms tlc_itf_replay_disproves_freeze_mutant
#print axioms buggy_payout_split_smurfing_disproved
#print axioms buggy_payout_refund_replay_disproved
#print axioms fixed_payout_liveness_certified
#print axioms buggy_vault_fee_dust_disproved
#print axioms buggy_vault_reentrancy_disproved
#print axioms itf_probe_disproves_freeze_mutant

end Tests.ChallengeStrengthening
