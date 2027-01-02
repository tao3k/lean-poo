/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Verification & Metatheory Audit Suite for Differential Witness-to-Host Replay
  (`Tests/ChallengeReplay.lean`).

  Exercises:
  1. Concrete host-to-spec refinement divergence (e.g. an incomplete patch
     blocking only a single PoV caller while leaving a sibling call site
     unguarded) constructively disproved inside the Lean 4 kernel.
  2. Translation-divergence refutation on held-out inputs (a host binary agrees
     on in-loop seeds yet diverges on an unseen held-out edge input).
  3. 3-valued selective adjudication (`abstain` on insufficient held-out
     coverage vs. `evidenceSupported` when held-out floor is met).
  4. Dynamic JSON-POO `prototypes+: ["witness-replay"]` self-scheduling,
     fail-closed rejection of both `.refuted` and `.abstain`, and C4
     anti-weakening enforcement.
  5. Full `#print axioms` audit (`0 sorryAx`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Replay
import LeanPoo.Challenge.Extensions
import LeanPoo.Challenge.JsonSchedule

namespace Tests.ChallengeReplay

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Challenge.Replay

/-! ## 1. Incomplete Patch Bypass ("Blocked Is Not Fixed") Differential Replay -/

private structure CallSiteInput where
  callerId : Nat
  offset : Nat
  capacity : Nat
  deriving DecidableEq, Repr

private def validCallSite (x : CallSiteInput) : Bool :=
  0 < x.capacity

/-- Reference specification oracle: every caller must respect `offset < capacity`. -/
private def boundsSpecOracle (x : CallSiteInput) : Bool :=
  x.offset < x.capacity

/-- Incomplete host patch: blocks the PoV caller (`callerId == 0`) with a local
check, but forgets to guard sibling callers (`callerId != 0`). -/
private def incompletePatchHost (x : CallSiteInput) : Bool :=
  if x.callerId == 0 then x.offset < x.capacity else true

/-- Hardened host enforcing the bounds invariant uniformly across all callers. -/
private def hardenedBoundsHost (x : CallSiteInput) : Bool :=
  x.offset < x.capacity

private def encodeCallSite (x : CallSiteInput) : Json :=
  Json.mkObj
    [ ("callerId", Lean.toJson x.callerId),
      ("offset", Lean.toJson x.offset),
      ("capacity", Lean.toJson x.capacity) ]

private def encodeBool (b : Bool) : Json := .bool b

private def patchBypassObservations : List (ReplayObservation CallSiteInput Bool) :=
  [ { input := { callerId := 0, offset := 16, capacity := 16 }, hostOut := false, heldOut := false },
    { input := { callerId := 1, offset := 16, capacity := 16 }, hostOut := true, heldOut := true } ]

private def patchBypassWitness : DifferentialWitness CallSiteInput Bool :=
  { input := { callerId := 1, offset := 16, capacity := 16 }
    expectedOut := false
    hostOut := true }

theorem incomplete_patch_host_refinement_disproved :
    ¬ (∀ x : CallSiteInput, validCallSite x = true →
        (incompletePatchHost x == boundsSpecOracle x) = true) :=
  verifyDivergence_disproves_refinement
    validCallSite boundsSpecOracle incompletePatchHost (· == ·)
    patchBypassWitness rfl (by decide)

#guard (classifyReplay validCallSite boundsSpecOracle (· == ·) 2 patchBypassObservations).1 == .refuted

/-! ## 2. Held-Out Coverage Floor (`abstain` vs `evidenceSupported`) -/

/-- Only in-loop (`heldOut := false`) inputs were run: MUST abstain rather than
claiming `evidenceSupported`. -/
private def inLoopOnlyObservations : List (ReplayObservation CallSiteInput Bool) :=
  [ { input := { callerId := 0, offset := 4, capacity := 16 }, hostOut := true, heldOut := false },
    { input := { callerId := 0, offset := 16, capacity := 16 }, hostOut := false, heldOut := false } ]

private def heldOutHardenedObservations : List (ReplayObservation CallSiteInput Bool) :=
  [ { input := { callerId := 0, offset := 4, capacity := 16 }, hostOut := true, heldOut := true },
    { input := { callerId := 1, offset := 16, capacity := 16 }, hostOut := false, heldOut := true },
    { input := { callerId := 2, offset := 15, capacity := 16 }, hostOut := true, heldOut := true } ]

theorem inLoopOnly_must_abstain :
    classifyReplay validCallSite boundsSpecOracle (· == ·) 2 inLoopOnlyObservations =
      (.abstain, none) :=
  classifyReplay_abstain_on_insufficient_heldout
    validCallSite boundsSpecOracle (· == ·) 2 inLoopOnlyObservations
    (by decide) (by decide)

#guard (classifyReplay validCallSite boundsSpecOracle (· == ·) 2 heldOutHardenedObservations).1 ==
  .evidenceSupported

/-! ## 3. Dynamic JSON-POO `prototypes+: ["witness-replay"]` Self-Scheduling -/

private def replayOverlayJson : Json :=
  Json.mkObj
    [ ("pipelineName", .str "differential-witness-replay-audit"),
      ("prototypes+", .arr #[.str "witness-replay"]) ]

private def baseTarget (lbl : String) (probes : List ReplayProbe) : Target :=
  { name := lbl
    positiveWitnesses := [("nominal-bounds-ok", true)]
    backwardProbes := [BackwardProbe.ofOptionSearch "base-ok" fun _ _ => none]
    mutants := [{ name := "m-oob", mandatory := true, killed := true }]
    replayProbes := probes }

private def refutedTarget : Target :=
  baseTarget "incomplete-patch-target"
    [ReplayProbe.ofObservations "sibling-caller-bypass"
      validCallSite boundsSpecOracle (· == ·) 2 patchBypassObservations
      encodeCallSite encodeBool]

private def abstainedTarget : Target :=
  baseTarget "vacuous-inloop-only-target"
    [ReplayProbe.ofObservations "in-loop-only-suite"
      validCallSite boundsSpecOracle (· == ·) 2 inLoopOnlyObservations
      encodeCallSite encodeBool]

private def supportedTarget : Target :=
  baseTarget "hardened-bounds-target"
    [ReplayProbe.ofHostFn "hardened-cross-caller-replay"
      validCallSite boundsSpecOracle hardenedBoundsHost (· == ·) 2
      [ ({ callerId := 0, offset := 4, capacity := 16 }, true),
        ({ callerId := 1, offset := 16, capacity := 16 }, true),
        ({ callerId := 2, offset := 15, capacity := 16 }, true) ]
      encodeCallSite encodeBool]

#guard match applyJsonPrototypeChain defaultPipeline [replayOverlayJson] defaultScheduleRegistry "replay-test" with
  | .ok (pipe, _) =>
      let rRef := pipe.run refutedTarget
      let rAbs := pipe.run abstainedTarget
      let rSup := pipe.run supportedTarget
      !rRef.overallPassed && !rAbs.overallPassed && rSup.overallPassed
  | .error _ => false

-- C4 anti-weakening: child overlay attempting to disable sealed `requireMutantKill`
-- alongside `witness-replay` is rejected fail-closed.
#guard !(applyJsonPrototypeChain defaultPipeline
  [replayOverlayJson, Json.mkObj [("requireMutantKill", .bool false)]]
  defaultScheduleRegistry "replay-weaken-test").isOk

/-! ## 4. Kernel Axiom Hygiene Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Challenge.Replay.verifyDivergence_disproves_refinement
#print axioms LeanPoo.Challenge.Replay.findDivergence_sound
#print axioms LeanPoo.Challenge.Replay.classifyReplay_refuted_sound
#print axioms LeanPoo.Challenge.Replay.classifyReplay_abstain_on_insufficient_heldout
#print axioms LeanPoo.Challenge.Replay.classifyReplay_supported_requires_heldout
#print axioms LeanPoo.Challenge.witnessReplayStage_rejects_divergence
#print axioms LeanPoo.Challenge.witnessReplayStage_rejects_abstain
#print axioms Tests.ChallengeReplay.incomplete_patch_host_refinement_disproved
#print axioms Tests.ChallengeReplay.inLoopOnly_must_abstain

end Tests.ChallengeReplay
