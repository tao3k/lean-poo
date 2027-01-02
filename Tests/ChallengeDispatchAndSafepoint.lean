/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Kernel-checked tests for `LeanPoo.Business.TieredDispatch`,
  `LeanPoo.Business.SpinlockSafepoint`, and
  `LeanPoo.Challenge.DispatchAndSafepoint` (`0 sorryAx`, `0 native_decide`).
-/

import LeanPoo.Business.TieredDispatch
import LeanPoo.Business.SpinlockSafepoint
import LeanPoo.Challenge.DispatchAndSafepoint
import LeanPoo.Challenge.JsonSchedule

namespace Tests.ChallengeDispatchAndSafepoint

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Challenge

private def basePassTarget : Target :=
  { name := "dispatch-safepoint-target"
    positiveWitnesses := [("valid", true)]
    backwardProbes := [{ name := "safe", search := fun _ _ => .exhausted 4 }]
    mutants := [{ name := "m1", killed := true }] }

/-! ## 1. Tiered Dispatch Anti-Shadowing & Track Cost Monotonicity -/

private def sampleDispatchClean : TieredDispatchPolicy :=
  { name := "tiered_codegen_dispatch"
    tiers :=
      [ { name := "direct_native_dyn"
          preferred := true
          cost := 15
          requiredAttrs := [("mode", "dyn"), ("nativeObj", "1"), ("ccMatches", "true")]
          forbiddenAttrs := [("ffi", "true")] },
        { name := "pch_cached_dyn"
          preferred := true
          cost := 45
          requiredAttrs := [("mode", "dyn"), ("ccMatches", "true"), ("track", "prod")]
          forbiddenAttrs := [("ffi", "true")] } ]
    fallbackTier := "direct_c_compile"
    fallbackCost := 100
    profiles :=
      [ { name := "dyn_native_prod"
          track := "prod"
          attrs := [("mode", "dyn"), ("nativeObj", "1"), ("ccMatches", "true"), ("track", "prod")]
          expectPreferred := true },
        { name := "dyn_native_dev"
          track := "dev"
          attrs := [("mode", "dyn"), ("nativeObj", "1"), ("ccMatches", "true"), ("track", "dev")]
          expectPreferred := true },
        { name := "dyn_ci_same_cc"
          track := "prod"
          attrs := [("mode", "dyn"), ("nativeObj", "0"), ("ccMatches", "true"), ("track", "prod")]
          expectPreferred := true },
        { name := "dyn_custom_cc"
          track := "prod"
          attrs := [("mode", "dyn"), ("nativeObj", "1"), ("ccMatches", "false"), ("track", "prod")]
          expectPreferred := false } ]
    costOrderConstraints := [("dyn_native_dev", "dyn_native_prod")] }

private def sampleDispatchShadowed : TieredDispatchPolicy :=
  TieredDispatchPolicy.stack
    [TieredDispatchPolicy.dropTier "direct_native_dyn"]
    sampleDispatchClean

private def sampleDispatchCostViolated : TieredDispatchPolicy :=
  { sampleDispatchClean with
      tiers :=
        [ { name := "degraded_dev_tier"
            preferred := true
            cost := 120
            requiredAttrs := [("mode", "dyn"), ("track", "dev")] },
          { name := "prod_pch_tier"
            preferred := true
            cost := 98
            requiredAttrs := [("mode", "dyn"), ("track", "prod")] } ] }

#guard sampleDispatchClean.shadowedProfiles.isEmpty == true
#guard sampleDispatchClean.costViolations.isEmpty == true
#guard sampleDispatchShadowed.shadowedProfiles.length == 1
#guard sampleDispatchCostViolated.costViolations.length == 1
#guard (evalTieredDispatchPolicies "clean" [sampleDispatchClean]).isPassed == true
#guard (evalTieredDispatchPolicies "shadowed" [sampleDispatchShadowed]).isPassed == false
#guard (evalTieredDispatchPolicies "violated" [sampleDispatchCostViolated]).isPassed == false
#guard sampleDispatchClean.toQntSpec.invariants.length == 3
#guard sampleDispatchClean.deriveRedTeamMutants.length >= 2

theorem mop_tiered_dispatch_refinement_checked :
    ∀ p ∈ sampleDispatchClean.profiles,
      sampleDispatchClean.evalMop p = sampleDispatchClean.tiers.find? (·.admits p) :=
  fun p _ => sampleDispatchClean.evalMop_eq_find? p

theorem shadowed_dispatch_rejected_in_kernel :
    (evalTieredDispatchPolicies "shadowed" [sampleDispatchShadowed]).isPassed = false := by
  let w : ShadowedProfileWitness :=
    { profileName := "dyn_native_dev", selectedTier := "direct_c_compile", selectedCost := 100 }
  have hSh : w ∈ sampleDispatchShadowed.shadowedProfiles := by
    have hEq : sampleDispatchShadowed.shadowedProfiles = [w] := rfl
    rw [hEq]; exact List.mem_cons_self
  exact evalTieredDispatchPolicies_rejects_shadowed "shadowed" [sampleDispatchShadowed]
    sampleDispatchShadowed w List.mem_cons_self hSh

theorem cost_violation_rejected_in_kernel :
    (evalTieredDispatchPolicies "violated" [sampleDispatchCostViolated]).isPassed = false := by
  let w : CostMonotonicityWitness :=
    { targetProfile := "dyn_native_dev", targetTier := "degraded_dev_tier",
      targetCost := 120, baselineProfile := "dyn_native_prod",
      baselineTier := "prod_pch_tier", baselineCost := 98 }
  have hViol : w ∈ sampleDispatchCostViolated.costViolations := by
    have hEq : sampleDispatchCostViolated.costViolations = [w] := rfl
    rw [hEq]; exact List.mem_cons_self
  exact evalTieredDispatchPolicies_rejects_cost_violation "violated" [sampleDispatchCostViolated]
    sampleDispatchCostViolated w List.mem_cons_self hViol

/-! ## 2. Deferred-Safepoint Under Non-Preemptable Spinlock -/

/-- Verified startup sequence: unlock pre-acquired spinlock, allocate, flush
deferred safepoint at call boundary while unlocked, then re-lock and tail-jump. -/
private def safeStartupBlock : DeferredSafepointBlock :=
  { name := "processor_startup_safe"
    entryLockDepth := 1
    ops :=
      [ .nonAllocWork,
        .releaseSpinlock,
        .heapAlloc,
        .callBoundary,
        .acquireSpinlock,
        .nonAllocWork,
        .tailJump ] }

/-- Subtle compiler-deferral bug: unlock -> alloc -> relock -> tailJump STILL
executes the deferred safepoint AFTER re-lock. -/
private def subtleDeferredBugBlock : DeferredSafepointBlock :=
  DeferredSafepointBlock.stack
    [DeferredSafepointBlock.dropCallBoundaries]
    safeStartupBlock

/-- Original bug: allocate while holding pre-acquired entry spinlock. -/
private def missingUnlockBugBlock : DeferredSafepointBlock :=
  DeferredSafepointBlock.stack
    [DeferredSafepointBlock.dropReleases]
    safeStartupBlock

#guard safeStartupBlock.isSafepointSafe == true
#guard subtleDeferredBugBlock.isSafepointSafe == false
#guard missingUnlockBugBlock.isSafepointSafe == false
#guard safeStartupBlock.toQntSpec.invariants.length == 4
#guard safeStartupBlock.deriveDeadlockMutants.length == 2
#guard (evalSpinlockSafepointAudit "safe" [safeStartupBlock]).isPassed == true
#guard (evalSpinlockSafepointAudit "deferred-bug" [subtleDeferredBugBlock]).isPassed == false
#guard (evalSpinlockSafepointAudit "missing-unlock" [missingUnlockBugBlock]).isPassed == false

theorem subtle_deferred_bug_rejected_in_kernel :
    (evalSpinlockSafepointAudit "deferred-bug" [subtleDeferredBugBlock]).isPassed = false := by
  exact evalSpinlockSafepointAudit_rejects_unsafe_block
    "deferred-bug" [subtleDeferredBugBlock] subtleDeferredBugBlock List.mem_cons_self rfl

theorem held_lock_deadlock_irreversible_in_kernel :
    let s0 : SpinlockBarrierState :=
      { holderLockDepth := 1, holderAtBarrier := false,
        peerSpinningOnLock := false, peerInterruptsDisabled := false, peerAtBarrier := false }
    let sDead := [BarrierActorStep.peerStartSpinNonPreemptable,
                  BarrierActorStep.holderEnterBarrier].foldl stepBarrier s0
    sDead.deadlocked = true ∧
      ∀ tail : List BarrierActorStep, (tail.foldl stepBarrier sDead).deadlocked = true :=
  safepoint_under_lock_reaches_irreversible_deadlock 1 (by omega)

/-! ## 3. Live Host-Source Extraction & Open JSON Prototype Composition -/

private def sampleSafeStartupSrc : String :=
  "(define (startup-proc!)\n" ++
  "  (init-no-alloc! p)\n" ++
  "  (unlock-proc! p)\n" ++
  "  (let ((f (make-floats)))\n" ++
  "    (enable-interrupts!)\n" ++
  "    (lock-proc! p)\n" ++
  "    (tail-sched!)))\n"

private def sampleDeferredBugSrc : String :=
  "(define (startup-proc!)\n" ++
  "  (init-no-alloc! p)\n" ++
  "  (enable-interrupts!)\n" ++
  "  (unlock-proc! p)\n" ++
  "  (let ((f (make-floats)))\n" ++
  "    (lock-proc! p)\n" ++
  "    (tail-sched!)))\n"

private def makeSrcProbe (src : String) : SafepointSourceProbe :=
  { label := "startup-proc-deferred"
    sourceText := src
    functionAnchor := "(define (startup-proc!)"
    windowLines := 15
    entryLockDepth := 1
    releaseToken := "(unlock-proc!"
    allocToken := "(make-floats)"
    callBoundaryToken := "(enable-interrupts!)"
    acquireToken := "(lock-proc!"
    tailJumpToken := "(tail-sched!)" }

/-- Anti-comment-spoofing test: commenting out `(unlock-proc! p)` MUST still
be refuted (prose comments cannot forge a lock release). -/
private def sampleSpoofedCommentSrc : String :=
  "(define (startup-proc!)\n" ++
  "  ;; (unlock-proc! p) -- commented out!\n" ++
  "  (let ((f (make-floats)))\n" ++
  "    (enable-interrupts!)\n" ++
  "    (tail-sched!)))\n"

#guard (evalSpinlockSafepointAudit "src-safe" [] [makeSrcProbe sampleSafeStartupSrc]).isPassed == true
#guard (evalSpinlockSafepointAudit "src-bug" [] [makeSrcProbe sampleDeferredBugSrc]).isPassed == false
#guard (evalSpinlockSafepointAudit "src-spoof" [] [makeSrcProbe sampleSpoofedCommentSrc]).isPassed == false

private def sampleScheduleJson : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "tiered-dispatch", .str "spinlock-safepoint"]),
      ("tieredDispatchPolicies", .arr #[Json.mkObj
        [ ("name", .str "json_dispatch"),
          ("tiers", .arr #[Json.mkObj
            [ ("name", .str "native_tier"),
              ("preferred", .bool true),
              ("cost", Lean.toJson (10 : Nat)),
              ("requiredAttrs", Json.mkObj [("mode", .str "dyn")]) ]]),
          ("profiles", .arr #[Json.mkObj
            [ ("name", .str "p_dyn"),
              ("attrs", Json.mkObj [("mode", .str "dyn")]),
              ("expectPreferred", .bool true) ]]) ]]),
      ("spinlockSafepointBlocks", .arr #[Json.mkObj
        [ ("name", .str "json_startup"),
          ("entryLockDepth", Lean.toJson (1 : Nat)),
          ("ops", .arr #[.str "releaseSpinlock", .str "heapAlloc",
                         .str "callBoundary", .str "acquireSpinlock", .str "tailJump"]) ]]) ]

#guard
  match runJsonPrototypeChain defaultPipeline basePassTarget [sampleScheduleJson] with
  | .ok rep => rep.overallPassed && rep.results.length == 5
  | .error _ => false

#guard
  match (capabilitiesJson).getObjVal? "prototypes" with
  | .ok (.arr xs) =>
      xs.contains (.str "tiered-dispatch") &&
      xs.contains (.str "spinlock-safepoint")
  | _ => false

/-! ## 4. Kernel Axiom Audit (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Business.TieredDispatchPolicy.evalMop_eq_find?
#print axioms LeanPoo.Business.TieredDispatchPolicy.shadowedProfiles_nil_iff
#print axioms LeanPoo.Business.TieredDispatchPolicy.costViolations_nil_iff
#print axioms LeanPoo.Business.stepBarrier_deadlocked_irreversible
#print axioms LeanPoo.Business.safepoint_under_lock_reaches_irreversible_deadlock
#print axioms LeanPoo.Business.zero_lock_depth_never_deadlocked
#print axioms LeanPoo.Challenge.evalTieredDispatchPolicies_rejects_shadowed
#print axioms LeanPoo.Challenge.evalTieredDispatchPolicies_rejects_cost_violation
#print axioms LeanPoo.Challenge.evalSpinlockSafepointAudit_rejects_unsafe_block
#print axioms Tests.ChallengeDispatchAndSafepoint.mop_tiered_dispatch_refinement_checked
#print axioms Tests.ChallengeDispatchAndSafepoint.shadowed_dispatch_rejected_in_kernel
#print axioms Tests.ChallengeDispatchAndSafepoint.cost_violation_rejected_in_kernel
#print axioms Tests.ChallengeDispatchAndSafepoint.subtle_deferred_bug_rejected_in_kernel
#print axioms Tests.ChallengeDispatchAndSafepoint.held_lock_deadlock_irreversible_in_kernel

end Tests.ChallengeDispatchAndSafepoint
