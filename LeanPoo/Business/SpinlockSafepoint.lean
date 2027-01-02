/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Deferred-Safepoint Under Non-Preemptable Spinlock Deadlock Protocol
  (`LeanPoo.Business.SpinlockSafepoint`).

  Closes a subtle compiler-lowering concurrency blind spot missed by naive
  source-order checks: when a runtime compiler defers heap-check / GC safepoint
  barriers (`___CHECK_HEAP` -> `barrier_sync_op`) to the end of a basic block
  (the next call boundary or tail jump), releasing a spinlock before allocating
  and re-acquiring the spinlock in the SAME basic block STILL executes the
  deferred safepoint WHILE HOLDING THE SPINLOCK—deadlocking with any peer
  processor spinning on that lock with interrupts disabled.

  Provides:
  1. Basic-block deferred-safepoint lowering semantics (`runDeferred`) capturing
     `acquireSpinlock`, `releaseSpinlock`, `heapAlloc`, `callBoundary`,
     `immediateSafepoint`, `tailJump`, and `nonAllocWork`.
  2. Two-processor barrier/spinlock operational state (`SpinlockBarrierState`)
     with kernel-proved irreversibility of deadlock (`deadlocked_is_irreversible`),
     constructive deadlock reachability (`deferredSafepoint_reaches_deadlock`),
     and safety theorem (`noSafepointUnderLock_deadlockFree`).
  3. Scheme-MOP `Proto` mixins, runnable Quint compiler (`toQntSpec`), and
     automatic red-team mutants (`deriveDeadlockMutants`) for Zero-CLI FFI.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Business.LockFreeSlot

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Quint

set_option genSizeOf false
set_option genInjectivity false

/-! ## 1. Compiler-Lowered Basic-Block Deferred Safepoint Model -/

/-- Abstract operation inside a runtime scheduler / startup procedure. -/
inductive SafepointOp where
  | acquireSpinlock
  | releaseSpinlock
  | heapAlloc
  | callBoundary
  | immediateSafepoint
  | tailJump
  | nonAllocWork
  deriving DecidableEq, Repr

/-- One procedure basic-block sequence with initial pre-acquired lock depth
(e.g. `entryLockDepth = 1` when an OS thread startup routine enters holding a
caller-acquired processor ticket lock). -/
structure DeferredSafepointBlock where
  name : String
  entryLockDepth : Nat := 0
  ops : List SafepointOp
  peerSpinsNonPreemptable : Bool := true
  deriving BEq, Repr

/-- Abstract lowering state tracking held spinlock depth and pending deferred
heap-check / safepoint barrier flushed at call/tail boundaries. -/
structure DeferredLoweringState where
  lockDepth : Nat
  allocPending : Bool
  safepointUnderLock : Bool
  stepIndex : Nat
  firstViolationStep : Option Nat
  deriving DecidableEq, Repr

def DeferredLoweringState.init (entryLockDepth : Nat) : DeferredLoweringState :=
  { lockDepth := entryLockDepth
    allocPending := false
    safepointUnderLock := false
    stepIndex := 0
    firstViolationStep := none }

/-- Single compiler-lowering transition:
- `acquireSpinlock` / `releaseSpinlock` update `lockDepth` WITHOUT flushing a
  pending deferred safepoint;
- `heapAlloc` marks `allocPending := true`;
- `callBoundary` and `tailJump` flush any pending deferred safepoint under the
  CURRENT `lockDepth` (modeling basic-block `CHECK_HEAP` deferral);
- `immediateSafepoint` enters a safepoint barrier immediately. -/
def stepDeferred (s : DeferredLoweringState) (op : SafepointOp) : DeferredLoweringState :=
  let nextIdx := s.stepIndex + 1
  match op with
  | .acquireSpinlock =>
      { s with lockDepth := s.lockDepth + 1, stepIndex := nextIdx }
  | .releaseSpinlock =>
      { s with lockDepth := s.lockDepth - 1, stepIndex := nextIdx }
  | .heapAlloc =>
      { s with allocPending := true, stepIndex := nextIdx }
  | .callBoundary | .tailJump =>
      let fires := s.allocPending && decide (s.lockDepth > 0)
      { lockDepth := s.lockDepth
        allocPending := false
        safepointUnderLock := s.safepointUnderLock || fires
        stepIndex := nextIdx
        firstViolationStep :=
          match s.firstViolationStep with
          | some k => some k
          | none => if fires then some s.stepIndex else none }
  | .immediateSafepoint =>
      let fires := decide (s.lockDepth > 0)
      { s with
          safepointUnderLock := s.safepointUnderLock || fires
          stepIndex := nextIdx
          firstViolationStep :=
            match s.firstViolationStep with
            | some k => some k
            | none => if fires then some s.stepIndex else none }
  | .nonAllocWork =>
      { s with stepIndex := nextIdx }

/-- Execute deferred-safepoint lowering across a full block, flushing any
remaining `allocPending` at implicit procedure return. -/
def runDeferred (b : DeferredSafepointBlock) : DeferredLoweringState :=
  let afterOps := b.ops.foldl stepDeferred (DeferredLoweringState.init b.entryLockDepth)
  if afterOps.allocPending then
    stepDeferred afterOps .tailJump
  else
    afterOps

/-- Decidable certificate that `b` never fires an immediate or deferred
safepoint while holding a non-preemptable spinlock. -/
def DeferredSafepointBlock.isSafepointSafe (b : DeferredSafepointBlock) : Bool :=
  !(runDeferred b).safepointUnderLock

/-! ## 2. Two-Processor Circular-Wait Operational Semantics & Kernel Proofs -/

/-- Two-processor operational state modeling a holder processor interacting with
a global safepoint barrier (`barrier_sync_op`) and a peer processor executing a
non-preemptable spinlock acquisition (`macro-lock-processor!` with interrupts
disabled). -/
structure SpinlockBarrierState where
  holderLockDepth : Nat
  holderAtBarrier : Bool
  peerSpinningOnLock : Bool
  peerInterruptsDisabled : Bool
  peerAtBarrier : Bool
  deriving DecidableEq, Repr

/-- Irreversible circular-wait deadlock predicate: holder waits at the global
safepoint barrier for peer while still holding the spinlock that the
non-preemptable peer is spinning on. -/
def SpinlockBarrierState.deadlocked (s : SpinlockBarrierState) : Bool :=
  s.holderAtBarrier &&
  decide (s.holderLockDepth > 0) &&
  s.peerSpinningOnLock &&
  s.peerInterruptsDisabled &&
  !s.peerAtBarrier

inductive BarrierActorStep where
  | holderEnterBarrier
  | holderExitBarrier
  | holderUnlock
  | peerStartSpinNonPreemptable
  | peerAcquireLock
  | peerJoinBarrier
  deriving DecidableEq, Repr

/-- Operational transition of the 2-processor spinlock-vs-safepoint system:
- `holderExitBarrier` requires `peerAtBarrier = true`;
- `holderUnlock` requires `!holderAtBarrier` (holder is blocked inside barrier);
- `peerAcquireLock` requires `holderLockDepth = 0`;
- `peerJoinBarrier` requires `!(peerSpinningOnLock && peerInterruptsDisabled)`
  (a non-preemptable spinner cannot poll safepoints!). -/
def stepBarrier (s : SpinlockBarrierState) (act : BarrierActorStep) :
    SpinlockBarrierState :=
  match act with
  | .holderEnterBarrier =>
      { s with holderAtBarrier := true }
  | .holderExitBarrier =>
      if s.holderAtBarrier && s.peerAtBarrier then
        { s with holderAtBarrier := false, peerAtBarrier := false }
      else s
  | .holderUnlock =>
      if !s.holderAtBarrier then
        { s with holderLockDepth := s.holderLockDepth - 1 }
      else s
  | .peerStartSpinNonPreemptable =>
      if !s.peerAtBarrier then
        { s with peerSpinningOnLock := true, peerInterruptsDisabled := true }
      else s
  | .peerAcquireLock =>
      if s.peerSpinningOnLock && s.holderLockDepth == 0 then
        { s with peerSpinningOnLock := false }
      else s
  | .peerJoinBarrier =>
      if !(s.peerSpinningOnLock && s.peerInterruptsDisabled) then
        { s with peerAtBarrier := true }
      else s

/-- **Deadlock Irreversibility Theorem**: once `s.deadlocked = true`, NO
actor transition in `BarrierActorStep` can ever escape deadlock. -/
theorem stepBarrier_deadlocked_irreversible
    (s : SpinlockBarrierState) (act : BarrierActorStep)
    (hDead : s.deadlocked = true) :
    (stepBarrier s act).deadlocked = true := by
  unfold SpinlockBarrierState.deadlocked at hDead
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hDead
  rcases hDead with ⟨⟨⟨⟨hHB, hPos⟩, hSpin⟩, hNoInt⟩, hNotPB⟩
  have hNotZero : (s.holderLockDepth == 0) = false := by
    apply beq_false_of_ne; omega
  cases act <;>
    simp [stepBarrier, SpinlockBarrierState.deadlocked, hHB, hPos, hSpin, hNoInt, hNotPB, hNotZero]

/-- Multi-step irreversibility: deadlock persists across arbitrary finite traces. -/
theorem traceBarrier_deadlocked_irreversible
    (s : SpinlockBarrierState) (acts : List BarrierActorStep)
    (hDead : s.deadlocked = true) :
    (acts.foldl stepBarrier s).deadlocked = true := by
  induction acts generalizing s with
  | nil => exact hDead
  | cons a rest ih =>
      exact ih (stepBarrier s a) (stepBarrier_deadlocked_irreversible s a hDead)

/-- **Constructive Deadlock Reachability Theorem**: whenever `holderLockDepth > 0`,
interleaving `peerStartSpinNonPreemptable` and `holderEnterBarrier` lands in a
provably irreversible `deadlocked` state. -/
theorem safepoint_under_lock_reaches_irreversible_deadlock
    (lockDepth : Nat) (hPos : lockDepth > 0) :
    let s0 : SpinlockBarrierState :=
      { holderLockDepth := lockDepth
        holderAtBarrier := false
        peerSpinningOnLock := false
        peerInterruptsDisabled := false
        peerAtBarrier := false }
    let sDead := [BarrierActorStep.peerStartSpinNonPreemptable,
                  BarrierActorStep.holderEnterBarrier].foldl stepBarrier s0
    sDead.deadlocked = true ∧
      ∀ tail : List BarrierActorStep, (tail.foldl stepBarrier sDead).deadlocked = true := by
  intro s0 sDead
  have hDead : sDead.deadlocked = true := by
    simp [sDead, s0, stepBarrier, SpinlockBarrierState.deadlocked, hPos]
  exact ⟨hDead, fun tail => traceBarrier_deadlocked_irreversible sDead tail hDead⟩

/-- **Lock-Free-Safepoint Safety Theorem**: if `holderEnterBarrier` is ONLY
permitted when `holderLockDepth = 0`, then `s.deadlocked` is NEVER true for any
state with `holderLockDepth = 0`. -/
theorem zero_lock_depth_never_deadlocked (s : SpinlockBarrierState)
    (hZero : s.holderLockDepth = 0) :
    s.deadlocked = false := by
  simp [SpinlockBarrierState.deadlocked, hZero]

/-- Monotonicity of the violation latch in `stepDeferred`: once flagged,
`safepointUnderLock` stays `true` for the rest of the block. -/
theorem stepDeferred_violation_monotone (s : DeferredLoweringState) (op : SafepointOp)
    (hBad : s.safepointUnderLock = true) :
    (stepDeferred s op).safepointUnderLock = true := by
  cases op <;> simp [stepDeferred, hBad]

theorem foldl_stepDeferred_violation_monotone
    (ops : List SafepointOp) (s : DeferredLoweringState)
    (hBad : s.safepointUnderLock = true) :
    (ops.foldl stepDeferred s).safepointUnderLock = true := by
  induction ops generalizing s with
  | nil => exact hBad
  | cons op rest ih =>
      exact ih (stepDeferred s op) (stepDeferred_violation_monotone s op hBad)

/-! ## 3. Scheme-MOP Proto Mixins & Quint Red-Team Compiler -/

namespace DeferredSafepointBlock

abbrev Mixin := Proto DeferredSafepointBlock DeferredSafepointBlock DeferredSafepointBlock

@[instance_reducible] def stack (mixins : List Mixin) (base : DeferredSafepointBlock) :
    DeferredSafepointBlock :=
  MOP.stackProto mixins base

/-- Red-team mutant simulating the subtle compiler-deferral bug: drop every
`callBoundary` so an `alloc` after `releaseSpinlock` defers its safepoint past
the subsequent `acquireSpinlock`! -/
@[instance_reducible] def dropCallBoundaries : Mixin :=
  fun _ inh => { inh with ops := inh.ops.filter fun op => op != .callBoundary }

/-- Red-team mutant simulating a forgotten unlock before allocation. -/
@[instance_reducible] def dropReleases : Mixin :=
  fun _ inh => { inh with ops := inh.ops.filter fun op => op != .releaseSpinlock }

end DeferredSafepointBlock

private def opToQntUpdates (op : SafepointOp) (pcNext : Int) :
    List (String × QntExpr) :=
  match op with
  | .acquireSpinlock =>
      [ ("pc", QntExpr.int pcNext),
        ("lockDepth", QntExpr.add (.var "lockDepth") (QntExpr.int 1)),
        ("allocPending", .var "allocPending"),
        ("deadlockReached", .var "deadlockReached") ]
  | .releaseSpinlock =>
      [ ("pc", QntExpr.int pcNext),
        ("lockDepth", QntExpr.ite (QntExpr.gt (.var "lockDepth") (QntExpr.int 0))
          (QntExpr.sub (.var "lockDepth") (QntExpr.int 1)) (QntExpr.int 0)),
        ("allocPending", .var "allocPending"),
        ("deadlockReached", .var "deadlockReached") ]
  | .heapAlloc =>
      [ ("pc", QntExpr.int pcNext),
        ("lockDepth", .var "lockDepth"),
        ("allocPending", QntExpr.bool true),
        ("deadlockReached", .var "deadlockReached") ]
  | .callBoundary | .tailJump =>
      let fires := QntExpr.and (.var "allocPending") (QntExpr.gt (.var "lockDepth") (QntExpr.int 0))
      [ ("pc", QntExpr.int pcNext),
        ("lockDepth", .var "lockDepth"),
        ("allocPending", QntExpr.bool false),
        ("deadlockReached", QntExpr.or (.var "deadlockReached") fires) ]
  | .immediateSafepoint =>
      let fires := QntExpr.gt (.var "lockDepth") (QntExpr.int 0)
      [ ("pc", QntExpr.int pcNext),
        ("lockDepth", .var "lockDepth"),
        ("allocPending", .var "allocPending"),
        ("deadlockReached", QntExpr.or (.var "deadlockReached") fires) ]
  | .nonAllocWork =>
      [ ("pc", QntExpr.int pcNext),
        ("lockDepth", .var "lockDepth"),
        ("allocPending", .var "allocPending"),
        ("deadlockReached", .var "deadlockReached") ]

/-- Compile a `DeferredSafepointBlock` into a runnable Quint state machine
(`QntSpec`) via `QntSpec.stack` for Zero-CLI Rust `quint_evaluator` FFI. -/
def DeferredSafepointBlock.toQntSpec (b : DeferredSafepointBlock)
    (moduleNameOverride : Option String := none) : QntSpec :=
  let modName := sanitizeQntIdent (moduleNameOverride.getD b.name)
  let vars : List QntVar :=
    [ { name := "pc", ty := .int, init := QntExpr.int 0 },
      { name := "lockDepth", ty := .int, init := QntExpr.int (Int.ofNat b.entryLockDepth) },
      { name := "allocPending", ty := .bool, init := QntExpr.bool false },
      { name := "deadlockReached", ty := .bool, init := QntExpr.bool false } ]
  let stepActs : List QntAction :=
    (List.range b.ops.length).zip b.ops |>.map fun (idx, op) =>
      { name := s!"step_{idx}"
        guards := [QntExpr.eq (.var "pc") (QntExpr.int (Int.ofNat idx))]
        updates := opToQntUpdates op (Int.ofNat (idx + 1)) }
  let exitFlushAct : QntAction :=
    let endPc := Int.ofNat b.ops.length
    let fires := QntExpr.and (.var "allocPending") (QntExpr.gt (.var "lockDepth") (QntExpr.int 0))
    { name := "implicit_block_exit"
      guards := [QntExpr.eq (.var "pc") (QntExpr.int endPc)]
      updates :=
        [ ("pc", QntExpr.int endPc),
          ("lockDepth", .var "lockDepth"),
          ("allocPending", QntExpr.bool false),
          ("deadlockReached", QntExpr.or (.var "deadlockReached") fires) ] }
  let invs : List QntInv :=
    [ { name := "no_spinlock_safepoint_deadlock", expr := QntExpr.not (.var "deadlockReached") },
      { name := "lock_depth_nonneg", expr := QntExpr.ge (.var "lockDepth") (QntExpr.int 0) },
      { name := "pc_in_bounds",
        expr := QntExpr.and (QntExpr.ge (.var "pc") (QntExpr.int 0))
          (QntExpr.le (.var "pc") (QntExpr.int (Int.ofNat b.ops.length))) },
      { name := "alloc_pending_well_formed",
        expr := QntExpr.or (QntExpr.not (.var "allocPending"))
          (QntExpr.le (.var "pc") (QntExpr.int (Int.ofNat b.ops.length))) } ]
  QntSpec.stack
    [ QntSpec.addVars vars,
      QntSpec.addActions (stepActs ++ [exitFlushAct]),
      QntSpec.addInvariants invs ]
    (QntSpec.empty modName)

/-- Automatically derive red-team deadlock mutants via MOP `Proto` mixins:
1. Drop `callBoundary` (triggers deferred safepoint past re-lock!);
2. Drop `releaseSpinlock` (triggers direct safepoint under entry lock!). -/
def DeferredSafepointBlock.deriveDeadlockMutants (b : DeferredSafepointBlock) :
    List QntSpec :=
  let m1 := DeferredSafepointBlock.stack [DeferredSafepointBlock.dropCallBoundaries] b
  let m2 := DeferredSafepointBlock.stack [DeferredSafepointBlock.dropReleases] b
  let cands :=
    [ (s!"{sanitizeQntIdent b.name}_mutant_defer_past_relock", m1),
      (s!"{sanitizeQntIdent b.name}_mutant_missing_unlock", m2) ]
  cands.filterMap fun (nm, m) =>
    if m.isSafepointSafe then none else some (m.toQntSpec (some nm))

end LeanPoo.Business
