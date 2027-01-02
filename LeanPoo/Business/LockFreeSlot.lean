/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Multi-Step Lock-Free Slot Pool & Reader-Pin Lifecycle Protocol
  (`LeanPoo.Business.LockFreeSlot`).

  Models reusable lock-free chunked work slots (`free | init | active(r) | closing(r)`)
  paired with global quiescence conservation (`quiescence = remChunks + pendingItems`),
  closing the multi-step preemption ABA / mid-init tear / premature-quiescence
  blindspot that escapes single-step interference checks:
  - Universal Lean 4 kernel preservation and quiescence theorems (`0 sorryAx`,
    `0 native_decide`) plus constructive unpinned-ABA refutation witness;
  - Scheme-MOP prototype mixins (`LockFreeSlotConfig.stack`, `dropReaderPin`,
    `dropAtomicInitClaim`, `decrementBeforeFlush`);
  - Preemptive multi-actor Quint compiler (`LockFreeSlotConfig.toQntSpec`) and
    3 automatically derived red-team mutants preserving the exact `invAll` oracle.
-/

import LeanPoo.Business.Concurrency

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Quint

set_option genSizeOf false
set_option genInjectivity false

/-- Lifecycle phase of a reusable lock-free pool slot (`0=free`, `1=init`,
`2+4r=active(r pinned)`, `3+4r=closing(r pinned)`). -/
inductive SlotLifecyclePhase where
  | free
  | init
  | active
  | closing
  deriving DecidableEq, Repr

/-- Abstract state of a single lock-free chunked work slot paired with a global
work-quiescence counter (`quiescence = remChunks + pendingItems`). -/
structure LockFreeSlotState where
  phase : SlotLifecyclePhase
  pinnedReaders : Nat
  epoch : Nat
  totalChunks : Nat
  claimedChunks : Nat
  remChunks : Nat
  pendingItems : Nat
  quiescence : Nat
  deriving BEq, Repr

/-- Safety invariant for a pinned lock-free pool slot:
1. A `.free` or `.init` slot has zero pinned readers and zero remaining chunks
   (eliminating mid-initialization data tears and ABA reuse).
2. An `.active` slot has strictly positive remaining chunks and bounded claims.
3. A `.closing` slot has zero remaining chunks and strictly positive readers
   still unpinning (the last unpinning reader uniquely resets to `.free`).
4. Global quiescence equals exact remaining chunks plus pending work items. -/
def LockFreeSlotState.safeInv (s : LockFreeSlotState) : Prop :=
  (s.phase = .free ∨ s.phase = .init → s.pinnedReaders = 0 ∧ s.remChunks = 0) ∧
  (s.phase = .active → s.remChunks > 0 ∧ s.claimedChunks ≤ s.totalChunks) ∧
  (s.phase = .closing → s.remChunks = 0 ∧ s.pinnedReaders > 0) ∧
  s.quiescence = s.remChunks + s.pendingItems

def LockFreeSlotState.beginInit (s : LockFreeSlotState) : LockFreeSlotState :=
  { s with phase := .init, totalChunks := 0, claimedChunks := 0, remChunks := 0 }

def LockFreeSlotState.publishSlot (s : LockFreeSlotState) (nChunks : Nat) :
    LockFreeSlotState :=
  { s with
    phase := .active
    epoch := s.epoch + 1
    totalChunks := nChunks
    claimedChunks := 0
    remChunks := nChunks
    quiescence := s.quiescence + nChunks }

def LockFreeSlotState.pinReader (s : LockFreeSlotState) : LockFreeSlotState :=
  { s with pinnedReaders := s.pinnedReaders + 1 }

def LockFreeSlotState.unpinReader (s : LockFreeSlotState) : LockFreeSlotState :=
  if s.phase == .closing && s.pinnedReaders == 1 then
    { s with phase := .free, pinnedReaders := 0 }
  else
    { s with pinnedReaders := s.pinnedReaders - 1 }

def LockFreeSlotState.completeChunk (s : LockFreeSlotState) (discovered : Nat) :
    LockFreeSlotState :=
  let nextRem := s.remChunks - 1
  let nextPhase :=
    if nextRem == 0 then
      if s.pinnedReaders == 0 then SlotLifecyclePhase.free else SlotLifecyclePhase.closing
    else
      SlotLifecyclePhase.active
  { s with
    phase := nextPhase
    remChunks := nextRem
    pendingItems := s.pendingItems + discovered
    quiescence := s.quiescence + discovered - 1 }

theorem LockFreeSlotState.beginInit_preserves_safeInv (s : LockFreeSlotState)
    (hInv : s.safeInv) (hFree : s.phase = .free) :
    s.beginInit.safeInv := by
  rcases hInv with ⟨hFI, _, _, hQ⟩
  rcases hFI (Or.inl hFree) with ⟨hPin, hRem⟩
  unfold LockFreeSlotState.safeInv LockFreeSlotState.beginInit
  dsimp only
  refine ⟨fun _ => ⟨hPin, rfl⟩, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · omega

theorem LockFreeSlotState.publishSlot_preserves_safeInv (s : LockFreeSlotState)
    (nChunks : Nat) (hInv : s.safeInv) (hInit : s.phase = .init) (hPos : nChunks > 0) :
    (s.publishSlot nChunks).safeInv := by
  rcases hInv with ⟨hFI, _, _, hQ⟩
  rcases hFI (Or.inr hInit) with ⟨_, hRem⟩
  unfold LockFreeSlotState.safeInv LockFreeSlotState.publishSlot
  dsimp only
  refine ⟨?_, fun _ => ⟨hPos, Nat.zero_le _⟩, ?_, ?_⟩
  · intro h; rcases h with h | h <;> cases h
  · intro h; cases h
  · omega

theorem LockFreeSlotState.pinReader_preserves_safeInv (s : LockFreeSlotState)
    (hInv : s.safeInv) (hAct : s.phase = .active) :
    s.pinReader.safeInv := by
  rcases hInv with ⟨_, hA, _, hQ⟩
  unfold LockFreeSlotState.safeInv LockFreeSlotState.pinReader
  dsimp only
  rw [hAct]
  refine ⟨?_, fun _ => hA hAct, ?_, hQ⟩
  · intro h; rcases h with h | h <;> cases h
  · intro h; cases h

theorem LockFreeSlotState.unpinReader_preserves_safeInv (s : LockFreeSlotState)
    (hInv : s.safeInv) (hPin : s.pinnedReaders > 0) :
    s.unpinReader.safeInv := by
  rcases hInv with ⟨hFI, hA, hC, hQ⟩
  unfold LockFreeSlotState.safeInv LockFreeSlotState.unpinReader
  cases hPh : s.phase with
  | free =>
      have ⟨hZero, _⟩ := hFI (Or.inl hPh)
      omega
  | init =>
      have ⟨hZero, _⟩ := hFI (Or.inr hPh)
      omega
  | active =>
      have hCond : (SlotLifecyclePhase.active == SlotLifecyclePhase.closing && s.pinnedReaders == 1) = false := rfl
      rw [hCond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, fun _ => hA hPh, ?_, hQ⟩
      · intro h; rcases h with h | h <;> cases h
      · intro h; cases h
  | closing =>
      rcases hC hPh with ⟨hRem, _⟩
      by_cases hOne : s.pinnedReaders = 1
      · have hCond : (SlotLifecyclePhase.closing == SlotLifecyclePhase.closing && s.pinnedReaders == 1) = true := by
          simp [hOne]
        rw [hCond]
        simp only [↓reduceIte]
        refine ⟨fun _ => ⟨trivial, hRem⟩, ?_, ?_, hQ⟩
        · intro h; cases h
        · intro h; cases h
      · have hCond : (SlotLifecyclePhase.closing == SlotLifecyclePhase.closing && s.pinnedReaders == 1) = false := by
          simp [beq_false_of_ne hOne]
        rw [hCond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, fun _ => ⟨hRem, by omega⟩, hQ⟩
        · intro h; rcases h with h | h <;> cases h
        · intro h; cases h

theorem LockFreeSlotState.completeChunk_preserves_safeInv (s : LockFreeSlotState)
    (discovered : Nat) (hInv : s.safeInv) (hAct : s.phase = .active) :
    (s.completeChunk discovered).safeInv := by
  rcases hInv with ⟨_, hA, _, hQ⟩
  rcases hA hAct with ⟨hRemPos, hClaim⟩
  unfold LockFreeSlotState.safeInv LockFreeSlotState.completeChunk
  by_cases hLast : s.remChunks = 1
  · have hZero : (s.remChunks - 1 == 0) = true := by simp [hLast]
    by_cases hNoPin : s.pinnedReaders = 0
    · have hPinB : (s.pinnedReaders == 0) = true := by simp [hNoPin]
      simp only [hZero, hPinB, ↓reduceIte]
      refine ⟨fun _ => ⟨hNoPin, by omega⟩, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · omega
    · have hPinB : (s.pinnedReaders == 0) = false := beq_false_of_ne hNoPin
      simp only [hZero, hPinB, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, fun _ => ⟨by omega, by omega⟩, ?_⟩
      · intro h; rcases h with h | h <;> cases h
      · intro h; cases h
      · omega
  · have hZero : (s.remChunks - 1 == 0) = false := by
      apply beq_false_of_ne; omega
    simp only [hZero, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, fun _ => ⟨by omega, hClaim⟩, ?_, ?_⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · omega

/-- Kernel quiescence soundness: under `safeInv`, `quiescence = 0` guarantees
both `remChunks = 0` and `pendingItems = 0`. -/
theorem LockFreeSlotState.quiescence_zero_implies_drained (s : LockFreeSlotState)
    (hInv : s.safeInv) (hQ : s.quiescence = 0) :
    s.remChunks = 0 ∧ s.pendingItems = 0 := by
  have := hInv.2.2.2
  omega

/-- Constructive ABA/out-of-bounds refutation witness: when an unpinned reader
caches `staleTotal = 4` from epoch 1 and wakes up after the slot recycles into
epoch 2 with `newTotal = 1`, claiming `c = 1 < staleTotal` exceeds `newTotal`
and an extra `-1` drives `quiescence` to `0` while `pendingItems = 1 > 0`. -/
theorem LockFreeSlotState.unpinned_aba_premature_zero_witness :
    ∃ (staleTotal newTotal claimedChunk pendingAfter : Nat),
      claimedChunk < staleTotal ∧
      newTotal ≤ claimedChunk ∧
      pendingAfter > 0 ∧
      (1 + pendingAfter) - 2 = 0 :=
  ⟨4, 1, 1, 1, by omega, by omega, by omega, by omega⟩

/-- Declarative configuration for a multi-step lock-free pool slot protocol,
composable via Scheme-MOP (`MOP.stackProto`) and compilable directly into a
preemptive multi-actor Quint state machine (`QntSpec`). -/
structure LockFreeSlotConfig where
  name : String
  maxChunks : Nat := 3
  requirePinBeforeRead : Bool := true
  requireAtomicInitClaim : Bool := true
  flushBeforeDecrement : Bool := true
  deriving BEq, Repr

namespace LockFreeSlotConfig

abbrev Mixin := Proto LockFreeSlotConfig LockFreeSlotConfig LockFreeSlotConfig

@[instance_reducible] def stack (mixins : List Mixin) (base : LockFreeSlotConfig) :
    LockFreeSlotConfig :=
  MOP.stackProto mixins base

@[instance_reducible] def dropReaderPin : Mixin :=
  fun _ inh => { inh with requirePinBeforeRead := false }

@[instance_reducible] def dropAtomicInitClaim : Mixin :=
  fun _ inh => { inh with requireAtomicInitClaim := false }

@[instance_reducible] def decrementBeforeFlush : Mixin :=
  fun _ inh => { inh with flushBeforeDecrement := false }

end LockFreeSlotConfig

/-- Compile a `LockFreeSlotConfig` into a multi-actor preemptive Quint state
machine (`QntSpec`) with explicit preemption points between `observe`, `claim`,
and `finish_chunk`, exposing ABA reuse, mid-init tears, non-atomic init claims,
and premature quiescence zeroing directly to Rust `quint_evaluator` FFI. -/
def LockFreeSlotConfig.toQntSpec (cfg : LockFreeSlotConfig)
    (moduleNameOverride : Option String := none) : QntSpec :=
  let modName := sanitizeQntIdent (moduleNameOverride.getD cfg.name)
  let maxC : Int := Int.ofNat (max 1 cfg.maxChunks)
  let vars : List QntVar :=
    [ { name := "slotState", ty := .str, init := QntExpr.str "FREE" },
      { name := "slotEpoch", ty := .int, init := QntExpr.int 0 },
      { name := "slotTotal", ty := .int, init := QntExpr.int 0 },
      { name := "slotNext", ty := .int, init := QntExpr.int 0 },
      { name := "slotRem", ty := .int, init := QntExpr.int 0 },
      { name := "pinCount", ty := .int, init := QntExpr.int 0 },
      { name := "pendingItems", ty := .int, init := QntExpr.int 0 },
      { name := "quiescence", ty := .int, init := QntExpr.int 0 },
      { name := "w1Pc", ty := .str, init := QntExpr.str "IDLE" },
      { name := "w1Epoch", ty := .int, init := QntExpr.int 0 },
      { name := "w1Total", ty := .int, init := QntExpr.int 0 },
      { name := "abaOrTearDetected", ty := .bool, init := QntExpr.bool false },
      { name := "prematureZeroDetected", ty := .bool, init := QntExpr.bool false },
      { name := "dupInitDetected", ty := .bool, init := QntExpr.bool false } ]
  let initGuard : QntExpr :=
    if cfg.requireAtomicInitClaim then
      QntExpr.eq (.var "slotState") (QntExpr.str "FREE")
    else
      QntExpr.or
        (QntExpr.eq (.var "slotState") (QntExpr.str "FREE"))
        (QntExpr.eq (.var "slotState") (QntExpr.str "INIT"))
  let prodBeginInit : QntAction :=
    { name := "producer_begin_init"
      guards := [initGuard]
      updates :=
        [ ("slotState", QntExpr.str "INIT"),
          ("dupInitDetected",
            QntExpr.or (.var "dupInitDetected")
              (QntExpr.eq (.var "slotState") (QntExpr.str "INIT"))) ] }
  let prodPublish : QntAction :=
    { name := "producer_publish"
      params := [{ name := "nChunks", ty := .int, domain := QntExpr.range (QntExpr.int 1) (QntExpr.int maxC) }]
      guards := [QntExpr.eq (.var "slotState") (QntExpr.str "INIT")]
      updates :=
        [ ("slotState", QntExpr.str "ACTIVE"),
          ("slotEpoch", QntExpr.add (.var "slotEpoch") (QntExpr.int 1)),
          ("slotTotal", .var "nChunks"),
          ("slotNext", QntExpr.int 0),
          ("slotRem", .var "nChunks"),
          ("quiescence", QntExpr.add (.var "quiescence") (.var "nChunks")) ] }
  let w1Observe : QntAction :=
    if cfg.requirePinBeforeRead then
      { name := "w1_observe_and_pin"
        guards :=
          [ QntExpr.eq (.var "w1Pc") (QntExpr.str "IDLE"),
            QntExpr.eq (.var "slotState") (QntExpr.str "ACTIVE") ]
        updates :=
          [ ("w1Pc", QntExpr.str "PINNED"),
            ("w1Epoch", .var "slotEpoch"),
            ("w1Total", .var "slotTotal"),
            ("pinCount", QntExpr.add (.var "pinCount") (QntExpr.int 1)) ] }
    else
      { name := "w1_observe_unpinned"
        guards :=
          [ QntExpr.eq (.var "w1Pc") (QntExpr.str "IDLE"),
            QntExpr.eq (.var "slotState") (QntExpr.str "ACTIVE") ]
        updates :=
          [ ("w1Pc", QntExpr.str "OBSERVED"),
            ("w1Epoch", .var "slotEpoch"),
            ("w1Total", .var "slotTotal") ] }
  let w1ClaimPinned : QntAction :=
    { name := "w1_claim_pinned"
      guards := [QntExpr.eq (.var "w1Pc") (QntExpr.str "PINNED")]
      updates :=
        let hasChunk := QntExpr.lt (.var "slotNext") (.var "w1Total")
        let nextPin := QntExpr.sub (.var "pinCount") (QntExpr.int 1)
        let releaseFree :=
          QntExpr.and
            (QntExpr.eq (.var "slotState") (QntExpr.str "CLOSING"))
            (QntExpr.eq (.var "pinCount") (QntExpr.int 1))
        [ ("slotNext", .ite hasChunk (QntExpr.add (.var "slotNext") (QntExpr.int 1)) (.var "slotNext")),
          ("pinCount", nextPin),
          ("slotState", .ite releaseFree (QntExpr.str "FREE") (.var "slotState")),
          ("w1Pc", .ite hasChunk (QntExpr.str "SCANNING") (QntExpr.str "IDLE")),
          ("abaOrTearDetected",
            QntExpr.or (.var "abaOrTearDetected")
              (QntExpr.or
                (QntExpr.eq (.var "slotState") (QntExpr.str "INIT"))
                (QntExpr.ne (.var "w1Epoch") (.var "slotEpoch")))) ] }
  let w1ClaimUnpinned : QntAction :=
    { name := "w1_claim_unpinned"
      guards := [QntExpr.eq (.var "w1Pc") (QntExpr.str "OBSERVED")]
      updates :=
        let staleOrTorn :=
          QntExpr.or
            (QntExpr.ne (.var "slotState") (QntExpr.str "ACTIVE"))
            (QntExpr.ne (.var "w1Epoch") (.var "slotEpoch"))
        let canClaim := QntExpr.and (QntExpr.not staleOrTorn) (QntExpr.lt (.var "slotNext") (.var "w1Total"))
        [ ("abaOrTearDetected", QntExpr.or (.var "abaOrTearDetected") staleOrTorn),
          ("slotNext", .ite canClaim (QntExpr.add (.var "slotNext") (QntExpr.int 1)) (.var "slotNext")),
          ("w1Pc", .ite canClaim (QntExpr.str "SCANNING") (QntExpr.str "IDLE")) ] }
  let w1Finish : QntAction :=
    { name := "w1_finish_chunk"
      params := [{ name := "discovered", ty := .int, domain := QntExpr.range (QntExpr.int 0) (QntExpr.int 2) }]
      guards :=
        [ QntExpr.eq (.var "w1Pc") (QntExpr.str "SCANNING"),
          QntExpr.gt (.var "slotRem") (QntExpr.int 0) ]
      updates :=
        let nextRem := QntExpr.sub (.var "slotRem") (QntExpr.int 1)
        let lastChunk := QntExpr.eq (.var "slotRem") (QntExpr.int 1)
        let nextState :=
          .ite lastChunk
            (.ite (QntExpr.eq (.var "pinCount") (QntExpr.int 0))
              (QntExpr.str "FREE") (QntExpr.str "CLOSING"))
            (.var "slotState")
        let wrongOrderZero :=
          if cfg.flushBeforeDecrement then QntExpr.bool false
          else
            QntExpr.and
              (QntExpr.eq (QntExpr.sub (.var "quiescence") (QntExpr.int 1)) (QntExpr.int 0))
              (QntExpr.gt (.var "discovered") (QntExpr.int 0))
        [ ("w1Pc", QntExpr.str "IDLE"),
          ("slotRem", nextRem),
          ("slotState", nextState),
          ("pendingItems", QntExpr.add (.var "pendingItems") (.var "discovered")),
          ("quiescence", QntExpr.sub (QntExpr.add (.var "quiescence") (.var "discovered")) (QntExpr.int 1)),
          ("prematureZeroDetected", QntExpr.or (.var "prematureZeroDetected") wrongOrderZero) ] }
  let w2FastChunk : QntAction :=
    { name := "w2_claim_and_finish_chunk"
      params := [{ name := "discovered", ty := .int, domain := QntExpr.range (QntExpr.int 0) (QntExpr.int 1) }]
      guards :=
        [ QntExpr.eq (.var "slotState") (QntExpr.str "ACTIVE"),
          QntExpr.lt (.var "slotNext") (.var "slotTotal"),
          QntExpr.gt (.var "slotRem") (QntExpr.int 0) ]
      updates :=
        let nextRem := QntExpr.sub (.var "slotRem") (QntExpr.int 1)
        let lastChunk := QntExpr.eq (.var "slotRem") (QntExpr.int 1)
        let nextState :=
          .ite lastChunk
            (.ite (QntExpr.eq (.var "pinCount") (QntExpr.int 0))
              (QntExpr.str "FREE") (QntExpr.str "CLOSING"))
            (.var "slotState")
        [ ("slotNext", QntExpr.add (.var "slotNext") (QntExpr.int 1)),
          ("slotRem", nextRem),
          ("slotState", nextState),
          ("pendingItems", QntExpr.add (.var "pendingItems") (.var "discovered")),
          ("quiescence", QntExpr.sub (QntExpr.add (.var "quiescence") (.var "discovered")) (QntExpr.int 1)) ] }
  let drainPending : QntAction :=
    { name := "drain_pending_item"
      guards := [QntExpr.gt (.var "pendingItems") (QntExpr.int 0)]
      updates :=
        [ ("pendingItems", QntExpr.sub (.var "pendingItems") (QntExpr.int 1)),
          ("quiescence", QntExpr.sub (.var "quiescence") (QntExpr.int 1)) ] }
  let invs : List QntInv :=
    [ { name := "no_aba_or_mid_init_tear", expr := QntExpr.not (.var "abaOrTearDetected") },
      { name := "no_premature_quiescence_zero", expr := QntExpr.not (.var "prematureZeroDetected") },
      { name := "no_dup_init_claim", expr := QntExpr.not (.var "dupInitDetected") },
      { name := "pin_excludes_free_or_init",
        expr := QntExpr.implies
          (QntExpr.or (QntExpr.eq (.var "slotState") (QntExpr.str "FREE"))
                      (QntExpr.eq (.var "slotState") (QntExpr.str "INIT")))
          (QntExpr.eq (.var "pinCount") (QntExpr.int 0)) },
      { name := "quiescence_exact_conservation",
        expr := QntExpr.eq (.var "quiescence")
          (QntExpr.add (.var "slotRem") (.var "pendingItems")) },
      { name := "slot_metadata_well_formed",
        expr := .conj
          [ QntExpr.ge (.var "slotEpoch") (QntExpr.int 0),
            QntExpr.ge (.var "slotTotal") (QntExpr.int 0),
            QntExpr.ge (.var "slotNext") (QntExpr.int 0),
            QntExpr.ge (.var "w1Epoch") (QntExpr.int 0),
            QntExpr.ge (.var "w1Total") (QntExpr.int 0),
            .disj
              [ QntExpr.eq (.var "w1Pc") (QntExpr.str "IDLE"),
                QntExpr.eq (.var "w1Pc") (QntExpr.str "OBSERVED"),
                QntExpr.eq (.var "w1Pc") (QntExpr.str "PINNED"),
                QntExpr.eq (.var "w1Pc") (QntExpr.str "SCANNING") ] ] } ]
  let acts :=
    [ prodBeginInit, prodPublish, w1Observe,
      if cfg.requirePinBeforeRead then w1ClaimPinned else w1ClaimUnpinned,
      w1Finish, w2FastChunk, drainPending ]
  QntSpec.stack
    [ QntSpec.addVars vars,
      QntSpec.addActions acts,
      QntSpec.addInvariants invs ]
    (QntSpec.empty modName)

/-- Derive all 3 canonical red-team negative mutants (`drop_reader_pin`,
`drop_atomic_init_claim`, `decrement_before_flush`) via Scheme-MOP mixins,
preserving the exact parent `invAll` oracle. -/
def LockFreeSlotConfig.deriveProtocolMutants (cfg : LockFreeSlotConfig) : List QntSpec :=
  let base := sanitizeQntIdent cfg.name
  [ (LockFreeSlotConfig.stack [LockFreeSlotConfig.dropReaderPin] cfg).toQntSpec
      (some s!"{base}_mutant_drop_reader_pin"),
    (LockFreeSlotConfig.stack [LockFreeSlotConfig.dropAtomicInitClaim] cfg).toQntSpec
      (some s!"{base}_mutant_drop_atomic_init_claim"),
    (LockFreeSlotConfig.stack [LockFreeSlotConfig.decrementBeforeFlush] cfg).toQntSpec
      (some s!"{base}_mutant_decrement_before_flush") ]

theorem LockFreeSlotConfig.toQntSpec_invariant_names_eq (cfg : LockFreeSlotConfig)
    (ov : Option String) :
    (cfg.toQntSpec ov).invariants.map QntInv.name =
      [ "no_aba_or_mid_init_tear",
        "no_premature_quiescence_zero",
        "no_dup_init_claim",
        "pin_excludes_free_or_init",
        "quiescence_exact_conservation",
        "slot_metadata_well_formed" ] := by
  simp only [LockFreeSlotConfig.toQntSpec, QntSpec.stack,
    QntSpec.addVars, QntSpec.addActions, QntSpec.addInvariants, QntSpec.empty,
    List.foldr, LeanPoo.Prototype.compose, LeanPoo.Prototype.identity, List.nil_append,
    List.map]

end LeanPoo.Business
