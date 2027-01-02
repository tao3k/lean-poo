/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Concurrent Shared-Bitfield Disjoint-Partition & Raw-Word Untag Discipline
  (`LeanPoo.Business.SharedBitfield`).

  Models two recurring concurrency / memory-safety defect classes in low-level
  systems runtimes:
  1. **Disjoint Bit-Partition Linearizability (`SharedBitfieldSpec`)**:
     When multiple concurrent threads/phases share one byte or machine word
     (e.g., section flag bytes holding `HAS_WEAK`/`HAS_PTRS`/`POST_SNAP_SCANNED`
     or hash-table flag words holding low status flags alongside bit-8 lock and
     bit-9+ cursor pin counters), a plain non-atomic read-modify-write
     (`load -> mask -> store`) interleaved with an atomic peer update on a
     disjoint partition clobbers the peer's bits and triggers a C11 data race.
     Conversely, atomic `fetch_or` / `fetch_and` / CAS retry updates over
     disjoint masks commute and strictly preserve every external bit partition.
  2. **Mixed-Payload Speculative Raw-Word Untagging (`guardedUntagAddr`)**:
     Scanning raw memory words in mixed-payload regions (containing both tagged
     pointers and raw byte/integer payloads) can observe tagged odd integers
     whose untagged address is `0`. Performing pointer offset arithmetic before
     checking `rawAddr >= minValidAddr` invokes null-offset undefined behavior.
     Untagging in unsigned integer space and enforcing `rawAddr >= minValidAddr`
     proves both non-underflow and non-nullity universally.

  Provides:
  - Constructive Lean 4 kernel theorems (`0 sorryAx`, `0 native_decide`,
    `0 Lean.ofReduceBool`) over `BitVec 64` and `Nat`;
  - Scheme-MOP `Proto` mixins (`SharedBitfieldSpec.Mixin`) for declarative
    composition and automatic red-team mutant generation;
  - Runnable Quint state-machine compiler (`SharedBitfieldSpec.toQntSpec`)
    interoperable with Zero-CLI Rust `quint_evaluator` FFI.
-/

import LeanPoo.Business.LockFreeSlot

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Quint

set_option genSizeOf false
set_option genInjectivity false

/-! ## 1. Bit-Partition Operations & Disjoint Non-Interference Laws -/

/-- Atomic or non-atomic update operation on a shared 64-bit bitfield word. -/
inductive BitfieldOp where
  | atomicFetchOr (setMask : BitVec 64)
  | atomicFetchAndClear (clearMask : BitVec 64)
  | atomicCasUpdate (clearMask setMask : BitVec 64)
  | plainRmwOr (setMask : BitVec 64)
  | plainRmwClear (clearMask : BitVec 64)
  deriving DecidableEq, Repr

/-- Apply a single indivisible bitfield transformation to word `w`. -/
def applyBitfieldTransform (w : BitVec 64) : BitfieldOp → BitVec 64
  | .atomicFetchOr m => w ||| m
  | .atomicFetchAndClear m => w &&& ~~~m
  | .atomicCasUpdate clr setM => (w &&& ~~~clr) ||| setM
  | .plainRmwOr m => w ||| m
  | .plainRmwClear m => w &&& ~~~m

/-- Two-thread interleaved execution of `localOp` against a concurrent peer step
`peerStep`: atomic RMWs observe the post-peer word atomically (CAS retry or HW
RMW), whereas plain RMWs load the stale pre-peer word `w`, compute locally, and
overwrite the peer's concurrent store! -/
def execInterleaved (w : BitVec 64) (localOp : BitfieldOp)
    (peerStep : BitVec 64 → BitVec 64) : BitVec 64 :=
  match localOp with
  | .atomicFetchOr m => applyBitfieldTransform (peerStep w) (.atomicFetchOr m)
  | .atomicFetchAndClear m => applyBitfieldTransform (peerStep w) (.atomicFetchAndClear m)
  | .atomicCasUpdate clr setM => applyBitfieldTransform (peerStep w) (.atomicCasUpdate clr setM)
  | .plainRmwOr m => applyBitfieldTransform w (.plainRmwOr m)
  | .plainRmwClear m => applyBitfieldTransform w (.plainRmwClear m)

/-- Bitwise disjointness predicate on two 64-bit partition masks. -/
def DisjointMasks (m1 m2 : BitVec 64) : Prop :=
  (m1 &&& m2) = 0#64

/-- **Atomic Fetch-Or Commutativity**: concurrent atomic `fetch_or` updates
strictly commute regardless of interleaving order. -/
theorem atomicFetchOr_comm (w m1 m2 : BitVec 64) :
    ((w ||| m1) ||| m2) = ((w ||| m2) ||| m1) := by
  ext i hi
  simp only [BitVec.getElem_or]
  cases w[i] <;> cases m1[i] <;> cases m2[i] <;> rfl

/-- **Atomic Fetch-Or External Partition Preservation**: setting bits in `mLocal`
leaves every bit in any disjoint peer partition `mPeer` untouched. -/
theorem atomicFetchOr_preserves_disjoint (w mLocal mPeer : BitVec 64)
    (hDisj : DisjointMasks mLocal mPeer) :
    ((w ||| mLocal) &&& mPeer) = (w &&& mPeer) := by
  ext i hi
  have hZero : (mLocal &&& mPeer)[i] = false := by
    rw [hDisj]; simp
  simp only [BitVec.getElem_and, BitVec.getElem_or] at hZero ⊢
  cases hw : w[i] <;> cases h1 : mLocal[i] <;> cases h2 : mPeer[i] <;> simp_all

/-- **Atomic Fetch-And-Clear External Partition Preservation**: clearing bits in
`mLocal` leaves every bit in any disjoint peer partition `mPeer` untouched. -/
theorem atomicClear_preserves_disjoint (w mLocal mPeer : BitVec 64)
    (hDisj : DisjointMasks mLocal mPeer) :
    ((w &&& ~~~mLocal) &&& mPeer) = (w &&& mPeer) := by
  ext i hi
  have hZero : (mLocal &&& mPeer)[i] = false := by
    rw [hDisj]; simp
  simp only [BitVec.getElem_and, BitVec.getElem_not] at hZero ⊢
  cases hw : w[i] <;> cases h1 : mLocal[i] <;> cases h2 : mPeer[i] <;> simp_all

/-- **Atomic CAS Update External Partition Preservation**: any atomic CAS
clear-then-set loop over `(clearMask, setMask)` disjoint from `mPeer` strictly
preserves every bit of `mPeer` even after an arbitrary concurrent peer step. -/
theorem casUpdate_preserves_peer_after_interleaving
    (w clearMask setMask mPeer : BitVec 64)
    (peerStep : BitVec 64 → BitVec 64)
    (hClrDisj : DisjointMasks clearMask mPeer)
    (hSetDisj : DisjointMasks setMask mPeer) :
    (execInterleaved w (.atomicCasUpdate clearMask setMask) peerStep &&& mPeer) =
      (peerStep w &&& mPeer) := by
  unfold execInterleaved applyBitfieldTransform
  rw [atomicFetchOr_preserves_disjoint _ setMask mPeer hSetDisj]
  exact atomicClear_preserves_disjoint (peerStep w) clearMask mPeer hClrDisj

/-- **Disjoint Atomic CAS Commutativity**: two atomic CAS updates whose clear
and set masks live in disjoint partitions strictly commute for every initial
word `w`. -/
theorem atomicCasUpdate_comm_of_disjoint
    (w clr1 set1 clr2 set2 : BitVec 64)
    (hCC : DisjointMasks clr1 clr2)
    (hCS : DisjointMasks clr1 set2)
    (hSC : DisjointMasks set1 clr2)
    (hSS : DisjointMasks set1 set2) :
    applyBitfieldTransform (applyBitfieldTransform w (.atomicCasUpdate clr1 set1))
      (.atomicCasUpdate clr2 set2) =
    applyBitfieldTransform (applyBitfieldTransform w (.atomicCasUpdate clr2 set2))
      (.atomicCasUpdate clr1 set1) := by
  unfold applyBitfieldTransform
  ext i hi
  have h1 : (clr1 &&& clr2)[i] = false := by rw [hCC]; simp
  have h2 : (clr1 &&& set2)[i] = false := by rw [hCS]; simp
  have h3 : (set1 &&& clr2)[i] = false := by rw [hSC]; simp
  have h4 : (set1 &&& set2)[i] = false := by rw [hSS]; simp
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at h1 h2 h3 h4 ⊢
  cases hw : w[i] <;> cases hc1 : clr1[i] <;> cases hs1 : set1[i] <;>
    cases hc2 : clr2[i] <;> cases hs2 : set2[i] <;> simp_all

/-- **Constructive Non-Atomic RMW Clobber Refutation**: if a local thread clears
`mLocal` via a plain non-atomic RMW (`load -> and ~mLocal -> store`) while a
concurrent peer atomically sets a disjoint non-zero partition `mPeer` (e.g.,
pinning `CURSOR_UNIT` or setting `HAS_WEAK`), the stale non-atomic store
silently erases the peer's bits back to `0`! -/
theorem plainRmwClear_clobbers_concurrent_peer_set
    (w mLocal mPeer : BitVec 64)
    (hInitiallyZero : (w &&& mPeer) = 0#64)
    (hPeerNonZero : mPeer ≠ 0#64)
    (hDisj : DisjointMasks mLocal mPeer) :
    (execInterleaved w (.plainRmwClear mLocal) (fun s => s ||| mPeer) &&& mPeer) = 0#64 ∧
      (((w ||| mPeer) &&& mPeer) ≠ 0#64) := by
  constructor
  · unfold execInterleaved applyBitfieldTransform
    rw [atomicClear_preserves_disjoint w mLocal mPeer hDisj]
    exact hInitiallyZero
  · intro hEq
    apply hPeerNonZero
    ext i hi
    have hBit : ((w ||| mPeer) &&& mPeer)[i] = false := by rw [hEq]; simp
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hBit ⊢
    cases hp : mPeer[i] with
    | false => rfl
    | true => simp [hp] at hBit

/-! ## 2. Mixed-Payload Raw-Word Untagging Guard (Zero Null-Offset UB) -/

/-- Pure unsigned integer untagging for raw words scanned from mixed-payload
memory: strips the low `tagBits` via `word - (word % 2^tagBits)` and admits
prefetch/offset arithmetic ONLY when `minValidAddr ≤ rawAddr`. -/
def guardedUntagAddr (word tagBits minValidAddr : Nat) : Option Nat :=
  let maskSpan := 2 ^ tagBits
  let rawAddr := word - (word % maskSpan)
  if minValidAddr ≤ rawAddr then some rawAddr else none

/-- **Guarded Untag Non-Null & Non-Underflow Theorem**: every address admitted
by `guardedUntagAddr` satisfies `minValidAddr ≤ addr`, guaranteeing zero
null-pointer offset UB and zero underflow for any `offset ≤ minValidAddr`. -/
theorem guardedUntagAddr_bounds (word tagBits minValidAddr addr : Nat)
    (hSome : guardedUntagAddr word tagBits minValidAddr = some addr) :
    minValidAddr ≤ addr ∧ (minValidAddr > 0 → addr > 0) := by
  unfold guardedUntagAddr at hSome
  dsimp only at hSome
  split at hSome
  · rename_i hLe
    injection hSome with hEq
    subst hEq
    exact ⟨hLe, fun hPos => Nat.lt_of_lt_of_le hPos hLe⟩
  · cases hSome

/-- **Constructive Raw-Tag Zero-Address Refutation**: any raw non-pointer word
strictly below `2^tagBits` (e.g., `pw = 1` or `pw = 3` with `tagBits = 2` or
`3`) untags to `0`, so `guardedUntagAddr` MUST reject it whenever
`minValidAddr > 0`. -/
theorem guardedUntagAddr_rejects_raw_tag_word (word tagBits minValidAddr : Nat)
    (hSmall : word < 2 ^ tagBits) (hMinPos : minValidAddr > 0) :
    guardedUntagAddr word tagBits minValidAddr = none := by
  unfold guardedUntagAddr
  dsimp only
  have hMod : word % 2 ^ tagBits = word := Nat.mod_eq_of_lt hSmall
  rw [hMod, Nat.sub_self]
  have hNot : ¬ (minValidAddr ≤ 0) := by omega
  simp [hNot]

/-! ## 3. Scheme-MOP Proto Mixins & Quint Red-Team Compiler -/

/-- Declarative specification of a concurrent shared bitfield + optional raw
word untag guard, suitable for Scheme-MOP stacking and Quint compilation. -/
structure SharedBitfieldSpec where
  name : String
  localUsesAtomic : Bool := true
  peerUsesAtomic : Bool := true
  readerUsesAcquire : Bool := true
  rawUntagMinAddr : Nat := 16
  deriving DecidableEq, Repr

/-- Safety predicate: all writers use atomic RMWs, readers use acquire loads,
and speculative raw-word untagging enforces a strictly positive address floor. -/
def SharedBitfieldSpec.isDisciplineSafe (spec : SharedBitfieldSpec) : Bool :=
  spec.localUsesAtomic && spec.peerUsesAtomic &&
    spec.readerUsesAcquire && decide (spec.rawUntagMinAddr > 0)

namespace SharedBitfieldSpec

abbrev Mixin := Proto SharedBitfieldSpec SharedBitfieldSpec SharedBitfieldSpec

@[instance_reducible] def stack (mixins : List Mixin) (base : SharedBitfieldSpec) :
    SharedBitfieldSpec :=
  MOP.stackProto mixins base

/-- Red-team mutant: downgrade local writer from atomic RMW/CAS to plain RMW. -/
@[instance_reducible] def downgradeLocalToPlainRmw : Mixin :=
  fun _ inh => { inh with localUsesAtomic := false }

/-- Red-team mutant: downgrade reader from acquire load to plain non-atomic load. -/
@[instance_reducible] def downgradeReaderToPlainLoad : Mixin :=
  fun _ inh => { inh with readerUsesAcquire := false }

/-- Red-team mutant: remove positive raw-word untag address guard (`minAddr = 0`). -/
@[instance_reducible] def dropRawUntagGuard : Mixin :=
  fun _ inh => { inh with rawUntagMinAddr := 0 }

end SharedBitfieldSpec

/-- Compile a `SharedBitfieldSpec` into a runnable Quint state machine
(`QntSpec`) modeling concurrent disjoint bit-partition updates (`peerBit`,
`localBit`, `staleLoad`), data-race detection (`dataRaceDetected`), clobber
detection (`peerBitClobbered`), and raw-word untag null-offset UB detection
(`nullOffsetUbDetected`). -/
def SharedBitfieldSpec.toQntSpec (spec : SharedBitfieldSpec)
    (moduleNameOverride : Option String := none) : QntSpec :=
  let modName := sanitizeQntIdent (moduleNameOverride.getD spec.name)
  let vars : List QntVar :=
    [ { name := "localBit", ty := .bool, init := QntExpr.bool true },
      { name := "peerBit", ty := .bool, init := QntExpr.bool false },
      { name := "stalePeerObserved", ty := .bool, init := QntExpr.bool false },
      { name := "localRmwInFlight", ty := .bool, init := QntExpr.bool false },
      { name := "peerBitClobbered", ty := .bool, init := QntExpr.bool false },
      { name := "dataRaceDetected", ty := .bool, init := QntExpr.bool false },
      { name := "nullOffsetUbDetected", ty := .bool, init := QntExpr.bool false } ]
  let peerSetAct : QntAction :=
    { name := "peer_atomic_set_partition"
      guards := [QntExpr.not (.var "peerBit")]
      updates :=
        [ ("localBit", .var "localBit"),
          ("peerBit", QntExpr.bool true),
          ("stalePeerObserved", .var "stalePeerObserved"),
          ("localRmwInFlight", .var "localRmwInFlight"),
          ("peerBitClobbered", .var "peerBitClobbered"),
          ("dataRaceDetected",
            QntExpr.or (.var "dataRaceDetected")
              (QntExpr.bool (!spec.peerUsesAtomic))),
          ("nullOffsetUbDetected", .var "nullOffsetUbDetected") ] }
  let localBeginAct : QntAction :=
    { name := "local_begin_clear"
      guards := [QntExpr.not (.var "localRmwInFlight")]
      updates :=
        [ ("localBit", .var "localBit"),
          ("peerBit", .var "peerBit"),
          ("stalePeerObserved", .var "peerBit"),
          ("localRmwInFlight", QntExpr.bool true),
          ("peerBitClobbered", .var "peerBitClobbered"),
          ("dataRaceDetected",
            QntExpr.or (.var "dataRaceDetected")
              (QntExpr.bool (!spec.localUsesAtomic || !spec.readerUsesAcquire))),
          ("nullOffsetUbDetected", .var "nullOffsetUbDetected") ] }
  let localCommitAct : QntAction :=
    let clobbers :=
      if spec.localUsesAtomic then QntExpr.bool false
      else QntExpr.and (.var "peerBit") (QntExpr.not (.var "stalePeerObserved"))
    let nextPeer :=
      if spec.localUsesAtomic then .var "peerBit"
      else .var "stalePeerObserved"
    { name := "local_commit_clear"
      guards := [.var "localRmwInFlight"]
      updates :=
        [ ("localBit", QntExpr.bool false),
          ("peerBit", nextPeer),
          ("stalePeerObserved", QntExpr.bool false),
          ("localRmwInFlight", QntExpr.bool false),
          ("peerBitClobbered", QntExpr.or (.var "peerBitClobbered") clobbers),
          ("dataRaceDetected", .var "dataRaceDetected"),
          ("nullOffsetUbDetected", .var "nullOffsetUbDetected") ] }
  let prefetchRawTagAct : QntAction :=
    let hitsUb := QntExpr.bool (spec.rawUntagMinAddr == 0)
    { name := "prefetch_raw_tag_word"
      guards := []
      updates :=
        [ ("localBit", .var "localBit"),
          ("peerBit", .var "peerBit"),
          ("stalePeerObserved", .var "stalePeerObserved"),
          ("localRmwInFlight", .var "localRmwInFlight"),
          ("peerBitClobbered", .var "peerBitClobbered"),
          ("dataRaceDetected", .var "dataRaceDetected"),
          ("nullOffsetUbDetected", QntExpr.or (.var "nullOffsetUbDetected") hitsUb) ] }
  let invs : List QntInv :=
    [ { name := "no_peer_bit_clobber", expr := QntExpr.not (.var "peerBitClobbered") },
      { name := "no_shared_field_data_race", expr := QntExpr.not (.var "dataRaceDetected") },
      { name := "no_raw_word_null_offset_ub", expr := QntExpr.not (.var "nullOffsetUbDetected") } ]
  QntSpec.stack
    [ QntSpec.addVars vars,
      QntSpec.addActions [peerSetAct, localBeginAct, localCommitAct, prefetchRawTagAct],
      QntSpec.addInvariants invs ]
    (QntSpec.empty modName)

/-- Automatically derive red-team mutants via Scheme-MOP `Proto` mixins:
1. Downgrade local writer to plain RMW (causes peer bit clobber + data race);
2. Downgrade reader to plain load (causes data race);
3. Drop positive raw-word untag guard (causes null-offset UB). -/
def SharedBitfieldSpec.deriveFieldMutants (spec : SharedBitfieldSpec) : List QntSpec :=
  let m1 := SharedBitfieldSpec.stack [SharedBitfieldSpec.downgradeLocalToPlainRmw] spec
  let m2 := SharedBitfieldSpec.stack [SharedBitfieldSpec.downgradeReaderToPlainLoad] spec
  let m3 := SharedBitfieldSpec.stack [SharedBitfieldSpec.dropRawUntagGuard] spec
  let cands :=
    [ (s!"{sanitizeQntIdent spec.name}_mutant_plain_rmw_clobber", m1),
      (s!"{sanitizeQntIdent spec.name}_mutant_plain_load_race", m2),
      (s!"{sanitizeQntIdent spec.name}_mutant_untag_null_ub", m3) ]
  cands.filterMap fun (nm, m) =>
    if m.isDisciplineSafe then none else some (m.toQntSpec (some nm))

end LeanPoo.Business
