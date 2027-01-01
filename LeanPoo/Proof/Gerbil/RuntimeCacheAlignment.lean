-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

/-!
Kernel-verified runtime cache, layout guard, and dispatch alignment models for
`gerbil-poo`:

1. **Slot cache-miss revocation (`object/state.ss`)**:
   `depend-on-slot-miss!` and `prepare-slot-population` record `(owner, rev)`
   pairs per slot and invalidate only dependents whose revision still matches
   their observed revision, clearing that slot's miss bucket without disturbing
   unrelated slots.
2. **Live-layout mutation guard & weak-values sentinel guard
   (`object/slot-layout.ss`)**:
   - `require-detached-layout!` refuses direct cell writes on any live layout
     attached to an `object-state`, preserving its cells unchanged.
   - Gambit's `weak-values: #t` table lookup may return an internal
     `___DELETED` sentinel when GC reclaims an entry; explicit `shape?`
     filtering guarantees a deleted sentinel is never returned and triggers
     fresh shape interning.
3. **Call-local CLOS `pure-dispatch-cache` (`mop/clos/types.ss`)**:
   - Small-alist buckets lazily upgrade to hash tables at threshold `8` while
     preserving exact `(candidate, revision)` lookup semantics.
   - Permanent revocation (`active = false`), active observation
     (`quiet = false`), or modified stock validators (`stockCurrent = false`)
     force exact fallback to the reference validator.
4. **O(1) recursive `active-set` cycle parity (`recursive/cache.ss`)**:
   Paired insert/remove around recursive evaluation maintains exact membership
   parity `activeSet k = true ↔ k ∈ activeList` for cycle-free active paths.

Every theorem is proved strictly inside the Lean kernel (`0 sorryAx`,
`0 native_decide`).
-/

namespace LeanPoo.Proof.Gerbil.RuntimeCacheAlignment

/-! ## 1. Slot Cache-Miss Revocation (`object/state.ss`) -/

/-- One recorded cold slot-miss dependency `(owner, observedRev)`. -/
structure SlotMissEntry (Owner : Type) where
  owner : Owner
  observedRev : Nat
  deriving DecidableEq, Repr

/-- Per-slot miss buckets attached to an `object-state`. -/
abbrev MissTable (Slot Owner : Type) := Slot → List (SlotMissEntry Owner)

/-- Filter a slot's miss bucket to dependents whose current revision still
matches the revision observed at the time of the miss (`prepare-slot-population`). -/
def prepareSlotPopulationRoots {Owner : Type} (currentRev : Owner → Nat)
    (bucket : List (SlotMissEntry Owner)) : List Owner :=
  (bucket.filter fun e => decide (e.observedRev = currentRev e.owner)).map SlotMissEntry.owner

/-- Clear the populated slot's miss bucket while returning the exact roots to
invalidate. -/
def applySlotPopulation {Slot Owner : Type} [DecidableEq Slot]
    (misses : MissTable Slot Owner) (currentRev : Owner → Nat) (slot : Slot) :
    List Owner × MissTable Slot Owner :=
  let roots := prepareSlotPopulationRoots currentRev (misses slot)
  let nextMisses : MissTable Slot Owner := fun s => if s = slot then [] else misses s
  (roots, nextMisses)

/-- An owner enters the slot-population invalidation roots iff it recorded a
miss at its exact current revision. -/
theorem prepareSlotPopulationRoots_mem_iff {Owner : Type}
    (currentRev : Owner → Nat) (bucket : List (SlotMissEntry Owner)) (o : Owner) :
    o ∈ prepareSlotPopulationRoots currentRev bucket ↔
      ∃ e ∈ bucket, e.owner = o ∧ e.observedRev = currentRev o := by
  simp only [prepareSlotPopulationRoots, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨hMem, hRev⟩, rfl⟩
    exact ⟨e, hMem, rfl, hRev⟩
  · rintro ⟨e, hMem, rfl, hRev⟩
    exact ⟨e, ⟨hMem, hRev⟩, rfl⟩

/-- Already-invalidated (stale-revision) miss observers are skipped by
`prepare-slot-population`. -/
theorem prepareSlotPopulationRoots_skips_stale {Owner : Type}
    (currentRev : Owner → Nat) (bucket : List (SlotMissEntry Owner)) (o : Owner)
    (hStale : ∀ e ∈ bucket, e.owner = o → e.observedRev ≠ currentRev o) :
    o ∉ prepareSlotPopulationRoots currentRev bucket := by
  rw [prepareSlotPopulationRoots_mem_iff]
  rintro ⟨e, hMem, hOwner, hRev⟩
  exact hStale e hMem hOwner hRev

/-- Populating `slot` clears `misses[slot]`. -/
theorem applySlotPopulation_clears_slot {Slot Owner : Type} [DecidableEq Slot]
    (misses : MissTable Slot Owner) (currentRev : Owner → Nat) (slot : Slot) :
    (applySlotPopulation misses currentRev slot).2 slot = [] := by
  simp [applySlotPopulation]

/-- Frame law: populating `slot` leaves every other slot's miss bucket untouched. -/
theorem applySlotPopulation_frame_other_slot {Slot Owner : Type} [DecidableEq Slot]
    (misses : MissTable Slot Owner) (currentRev : Owner → Nat) (slot other : Slot)
    (hNe : other ≠ slot) :
    (applySlotPopulation misses currentRev slot).2 other = misses other := by
  simp [applySlotPopulation, hNe]

/-! ## 2. Live-Layout Mutation Guard & Weak-Values Sentinel Guard (`object/slot-layout.ss`) -/

/-- Minimal layout ownership model separating detached layouts (`state? = none`)
from live object-attached layouts (`state? = some owner`). -/
structure LayoutCells (Owner Value : Type) where
  cells : Nat → Value
  state? : Option Owner

/-- Guarded direct write (`require-detached-layout!` before `write-layout-cell!`). -/
def writeDetachedLayout {Owner Value : Type}
    (l : LayoutCells Owner Value) (idx : Nat) (v : Value) :
    Except String (LayoutCells Owner Value) :=
  match l.state? with
  | some _ => .error "live object layout mutation refused"
  | none => .ok { l with cells := fun i => if i = idx then v else l.cells i }

/-- Any layout attached to a live `object-state` refuses raw mutation. -/
theorem writeDetachedLayout_refuses_live {Owner Value : Type}
    (cells : Nat → Value) (owner : Owner) (idx : Nat) (v : Value) :
    writeDetachedLayout ⟨cells, some owner⟩ idx v =
      .error "live object layout mutation refused" := rfl

/-- A detached layout admits cell writes at `idx` and frames all other indices. -/
theorem writeDetachedLayout_detached_updates {Owner Value : Type}
    (cells : Nat → Value) (idx j : Nat) (v : Value) :
    match writeDetachedLayout (Owner := Owner) ⟨cells, none⟩ idx v with
    | .ok next => next.cells j = (if j = idx then v else cells j) ∧ next.state? = none
    | .error _ => False := by
  simp [writeDetachedLayout]

/-- Raw Gambit `weak-values: #t` table lookup outcome, explicitly modeling the
`___DELETED` sentinel returned when GC reclaims a weak value during lookup. -/
inductive WeakLookup (α : Type) where
  | miss
  | deletedSentinel
  | live (v : α)
  deriving DecidableEq, Repr

/-- Explicit type-predicate guard (`(and (shape? cached) cached)`). -/
def guardWeakLookup {α : Type} : WeakLookup α → Option α
  | .live v => some v
  | .miss => none
  | .deletedSentinel => none

/-- Intern canonical shape: reuse a verified live hit, otherwise allocate a
fresh valid shape (never leaking `deletedSentinel`). -/
def internWeakShape {α : Type} (raw : WeakLookup α) (fresh : α) : α :=
  match guardWeakLookup raw with
  | some v => v
  | none => fresh

/-- `guardWeakLookup` rejects Gambit's `___DELETED` sentinel. -/
theorem guardWeakLookup_rejects_deleted {α : Type} :
    guardWeakLookup (α := α) .deletedSentinel = none := rfl

/-- Re-interning on `deletedSentinel` always returns the freshly built shape. -/
theorem internWeakShape_deleted_rebuilds {α : Type} (fresh : α) :
    internWeakShape .deletedSentinel fresh = fresh := rfl

/-- Validating predicate preservation: if every live cached value and `fresh`
satisfy `valid`, `internWeakShape` always produces a `valid` shape. -/
theorem internWeakShape_preserves_valid {α : Type} (valid : α → Prop)
    (raw : WeakLookup α) (fresh : α)
    (hLive : ∀ v, raw = .live v → valid v) (hFresh : valid fresh) :
    valid (internWeakShape raw fresh) := by
  cases raw with
  | miss => exact hFresh
  | deletedSentinel => exact hFresh
  | live v => exact hLive v rfl

/-- Gambit `gc-hash-table` slot state at `probe2` after a non-`eq?` `test`
callback returns `#t` (`lib/_system.scm` `##table-access`):
either the slot still holds `(k, v)`, or GC reclaimed the weak entry and
overwrote `(key := ___DELETED, val := ___UNUSED)`. -/
inductive GchtSlot (K V : Type) where
  | unused
  | deleted
  | live (key : K) (val : V)
  deriving DecidableEq, Repr

/-- Post-`test` slot re-validation outcome in Gambit's `##table-access`:
`found` is invoked only when `gcht` is unchanged (`sameGcht = true`) AND the
slot key still equals `k`; otherwise the probe restarts or re-inspects `probe2`. -/
inductive TableAccessDecision (V : Type) where
  | restartTable
  | reinspectSlot
  | invokeFound (val : V)
  deriving DecidableEq, Repr

/-- Pure model of `##table-access`'s post-`test` guard in `lib/_system.scm`. -/
def tableAccessPostTest {K V : Type} [DecidableEq K]
    (sameGcht : Bool) (expectedKey : K) (slotAfterTest : GchtSlot K V) :
    TableAccessDecision V :=
  if !sameGcht then
    .restartTable
  else
    match slotAfterTest with
    | .live k v => if k = expectedKey then .invokeFound v else .reinspectSlot
    | .deleted => .reinspectSlot
    | .unused => .reinspectSlot

/-- Root-cause soundness: if GC reclaimed a weak entry during `test` (writing
`___DELETED`/`___UNUSED`), `tableAccessPostTest` NEVER invokes `found`—preventing
both `table-ref` `#<unknown>` leaks and `table-set!` lost updates / count underflows. -/
theorem tableAccessPostTest_never_founds_deleted {K V : Type} [DecidableEq K]
    (sameGcht : Bool) (expectedKey : K) (v : V) :
    tableAccessPostTest (V := V) sameGcht expectedKey .deleted ≠ .invokeFound v := by
  cases sameGcht <;> simp [tableAccessPostTest]

/-- Whenever `tableAccessPostTest` invokes `found`, the table was not resized
during `test` and the slot still holds the exact live `(expectedKey, v)` pair. -/
theorem tableAccessPostTest_found_implies_live {K V : Type} [DecidableEq K]
    (sameGcht : Bool) (expectedKey : K) (slotAfterTest : GchtSlot K V) (v : V)
    (hFound : tableAccessPostTest sameGcht expectedKey slotAfterTest = .invokeFound v) :
    sameGcht = true ∧ slotAfterTest = .live expectedKey v := by
  cases sameGcht with
  | false => simp [tableAccessPostTest] at hFound
  | true =>
      cases slotAfterTest with
      | unused => simp [tableAccessPostTest] at hFound
      | deleted => simp [tableAccessPostTest] at hFound
      | live k val =>
          simp only [tableAccessPostTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hFound
          by_cases hEq : k = expectedKey
          · subst hEq
            simp only [↓reduceIte, TableAccessDecision.invokeFound.injEq] at hFound
            exact ⟨rfl, by rw [hFound]⟩
          · simp [hEq] at hFound

/-! ## 3. Lean CLOS `pure-dispatch-cache` (`mop/clos/types.ss`) -/

/-- Exact lookup in an association list storing `(candidate, rev)` entries. -/
def alistLookup {K : Type} [DecidableEq K] (xs : List (K × Nat)) (k : K) : Option Nat :=
  match xs with
  | [] => none
  | (k', r) :: rest => if k' = k then some r else alistLookup rest k

/-- Functional hash-table representation backed by `K → Option Nat`. -/
abbrev TableMap (K : Type) := K → Option Nat

/-- Insert all entries of a small alist into an empty table (head wins,
matching `pure-bucket-put`'s transfer of distinct-key cached entries or
head-priority shadowing). -/
def alistToTable {K : Type} [DecidableEq K] : List (K × Nat) → TableMap K
  | [] => fun _ => none
  | (k', r) :: rest => fun k => if k = k' then some r else alistToTable rest k

/-- Equivalence between `alistLookup` and `alistToTable`. -/
theorem alistToTable_eq_alistLookup {K : Type} [DecidableEq K]
    (xs : List (K × Nat)) (k : K) :
    alistToTable xs k = alistLookup xs k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', r⟩
      simp only [alistToTable, alistLookup]
      by_cases h : k' = k
      · subst h; simp
      · have h' : k ≠ k' := fun eq => h eq.symm
        simp [h, h', ih]

/-- Two-representation bucket matching `mop/clos/types.ss`: small alist while
`count < 8`, upgrading lazily to an eq-hash-table at `count ≥ 8`. -/
inductive PureBucket (K : Type) where
  | alist (entries : List (K × Nat)) (count : Nat)
  | table (tbl : TableMap K) (count : Nat)

/-- Check `(candidate, rev)` membership in either representation. -/
def pureBucketHit {K : Type} [DecidableEq K] (b : PureBucket K) (k : K) (rev : Nat) : Bool :=
  match b with
  | .alist entries _ => alistLookup entries k == some rev
  | .table tbl _ => tbl k == some rev

/-- Insert `(candidate, rev)`, upgrading from `.alist` to `.table` once
`count ≥ 8` (`pure-bucket-put`). -/
def pureBucketPut {K : Type} [DecidableEq K] (b : PureBucket K) (k : K) (rev : Nat) :
    PureBucket K :=
  match b with
  | .table tbl count =>
      .table (fun x => if x = k then some rev else tbl x) count
  | .alist entries count =>
      if count ≥ 8 then
        let upgraded := alistToTable entries
        .table (fun x => if x = k then some rev else upgraded x) (count + 1)
      else
        .alist ((k, rev) :: entries) (count + 1)

/-- Lookup for the newly inserted key hits immediately, whether or not the
threshold-8 upgrade fired. -/
theorem pureBucketPut_hit_same {K : Type} [DecidableEq K]
    (b : PureBucket K) (k : K) (rev : Nat) :
    pureBucketHit (pureBucketPut b k rev) k rev = true := by
  cases b with
  | table tbl count =>
      simp [pureBucketPut, pureBucketHit]
  | alist entries count =>
      by_cases h : count ≥ 8
      · simp [pureBucketPut, h, pureBucketHit]
      · simp [pureBucketPut, h, pureBucketHit, alistLookup]

/-- Frame & upgrade equivalence: inserting `k` preserves exact hit behavior for
every distinct key `other ≠ k`, including across the `count ≥ 8` alist→table
transition. -/
theorem pureBucketPut_hit_other {K : Type} [DecidableEq K]
    (b : PureBucket K) (k other : K) (rev otherRev : Nat) (hNe : other ≠ k) :
    pureBucketHit (pureBucketPut b k rev) other otherRev =
      pureBucketHit b other otherRev := by
  cases b with
  | table tbl count =>
      simp [pureBucketPut, pureBucketHit, hNe]
  | alist entries count =>
      by_cases h : count ≥ 8
      · simp [pureBucketPut, h, pureBucketHit, hNe, alistToTable_eq_alistLookup]
      · have hNe' : k ≠ other := fun eq => hNe eq.symm
        simp [pureBucketPut, h, pureBucketHit, alistLookup, hNe']

/-- Call-local `pure-dispatch-cache` check gated by `active`, `quiet`, and
`stockCurrent` (`pure-dispatch-bucket-check?`). -/
def pureDispatchCheck {K : Type} [DecidableEq K]
    (active quiet stockCurrent : Bool)
    (bucket : PureBucket K) (k : K) (rev : Nat) (reference : Bool) : Bool :=
  if active && quiet && stockCurrent then
    if pureBucketHit bucket k rev then true else reference
  else
    reference

/-- Permanent revocation (`%revoke-pure-dispatch-cache!` setting `active = false`)
guarantees exact fallback to the reference validator regardless of cached entries. -/
theorem pureDispatchCheck_revoked_uses_reference {K : Type} [DecidableEq K]
    (quiet stockCurrent : Bool) (bucket : PureBucket K) (k : K) (rev : Nat)
    (reference : Bool) :
    pureDispatchCheck false quiet stockCurrent bucket k rev reference = reference := rfl

/-- Any active read observer (`quiet = false`) or non-stock validator revision
(`stockCurrent = false`) bypasses the cache and uses the reference validator. -/
theorem pureDispatchCheck_nonquiet_or_nonstock_uses_reference {K : Type} [DecidableEq K]
    (active quiet stockCurrent : Bool) (bucket : PureBucket K) (k : K) (rev : Nat)
    (reference : Bool) (hBypass : quiet = false ∨ stockCurrent = false) :
    pureDispatchCheck active quiet stockCurrent bucket k rev reference = reference := by
  rcases hBypass with rfl | rfl <;> simp [pureDispatchCheck]

/-! ## 4. O(1) Recursive `active-set` Cycle Parity (`recursive/cache.ss`) -/

/-- Paired active recursion path list and O(1) membership table. -/
structure ActiveSetState (K : Type) where
  activeList : List K
  activeSet : K → Bool

/-- Invariant: `activeSet` agrees exactly with `activeList` membership and the
active path has no duplicate keys (since entering a duplicate triggers `'cycle`). -/
def ActiveSetParity {K : Type} (st : ActiveSetState K) : Prop :=
  st.activeList.Nodup ∧ ∀ k, st.activeSet k = true ↔ k ∈ st.activeList

/-- Empty initial state satisfies `ActiveSetParity`. -/
def ActiveSetState.empty (K : Type) : ActiveSetState K :=
  { activeList := [], activeSet := fun _ => false }

theorem ActiveSetState.empty_parity (K : Type) :
    ActiveSetParity (ActiveSetState.empty K) := by
  refine ⟨List.nodup_nil, ?_⟩
  intro k
  simp [ActiveSetState.empty]

/-- Push a fresh (non-cyclic) key before evaluating (`hash-put! active-set input #t`). -/
def enterActive {K : Type} [DecidableEq K] (st : ActiveSetState K) (input : K) :
    ActiveSetState K :=
  { activeList := input :: st.activeList
    activeSet := fun k => if k = input then true else st.activeSet k }

/-- Pop the head key immediately after evaluating (`hash-remove! active-set input`). -/
def exitActive {K : Type} [DecidableEq K] (st : ActiveSetState K) (input : K) :
    ActiveSetState K :=
  { activeList := st.activeList.tail
    activeSet := fun k => if k = input then false else st.activeSet k }

/-- Pushing a non-active key preserves exact O(1) `active-set` parity. -/
theorem enterActive_preserves_parity {K : Type} [DecidableEq K]
    (st : ActiveSetState K) (input : K)
    (hPar : ActiveSetParity st) (hFresh : st.activeSet input = false) :
    ActiveSetParity (enterActive st input) := by
  rcases hPar with ⟨hNodup, hMem⟩
  have hNotMem : input ∉ st.activeList := by
    intro hIn
    have hTrue := (hMem input).mpr hIn
    rw [hFresh] at hTrue
    cases hTrue
  refine ⟨List.nodup_cons.mpr ⟨hNotMem, hNodup⟩, ?_⟩
  intro k
  simp only [enterActive, List.mem_cons]
  by_cases hEq : k = input
  · subst hEq; simp
  · simp [hEq, hMem k]

/-- Popping the head key after recursive evaluation restores exact parity with
the caller's active path. -/
theorem exitActive_after_enter_restores {K : Type} [DecidableEq K]
    (st : ActiveSetState K) (input : K)
    (hPar : ActiveSetParity st) (hFresh : st.activeSet input = false) :
    ActiveSetParity (exitActive (enterActive st input) input) := by
  rcases hPar with ⟨hNodup, hMem⟩
  refine ⟨hNodup, ?_⟩
  intro k
  simp only [exitActive, enterActive, List.tail_cons]
  by_cases hEq : k = input
  · subst hEq
    simp only [↓reduceIte, Bool.false_eq_true, false_iff]
    intro hIn
    have hTrue := (hMem k).mpr hIn
    rw [hFresh] at hTrue
    cases hTrue
  · simp [hEq, hMem k]

end LeanPoo.Proof.Gerbil.RuntimeCacheAlignment
