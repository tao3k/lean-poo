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
5. **Sealed property iterators & inlined delay-allowance relay
   (`testing/property/generator.ss`, `testing/property/model.ss`)**:
   - `%sources-map-iterator` relays live caller `delay-allowance` across
     user-supplied coroutine resumes and clears the relay field on normal return.
   - `%chain-iterator` yields `first ++ second` and is EOF-idempotent.
   - `%deletion-iterator` yields exactly `list-deletion-count size minimum`
     structural block deletions and terminates strictly.
6. **Single-lookup sentinel override equivalence (`object/observation.ss`)**:
   Single-pass `hash-ref` with `absent-value` guarded by explicit `overrides`
   presence agrees identically with two-step `hash-key?` + `hash-ref`,
   preventing `#f`-table / `#f`-value aliasing while retaining genuine `#f`
   overrides.
7. **Packed-graph direction bitmask invariant (`graph/schedule.ss`, `graph/scc.ss`)**:
   The 2-bit direction mask (`0..3`) shared by `%packed-rows` and
   `compact-graph` stays within `< 4` (fixnum domain) and certifies monotonic
   edge ordering whenever bits `1` or `2` survive.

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

/-! ## 5. Sealed Property Iterators & Delay-Allowance Relay (`testing/property/generator.ss`, `testing/property/model.ss`) -/

/-- Meet two optional delay budgets (`none` = unbounded, `some 0` = exhausted),
matching `meet-delay-allowance` in `testing/property/generator.ss`. -/
def relayMeet : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

theorem relayMeet_none_left (b : Option Nat) : relayMeet none b = b := rfl

theorem relayMeet_none_right (a : Option Nat) : relayMeet a none = a := by
  cases a <;> rfl

theorem relayMeet_comm (a b : Option Nat) : relayMeet a b = relayMeet b a := by
  cases a <;> cases b <;> simp [relayMeet, Nat.min_comm]

theorem relayMeet_assoc (a b c : Option Nat) :
    relayMeet (relayMeet a b) c = relayMeet a (relayMeet b c) := by
  cases a <;> cases b <;> cases c <;> simp [relayMeet, Nat.min_assoc]

/-- Effective delay allowance seen inside a resumed iterator or user-supplied
coroutine (`delay-allowance`): meets `retained`, `savedDynamic` (possibly stale
in a user coroutine), and the cursor's live `relay` field. -/
def effectiveRelayAllowance (retained savedDynamic relay : Option Nat) : Option Nat :=
  relayMeet retained (relayMeet savedDynamic relay)

/-- Mutable relay slot carried directly on `%sources-map-iterator`. -/
structure SourcesRelayState where
  allowance : Option Nat
  deriving DecidableEq, Repr

/-- One `next!` pull on `%sources-map-iterator`: installs the caller's live
budget into `allowance`, evaluates the inner pull (reading the relay), and
clears `allowance` to `none` on normal return (`begin0`). -/
def relayPull (callerBudget retained savedDynamic : Option Nat) :
    Option Nat × SourcesRelayState :=
  let installed : SourcesRelayState := ⟨callerBudget⟩
  let observed := effectiveRelayAllowance retained savedDynamic installed.allowance
  let cleared : SourcesRelayState := ⟨none⟩
  (observed, cleared)

/-- Even if a paused user-supplied coroutine restores an unbounded or looser
`savedDynamic` budget, the inlined cursor relay enforces `≤ b` whenever the
live caller supplies `some b`. -/
theorem relayPull_enforces_incoming_budget (b : Nat) (retained savedDynamic : Option Nat) :
    ∃ eff, (relayPull (some b) retained savedDynamic).1 = some eff ∧ eff ≤ b := by
  cases retained with
  | none =>
      cases savedDynamic with
      | none => exact ⟨b, rfl, Nat.le_refl b⟩
      | some s => exact ⟨min s b, rfl, Nat.min_le_right s b⟩
  | some r =>
      cases savedDynamic with
      | none => exact ⟨min r b, rfl, Nat.min_le_right r b⟩
      | some s =>
          refine ⟨min r (min s b), rfl, ?_⟩
          exact Nat.le_trans (Nat.min_le_right r (min s b)) (Nat.min_le_right s b)

/-- Normal return (`begin0`) always clears the relay slot back to `none`. -/
theorem relayPull_clears_after_return (callerBudget retained savedDynamic : Option Nat) :
    (relayPull callerBudget retained savedDynamic).2.allowance = none := rfl

/-- Sealed `%chain-iterator` state chaining two lazy streams (`bind-sample`). -/
structure ChainState (α : Type) where
  first : List α
  second : List α
  onFirst : Bool
  deriving DecidableEq, Repr

/-- Single `next!` step on `%chain-iterator`. -/
def chainStep {α : Type} (st : ChainState α) : Option α × ChainState α :=
  if st.onFirst then
    match st.first with
    | x :: xs => (some x, { st with first := xs })
    | [] =>
        match st.second with
        | y :: ys => (some y, { first := [], second := ys, onFirst := false })
        | [] => (none, { first := [], second := [], onFirst := false })
  else
    match st.second with
    | y :: ys => (some y, { st with second := ys })
    | [] => (none, st)

/-- Drain a `%chain-iterator` to EOF (`#!eof`). -/
def chainDrain {α : Type} (st : ChainState α) : List α :=
  let rec go : Nat → ChainState α → List α
    | 0, _ => []
    | fuel + 1, cur =>
        match chainStep cur with
        | (none, _) => []
        | (some x, next) => x :: go fuel next
  go (st.first.length + st.second.length + 1) st

private theorem chainDrain_go_second {α : Type} :
    ∀ (fuel : Nat) (first second : List α),
      second.length < fuel →
      chainDrain.go fuel ⟨first, second, false⟩ = second := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ n ih =>
      intro first second h
      cases second with
      | nil => simp [chainDrain.go, chainStep]
      | cons y ys =>
          simp only [chainDrain.go, chainStep, Bool.false_eq_true, ↓reduceIte]
          congr 1
          exact ih first ys (by simp at h; omega)

private theorem chainDrain_go_first {α : Type} :
    ∀ (fuel : Nat) (first second : List α),
      first.length + second.length < fuel →
      chainDrain.go fuel ⟨first, second, true⟩ = first ++ second := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ n ih =>
      intro first second h
      cases first with
      | nil =>
          cases second with
          | nil => simp [chainDrain.go, chainStep]
          | cons y ys =>
              simp only [chainDrain.go, chainStep, ↓reduceIte, List.nil_append]
              congr 1
              exact chainDrain_go_second n [] ys (by simp at h; omega)
      | cons x xs =>
          simp only [chainDrain.go, chainStep, ↓reduceIte, List.cons_append]
          congr 1
          exact ih xs second (by simp at h; omega)

/-- Draining a fresh `%chain-iterator` yields exact concatenation `first ++ second`. -/
theorem chainDrain_eq_append {α : Type} (first second : List α) :
    chainDrain ⟨first, second, true⟩ = first ++ second := by
  exact chainDrain_go_first (first.length + second.length + 1) first second (by omega)

/-- EOF idempotence: once `%chain-iterator` reaches `onFirst = false, second = []`,
every further pull returns `none` with unchanged state. -/
theorem chainStep_eof_idempotent {α : Type} (first : List α) :
    chainStep (⟨first, [], false⟩ : ChainState α) = (none, ⟨first, [], false⟩) := rfl

/-- Exact reference count `list-deletion-count` from `testing/property/generator.ss`. -/
def listDeletionCount (size minimum : Nat) : Nat :=
  let rec go (width acc : Nat) : Nat :=
    if width = 0 then acc
    else go (width / 2) (acc + size / width)
  termination_by width
  decreasing_by omega
  go (size - minimum) 0

/-- Number of blocks yielded at one fixed `width > 0` starting from `start`,
matching `%deletion-iterator`'s `(fx<= (+ start width) (- size width))` step loop. -/
def deletionBlocksFrom (size width start : Nat) : Nat :=
  if width = 0 then 0
  else if start + width ≤ size then
    1 + deletionBlocksFrom size width (start + width)
  else 0
termination_by size + width - start
decreasing_by omega

/-- Exact block count from `start = 0`: `deletionBlocksFrom size width 0 = size / width`. -/
private theorem deletionBlocksFrom_eq_div (size width : Nat) (hPos : 0 < width) (k : Nat) :
    deletionBlocksFrom size width (k * width) = (size - k * width) / width := by
  unfold deletionBlocksFrom
  have hNe : width ≠ 0 := Nat.ne_of_gt hPos
  simp only [hNe, ↓reduceIte]
  by_cases hLe : k * width + width ≤ size
  · simp only [hLe, ↓reduceIte]
    have hStep : k * width + width = (k + 1) * width := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hStep]
    have ih := deletionBlocksFrom_eq_div size width hPos (k + 1)
    rw [ih]
    have hGe : width ≤ size - k * width := by omega
    have hDiv := Nat.div_eq_sub_div hPos hGe
    have hSub : size - k * width - width = size - (k + 1) * width := by omega
    rw [hSub] at hDiv
    omega
  · simp only [hLe, ↓reduceIte]
    have hLt : size - k * width < width := by omega
    exact (Nat.div_eq_of_lt hLt).symm
termination_by size - k * width
decreasing_by
  have : k * width + width = (k + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Total elements yielded by `%deletion-iterator` starting at `(width, start = 0)`. -/
def deletionIterYielded (size width : Nat) : Nat :=
  if width = 0 then 0
  else deletionBlocksFrom size width 0 + deletionIterYielded size (width / 2)
termination_by width
decreasing_by omega

private theorem listDeletionCount_go_eq (size width acc : Nat) :
    listDeletionCount.go size width acc = acc + deletionIterYielded size width := by
  unfold listDeletionCount.go deletionIterYielded
  by_cases h : width = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hPos : 0 < width := Nat.pos_of_ne_zero h
    have hBlk : deletionBlocksFrom size width 0 = size / width := by
      have := deletionBlocksFrom_eq_div size width hPos 0
      simpa using this
    rw [hBlk, listDeletionCount_go_eq size (width / 2) (acc + size / width)]
    omega
termination_by width
decreasing_by omega

/-- `%deletion-iterator` yields the exact count declared by `list-deletion-count`. -/
theorem deletionIter_yielded_eq_count (size minimum : Nat) :
    deletionIterYielded size (size - minimum) = listDeletionCount size minimum := by
  unfold listDeletionCount
  rw [listDeletionCount_go_eq, Nat.zero_add]

/-! ## 6. Single-Lookup Sentinel Override Equivalence (`object/observation.ss`) -/

/-- Outcome of a single `hash-ref` with a fresh private `absent-value` sentinel. -/
inductive SentinelLookup (V : Type) where
  | absent
  | value (v : V)
  deriving DecidableEq, Repr

/-- Single hash probe returning `SentinelLookup.absent` when key is missing. -/
def sentinelProbe {K V : Type} (tbl : K → Option V) (k : K) : SentinelLookup V :=
  match tbl k with
  | none => .absent
  | some v => .value v

/-- Reference two-step check (`(and overrides (hash-key? overrides slot) (eq? value (hash-ref overrides slot)))`). -/
def twoStepOverrideMatch {K V : Type} [DecidableEq V]
    (overrides? : Option (K → Option V)) (slot : K) (value : V) : Bool :=
  match overrides? with
  | none => false
  | some tbl =>
      match tbl slot with
      | none => false
      | some v => decide (value = v)

/-- Guarded single-lookup sentinel check (`object/observation.ss`):
checks `overrides?` presence AND `override ≠ absent-value` BEFORE comparing `value = override`. -/
def singleLookupOverrideMatch {K V : Type} [DecidableEq V]
    (overrides? : Option (K → Option V)) (slot : K) (value : V) : Bool :=
  match overrides? with
  | none => false
  | some tbl =>
      match sentinelProbe tbl slot with
      | .absent => false
      | .value v => decide (value = v)

/-- Exact equivalence between the single-lookup sentinel check and the two-step
`hash-key?` + `hash-ref` check for all optional override tables and values. -/
theorem singleLookupOverrideMatch_eq_twoStep {K V : Type} [DecidableEq V]
    (overrides? : Option (K → Option V)) (slot : K) (value : V) :
    singleLookupOverrideMatch overrides? slot value =
      twoStepOverrideMatch overrides? slot value := by
  cases overrides? with
  | none => rfl
  | some tbl =>
      cases hSlot : tbl slot <;>
        simp [singleLookupOverrideMatch, twoStepOverrideMatch, sentinelProbe, hSlot]

/-- Non-aliasing regression: when `overrides` is absent (`#f`), a `#f` value
never falsely matches an override. -/
theorem singleLookupOverrideMatch_none_false {K : Type} (slot : K) :
    singleLookupOverrideMatch (K := K) (V := Bool) none slot false = false := rfl

/-- Positive regression: an explicit stored `#f` override IS matched when
`value = false`. -/
theorem singleLookupOverrideMatch_present_false {K : Type} [DecidableEq K] (slot : K) :
    singleLookupOverrideMatch (some fun k => if k = slot then some false else none) slot false = true := by
  simp [singleLookupOverrideMatch, sentinelProbe]

/-! ## 7. Packed-Graph Direction Bitmask Invariant (`graph/schedule.ss`, `graph/scc.ss`) -/

/-- Update the 2-bit monotonic direction mask (`3` = both bits set, bit `0` =
decreasing `dst ≤ src`, bit `1` = increasing `dst ≥ src`) for one edge `(src, dst)`,
matching `%packed-rows` (`graph/schedule.ss`) and `compact-graph` (`graph/scc.ss`). -/
def updateDirectionMask (dir src dst : Nat) : Nat :=
  if dst < src then dir &&& 1
  else if src < dst then dir &&& 2
  else dir

/-- Fold `updateDirectionMask` over an edge list starting from `3`. -/
def foldDirectionMask (edges : List (Nat × Nat)) : Nat :=
  edges.foldl (fun dir e => updateDirectionMask dir e.1 e.2) 3

/-- Single-step domain preservation: `dir < 4 → updateDirectionMask dir src dst < 4`. -/
theorem updateDirectionMask_lt_four (dir src dst : Nat) (h : dir < 4) :
    updateDirectionMask dir src dst < 4 := by
  unfold updateDirectionMask
  by_cases h1 : dst < src
  · simp only [h1, ↓reduceIte]
    have : dir &&& 1 ≤ 1 := Nat.and_le_right
    omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : src < dst
    · simp only [h2, ↓reduceIte]
      have : dir &&& 2 ≤ 2 := Nat.and_le_right
      omega
    · simp only [h2, ↓reduceIte]
      exact h

private theorem foldl_updateDirectionMask_lt_four :
    ∀ (edges : List (Nat × Nat)) (dir : Nat),
      dir < 4 → edges.foldl (fun d e => updateDirectionMask d e.1 e.2) dir < 4 := by
  intro edges
  induction edges with
  | nil => intro dir h; exact h
  | cons e rest ih =>
      intro dir h
      exact ih (updateDirectionMask dir e.1 e.2) (updateDirectionMask_lt_four dir e.1 e.2 h)

/-- Every `%packed-rows` / `compact-graph` direction mask satisfies `< 4`,
certifying its `:fixnum` contract (`0..3`). -/
theorem foldDirectionMask_lt_four (edges : List (Nat × Nat)) :
    foldDirectionMask edges < 4 :=
  foldl_updateDirectionMask_lt_four edges 3 (by decide)

private theorem foldl_dir_bit0_zero :
    ∀ (edges : List (Nat × Nat)) (dir : Nat),
      dir &&& 1 = 0 →
      (edges.foldl (fun d e => updateDirectionMask d e.1 e.2) dir) &&& 1 = 0 := by
  intro edges
  induction edges with
  | nil => intro dir h; exact h
  | cons e rest ih =>
      intro dir h
      apply ih
      unfold updateDirectionMask
      by_cases h1 : e.2 < e.1
      · simp [h1, h]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : e.1 < e.2
        · simp only [h2, ↓reduceIte]
          have h12 : (2 : Nat) &&& 1 = 0 := rfl
          rw [Nat.and_assoc, h12, Nat.and_zero]
        · simp [h2, h]

private theorem foldl_dir_bit1_zero :
    ∀ (edges : List (Nat × Nat)) (dir : Nat),
      dir &&& 2 = 0 →
      (edges.foldl (fun d e => updateDirectionMask d e.1 e.2) dir) &&& 2 = 0 := by
  intro edges
  induction edges with
  | nil => intro dir h; exact h
  | cons e rest ih =>
      intro dir h
      apply ih
      unfold updateDirectionMask
      by_cases h1 : e.2 < e.1
      · simp only [h1, ↓reduceIte]
        have h21 : (1 : Nat) &&& 2 = 0 := rfl
        rw [Nat.and_assoc, h21, Nat.and_zero]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : e.1 < e.2
        · simp [h2, h]
        · simp [h2, h]

private theorem foldl_dir_bit0_cert :
    ∀ (edges : List (Nat × Nat)) (dir : Nat),
      (edges.foldl (fun d e => updateDirectionMask d e.1 e.2) dir) &&& 1 = 1 →
      ∀ e ∈ edges, e.2 ≤ e.1 := by
  intro edges
  induction edges with
  | nil => intro _ _ e h; cases h
  | cons hd tl ih =>
      intro dir hBit e hMem
      simp only [List.foldl_cons] at hBit
      rcases List.mem_cons.mp hMem with rfl | hTail
      · by_cases hLe : e.2 ≤ e.1
        · exact hLe
        · have hLt : e.1 < e.2 := Nat.lt_of_not_le hLe
          have hNotLt : ¬ e.2 < e.1 := by omega
          have hZero : updateDirectionMask dir e.1 e.2 &&& 1 = 0 := by
            simp only [updateDirectionMask, hNotLt, hLt, ↓reduceIte]
            have h12 : (2 : Nat) &&& 1 = 0 := rfl
            rw [Nat.and_assoc, h12, Nat.and_zero]
          have hFin := foldl_dir_bit0_zero tl (updateDirectionMask dir e.1 e.2) hZero
          rw [hFin] at hBit
          cases hBit
      · exact ih (updateDirectionMask dir hd.1 hd.2) hBit e hTail

private theorem foldl_dir_bit1_cert :
    ∀ (edges : List (Nat × Nat)) (dir : Nat),
      (edges.foldl (fun d e => updateDirectionMask d e.1 e.2) dir) &&& 2 = 2 →
      ∀ e ∈ edges, e.1 ≤ e.2 := by
  intro edges
  induction edges with
  | nil => intro _ _ e h; cases h
  | cons hd tl ih =>
      intro dir hBit e hMem
      simp only [List.foldl_cons] at hBit
      rcases List.mem_cons.mp hMem with rfl | hTail
      · by_cases hLe : e.1 ≤ e.2
        · exact hLe
        · have hLt : e.2 < e.1 := Nat.lt_of_not_le hLe
          have hZero : updateDirectionMask dir e.1 e.2 &&& 2 = 0 := by
            simp only [updateDirectionMask, hLt, ↓reduceIte]
            have h21 : (1 : Nat) &&& 2 = 0 := rfl
            rw [Nat.and_assoc, h21, Nat.and_zero]
          have hFin := foldl_dir_bit1_zero tl (updateDirectionMask dir e.1 e.2) hZero
          rw [hFin] at hBit
          cases hBit
      · exact ih (updateDirectionMask dir hd.1 hd.2) hBit e hTail

/-- Bit `0` surviving in `foldDirectionMask` certifies every captured edge is
decreasing (`dst ≤ src`). -/
theorem foldDirectionMask_bit0_decreasing (edges : List (Nat × Nat))
    (hBit : foldDirectionMask edges &&& 1 = 1) :
    ∀ e ∈ edges, e.2 ≤ e.1 :=
  foldl_dir_bit0_cert edges 3 hBit

/-- Bit `1` surviving in `foldDirectionMask` certifies every captured edge is
increasing (`src ≤ dst`). -/
theorem foldDirectionMask_bit1_increasing (edges : List (Nat × Nat))
    (hBit : foldDirectionMask edges &&& 2 = 2) :
    ∀ e ∈ edges, e.1 ≤ e.2 :=
  foldl_dir_bit1_cert edges 3 hBit

/-!
## 8. Parametric template nominal preservation and `defspecializer` agreement

Models parametric template nominal preservation and compile-time specializers in `gerbil-poo`:
- `support/rationaldict.ss` (`deftemplate {V} RationalDictOf`,
  `definstance rationaldict`, `RBTreeOf::template-root`, and `struct-copy`
  preservation in `rationaldict-put` / `rationaldict-remove`),
- `support/option.ss` (`SomeOf`, `Option`, `option-ref/some`, `map/option/some`),
- `object/*.ss` and `mop/clos/dispatch.ss` (`defspecializer` fast paths that
  skip runtime type/tag guards once `gxc -O1` statically proves the domain).
-/

/-- Abstract nominal instance of a parametric dictionary template
(`RationalDictOf V`), tagging each concrete `definstance` with its distinct
runtime class identity `tag`. -/
structure NominalDict (Tag K V : Type) where
  tag : Tag
  entries : List (K × V)
  deriving DecidableEq, Repr

/-- Persistent update matching `rationaldict-put`: copies the concrete struct
descriptor (`struct-copy dict`) while replacing the backing `RBTreeOf` root. -/
def nominalDictPut {Tag K V : Type} (eqK : K → K → Bool)
    (d : NominalDict Tag K V) (k : K) (v : V) : NominalDict Tag K V :=
  { d with entries := (k, v) :: d.entries.filter (fun kv => !eqK kv.1 k) }

/-- Persistent removal matching `rationaldict-remove`: preserves `d.tag` via
`struct-copy dict` while updating the backing `RBTreeOf` root. -/
def nominalDictRemove {Tag K V : Type} (eqK : K → K → Bool)
    (d : NominalDict Tag K V) (k : K) : NominalDict Tag K V :=
  { d with entries := d.entries.filter (fun kv => !eqK kv.1 k) }

theorem nominalDictPut_preserves_tag {Tag K V : Type} (eqK : K → K → Bool)
    (d : NominalDict Tag K V) (k : K) (v : V) :
    (nominalDictPut eqK d k v).tag = d.tag := rfl

theorem nominalDictRemove_preserves_tag {Tag K V : Type} (eqK : K → K → Bool)
    (d : NominalDict Tag K V) (k : K) :
    (nominalDictRemove eqK d k).tag = d.tag := rfl

theorem nominalDictTag_distinct_refuses_foreign {Tag K V : Type}
    {t₁ t₂ : Tag} (hNe : t₁ ≠ t₂) (d : NominalDict Tag K V) (hTag : d.tag = t₁) :
    d.tag ≠ t₂ := by
  rw [hTag]
  exact hNe

/-- Abstract runtime value for `support/option.ss` (`#f`, any `(SomeOf T)`
instance carrying its nominal tag `Tag`, or an unrelated non-option value). -/
inductive OptionCarrier (Tag α : Type) where
  | absent
  | some (tag : Tag) (value : α)
  | other
  deriving DecidableEq, Repr

/-- Generic `option-ref` in `support/option.ss`. -/
def genericOptionRef {Tag α : Type} : OptionCarrier Tag α → Option α
  | .some _ v => some v
  | .absent => none
  | .other => none

/-- Specialized `option-ref/some` worker invoked when `gxc` proves `(SomeOf T)`. -/
def specializedOptionRef {α : Type} (v : α) : Option α :=
  some v

/-- Generic `map/option` in `support/option.ss`: maps any `(SomeOf T)` instance
into the canonical `Some` instance (`defaultTag`) and returns non-`SomeOf`
inputs unchanged. -/
def genericMapOption {Tag α β : Type} (defaultTag : Tag) (f : α → β) :
    OptionCarrier Tag α → OptionCarrier Tag β
  | .some _ v => .some defaultTag (f v)
  | .absent => .absent
  | .other => .other

/-- Specialized `map/option/some` worker invoked when `gxc` proves `(SomeOf T)`. -/
def specializedMapOption {Tag α β : Type} (defaultTag : Tag) (f : α → β) (v : α) :
    OptionCarrier Tag β :=
  .some defaultTag (f v)

theorem optionRef_specializer_agrees {Tag α : Type} (tag : Tag) (v : α) :
    genericOptionRef (.some tag v) = specializedOptionRef v := rfl

theorem mapOption_specializer_agrees {Tag α β : Type} (defaultTag tag : Tag)
    (f : α → β) (v : α) :
    genericMapOption defaultTag f (.some tag v) = specializedMapOption defaultTag f v := rfl

/-- Generic entry guarded by a runtime admission predicate `admit` (such as
`(object? self)` or `(symbol? name)`). -/
def guardedGeneric {α β : Type} (admit : α → Bool) (fast fallback : α → β) (x : α) : β :=
  if admit x then fast x else fallback x

/-- Any `defspecializer` whose worker `fast` matches the admitted branch of
`guardedGeneric` has identical observable behavior across its statically proven
domain (`admit x = true`). -/
theorem specializer_agrees_on_admitted {α β : Type}
    (admit : α → Bool) (fast fallback : α → β) (x : α) (hAdmit : admit x = true) :
    guardedGeneric admit fast fallback x = fast x := by
  simp [guardedGeneric, hAdmit]

/-- Composing two domain-admitted specializers (e.g., `class-target-distance/object`
calling `argument-clos-class/object`, or `hash<-object/object` calling
`force-object/object`) preserves exact equivalence with the unspecialized chain. -/
theorem specializer_compose_chain {α β γ : Type}
    (admit₁ : α → Bool) (fast₁ fallback₁ : α → β)
    (admit₂ : β → Bool) (fast₂ fallback₂ : β → γ)
    (x : α) (h₁ : admit₁ x = true) (h₂ : admit₂ (fast₁ x) = true) :
    guardedGeneric admit₂ fast₂ fallback₂ (guardedGeneric admit₁ fast₁ fallback₁ x) =
      fast₂ (fast₁ x) := by
  rw [specializer_agrees_on_admitted admit₁ fast₁ fallback₁ x h₁]
  exact specializer_agrees_on_admitted admit₂ fast₂ fallback₂ (fast₁ x) h₂

/-!
## 9. SMP-locked weak cache admission, continuation-free predicates & uint16 codec

Models SMP-locked weak/cache registries, big-endian uint16 codecs, and continuation-free predicates in `gerbil-poo`:
- `table/validation.ss` (`table-shape-checker`), `table/order.ss`
  (`%table-comparer-versions`), `graph/feedback/builder.ss` (`member-builders`),
  `number/modular.ss` (`UIntN`/`IntN`), `types/scalar-codecs.ss` (`BytesN`),
  `mop/clos/classes.ss` & `mop/clos/objects.ss` (locked `make-hash-table-eq`/
  `make-hash-table-eqv` registries with validation outside lock);
- `support/io.ss` (`marshal-uint16` / `unmarshal-uint16` zero-alloc big-endian
  two-byte codec);
- `number/polynomial.ss` (`vector-index-right`), `types/associative.ss`
  (`Map.` `.element?` via `hash-find`), `types/sequences.ss` (`Tuple.`), and
  `types/combinations.ss` (`Or.` / `Union.`) continuation-free tail loops.
-/

/-- Abstract state of a locked weak admission cache (`table-shape-checker`):
validation runs outside the lock and inserts the key only upon acceptance. -/
def lockedAdmit {K : Type} [DecidableEq K]
    (validate : K → Bool) (cache : List K) (k : K) : Bool × List K :=
  if k ∈ cache then (true, cache)
  else if validate k then (true, k :: cache)
  else (false, cache)

theorem lockedAdmit_second_call_hits_cache {K : Type} [DecidableEq K]
    (validate : K → Bool) (cache : List K) (k : K) (hValid : validate k = true) :
    let (_, cache₁) := lockedAdmit validate cache k
    lockedAdmit validate cache₁ k = (true, cache₁) := by
  by_cases hMem : k ∈ cache
  · simp [lockedAdmit, hMem]
  · simp [lockedAdmit, hMem, hValid]

/-- Zero-alloc big-endian `uint16` encoding matching `support/io.ss` `marshal-uint16`. -/
def encodeU16 (n : Nat) : Nat × Nat :=
  (n / 256, n % 256)

/-- Big-endian `uint16` decoding matching `support/io.ss` `unmarshal-uint16`. -/
def decodeU16 (bytes : Nat × Nat) : Nat :=
  bytes.2 + bytes.1 * 256

theorem uint16_bigEndian_roundtrip (n : Nat) :
    decodeU16 (encodeU16 n) = n := by
  simp only [encodeU16, decodeU16]
  omega

/-- Continuation-free backward scan matching `number/polynomial.ss` `vector-index-right`. -/
def vectorIndexRightLoop {α : Type} (pred : α → Bool) (xs : List α) : Nat → Option Nat
  | 0 => none
  | i + 1 =>
    match xs[i]? with
    | some v => if pred v then some i else vectorIndexRightLoop pred xs i
    | none => vectorIndexRightLoop pred xs i

/-- Direct list specification: find the largest valid index satisfying `pred`. -/
def vectorIndexRightSpec {α : Type} (pred : α → Bool) (xs : List α) : Option Nat :=
  (List.range xs.length).reverse.find? (fun i =>
    match xs[i]? with
    | some v => pred v
    | none => false)

private theorem vectorIndexRightLoop_eq_rangeReverse {α : Type} (pred : α → Bool)
    (xs : List α) : ∀ n,
    vectorIndexRightLoop pred xs n =
      (List.range n).reverse.find? (fun i =>
        match xs[i]? with
        | some v => pred v
        | none => false)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.find?_cons]
    simp only [vectorIndexRightLoop]
    cases hGet : xs[n]? with
    | none =>
      exact vectorIndexRightLoop_eq_rangeReverse pred xs n
    | some v =>
      cases hPred : pred v <;> simp [hPred, vectorIndexRightLoop_eq_rangeReverse pred xs n]

theorem vectorIndexRight_matches_tail_loop {α : Type} (pred : α → Bool) (xs : List α) :
    vectorIndexRightLoop pred xs xs.length = vectorIndexRightSpec pred xs :=
  vectorIndexRightLoop_eq_rangeReverse pred xs xs.length

/-- Continuation-free `Map.` `.element?` (`(not (hash-find (lambda (k v) (not (ok k v))) x))`)
agrees with universal entry satisfaction `entries.all ok`. -/
theorem mapAllEntries_eq_not_anyInvalid {K V : Type}
    (ok : K → V → Bool) (entries : List (K × V)) :
    (entries.find? (fun kv => !(ok kv.1 kv.2))).isNone =
      entries.all (fun kv => ok kv.1 kv.2) := by
  induction entries with
  | nil => rfl
  | cons kv rest ih =>
    simp only [List.find?_cons, List.all_cons]
    cases hOk : ok kv.1 kv.2
    · simp
    · simp [ih]

/-- Continuation-free forward discriminant scan matching `Or.` `.discriminant<-`. -/
def firstMatchIdx {α : Type} (pred : α → Bool) : List α → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => if pred x then some i else firstMatchIdx pred xs (i + 1)

theorem firstMatchIdx_none_iff_all_false {α : Type} (pred : α → Bool) (xs : List α) :
    ∀ offset, firstMatchIdx pred xs offset = none ↔ xs.all (fun x => !pred x) = true := by
  induction xs with
  | nil => intro offset; simp [firstMatchIdx]
  | cons x rest ih =>
    intro offset
    simp only [firstMatchIdx, List.all_cons]
    cases hPred : pred x
    · simp [ih (offset + 1)]
    · simp

/-!
## 10. Sentinel table lookup, structural trie removal & continuation-free SCC scan

Models the continuation-free lookup and removal invariants in `gerbil-poo`:
- `table/protocol.ss` (`.key?` and `.ref/opt` backed by private `%absent-table-value`
  sentinel and hoisted `%return-absent-table-value` thunk, preserving stored `#f`);
- `trie/protocol.ss` (`.remove-from-subtrie` structural identity reuse via
  `(if (eq? next child) t ...)` matching early-return continuation semantics);
- `graph/scc.ss` (`sparse-ordinal-backward` boolean tail-recursive spill budget
  check replacing `let/cc decline`).
-/

/-- Result carrier of calling `.ref t key %return-absent-table-value`: either a
stored value `val v` (which may itself be `false`) or the private `absent` sentinel. -/
inductive SentinelProbe (V : Type) where
  | absent
  | val (v : V)
  deriving DecidableEq, Repr

/-- Sentinel-based `.key?` in `table/protocol.ss`. -/
def tableSentinelKey {V : Type} : SentinelProbe V → Bool
  | .absent => false
  | .val _ => true

/-- Sentinel-based `.ref/opt` in `table/protocol.ss`. -/
def tableSentinelRefOpt {V : Type} : SentinelProbe V → Option V
  | .absent => none
  | .val v => some v

theorem tableSentinelLookup_preserves_stored_false :
    tableSentinelKey (.val false) = true ∧
    tableSentinelRefOpt (.val false) = some false ∧
    tableSentinelKey (SentinelProbe.absent : SentinelProbe Bool) = false ∧
    tableSentinelRefOpt (SentinelProbe.absent : SentinelProbe Bool) = none := by
  decide

theorem tableSentinelKey_iff_refOpt_isSome {V : Type} (p : SentinelProbe V) :
    tableSentinelKey p = (tableSentinelRefOpt p).isSome := by
  cases p <;> rfl

/-- Minimal binary trie model for structural-identity removal (`trie/protocol.ss`). -/
inductive MiniTrie (V : Type) where
  | empty
  | leaf (v : V)
  | branch (l r : MiniTrie V)
  deriving DecidableEq, Repr

/-- Path of bit decisions (`false` = left, `true` = right). -/
abbrev BitPath := List Bool

/-- Direct functional removal specification (always rebuilds along the path). -/
def trieRemoveDirect {V : Type} : MiniTrie V → BitPath → MiniTrie V
  | .empty, _ => .empty
  | .leaf _, [] => .empty
  | .leaf v, _ :: _ => .leaf v
  | .branch l r, [] => .branch l r
  | .branch l r, false :: bs => .branch (trieRemoveDirect l bs) r
  | .branch l r, true :: bs => .branch l (trieRemoveDirect r bs)

/-- Structural-equality removal matching `trie/protocol.ss` `.remove-from-subtrie`:
reuses `t` without reconstructing a branch whenever the recursive child is unchanged. -/
def trieRemoveStructural {V : Type} [DecidableEq V] : MiniTrie V → BitPath → MiniTrie V
  | .empty, _ => .empty
  | .leaf _, [] => .empty
  | .leaf v, _ :: _ => .leaf v
  | .branch l r, [] => .branch l r
  | .branch l r, false :: bs =>
    let next := trieRemoveStructural l bs
    if next = l then .branch l r else .branch next r
  | .branch l r, true :: bs =>
    let next := trieRemoveStructural r bs
    if next = r then .branch l r else .branch l next

/-- Whether a path addresses an existing leaf in `t`. -/
def trieHasPath {V : Type} : MiniTrie V → BitPath → Bool
  | .empty, _ => false
  | .leaf _, [] => true
  | .leaf _, _ :: _ => false
  | .branch _ _, [] => false
  | .branch l _, false :: bs => trieHasPath l bs
  | .branch _ r, true :: bs => trieHasPath r bs

theorem trieRemoveDirect_eq_structuralRemove {V : Type} [DecidableEq V]
    (t : MiniTrie V) (p : BitPath) :
    trieRemoveStructural t p = trieRemoveDirect t p := by
  induction t generalizing p with
  | empty => rfl
  | leaf v => cases p <;> rfl
  | branch l r ihl ihr =>
    cases p with
    | nil => rfl
    | cons b bs =>
      cases b
      · simp only [trieRemoveStructural, trieRemoveDirect, ihl bs]
        split <;> simp_all
      · simp only [trieRemoveStructural, trieRemoveDirect, ihr bs]
        split <;> simp_all

theorem trieRemoveUnchanged_preserves_root {V : Type} [DecidableEq V]
    (t : MiniTrie V) (p : BitPath) (hAbsent : trieHasPath t p = false) :
    trieRemoveStructural t p = t := by
  rw [trieRemoveDirect_eq_structuralRemove]
  induction t generalizing p with
  | empty => rfl
  | leaf v =>
    cases p with
    | nil => simp [trieHasPath] at hAbsent
    | cons _ _ => rfl
  | branch l r ihl ihr =>
    cases p with
    | nil => rfl
    | cons b bs =>
      cases b
      · simp only [trieHasPath] at hAbsent
        simp [trieRemoveDirect, ihl bs hAbsent]
      · simp only [trieHasPath] at hAbsent
        simp [trieRemoveDirect, ihr bs hAbsent]

/-- Boolean tail-recursive spill-budget scan matching `graph/scc.ss`
`sparse-ordinal-backward`: each `true` event represents a collision spill that
consumes 1 unit of remaining budget; hitting a collision at `budget = 0` declines. -/
def sparseBackwardScan (budget : Nat) : List Bool → Bool
  | [] => true
  | false :: rest => sparseBackwardScan budget rest
  | true :: rest =>
    match budget with
    | 0 => false
    | b + 1 => sparseBackwardScan b rest

/-- Direct count specification: total collision spills do not exceed `budget`. -/
def sparseBackwardWithinBudget (budget : Nat) (collisions : List Bool) : Bool :=
  decide ((collisions.filter id).length ≤ budget)

theorem sparseBackwardScan_agrees_with_abort (budget : Nat) (collisions : List Bool) :
    sparseBackwardScan budget collisions = sparseBackwardWithinBudget budget collisions := by
  induction collisions generalizing budget with
  | nil => simp [sparseBackwardScan, sparseBackwardWithinBudget]
  | cons c rest ih =>
    cases c
    · simp [sparseBackwardScan, sparseBackwardWithinBudget, ih budget]
    · cases budget with
      | zero => simp [sparseBackwardScan, sparseBackwardWithinBudget]
      | succ b =>
        simp only [sparseBackwardScan, sparseBackwardWithinBudget, List.filter_cons,
                   id_eq, ↓reduceIte, List.length_cons, Nat.succ_le_succ_iff]
        exact ih b

/-!
## 11. Zero-alloc hash iteration, 3-phase SCC return certification & `append-map`

Models the continuation-free certification and zero-intermediate-list refactors in `gerbil-poo`:
- `graph/scc.ss` (`certify-ordinal-return` 3-phase boolean tail-recursive check
  replacing `let/cc reject` and `in-range` iterators);
- `recursive/validation.ss` (`hash-find` missing-reference detection replacing
  `(andmap ... (hash-keys types))`);
- `:std/list/list` left-to-right `append-map` replacing `(apply append (map ...))`
  across `table/delta.ss`, `recursive/validation.ss`, `mop/*`, `types/*`, `testing/*`;
- `testing/type.ss` (`prep-failure` guard replacing `let/cc refuse`).
-/

/-- Sequential 3-phase boolean certification (`mark-roots && follow-chains && verify-bfs`)
matching `graph/scc.ss` `certify-ordinal-return`. -/
def certifyReturnPhases (markRoots followChains verifyBfs : Bool) : Bool :=
  markRoots && followChains && verifyBfs

theorem certifyReturnPhases_iff_all_pass (m f v : Bool) :
    certifyReturnPhases m f v = true ↔ (m = true ∧ f = true ∧ v = true) := by
  cases m <;> cases f <;> cases v <;> decide

/-- `hash-find` missing-reference probe (`recursive/validation.ss`) detects a missing
reference iff at least one declared type key is absent from `sources`. -/
theorem hashFindMissing_iff_exists_absent {K : Type} [DecidableEq K]
    (sources types : List K) :
    (types.find? (fun k => !decide (k ∈ sources))).isSome =
      !(types.all (fun k => decide (k ∈ sources))) := by
  induction types with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.find?_cons, List.all_cons]
    by_cases hMem : k ∈ sources
    · simp [hMem, ih]
    · simp [hMem]

/-- Left-to-right `append-map` implementation matching `:std/list/list` `append-map`:
accumulates mapped chunks in reverse order, then folds with `append`. -/
def stdAppendMapLoop {α β : Type} (f : α → List β) : List α → List (List β) → List β
  | [], acc => acc.foldl (fun tail chunk => chunk ++ tail) []
  | x :: xs, acc => stdAppendMapLoop f xs (f x :: acc)

def stdAppendMap {α β : Type} (f : α → List β) (xs : List α) : List β :=
  stdAppendMapLoop f xs []

private theorem stdAppendMapLoop_eq {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (acc : List (List β)),
      stdAppendMapLoop f xs acc = acc.reverse.flatten ++ (xs.map f).flatten
  | [], acc => by
    simp [stdAppendMapLoop]
  | x :: xs, acc => by
    simp only [stdAppendMapLoop, stdAppendMapLoop_eq f xs (f x :: acc),
               List.reverse_cons, List.flatten_append, List.flatten_cons,
               List.flatten_nil, List.append_nil, List.map_cons, List.append_assoc]

theorem appendMap_eq_flatten_map {α β : Type} (f : α → List β) (xs : List α) :
    stdAppendMap f xs = (xs.map f).flatten := by
  simp [stdAppendMap, stdAppendMapLoop_eq]

/-- Non-continuation preparation guard (`testing/type.ss`): returns the preparation
error receipt on failure, or runs `runBody` on success. -/
def prepFailureGuard {R E : Type} (prep : Except E R) (onErr : E → R) (runBody : R → R) : R :=
  let prepFail : Option R := match prep with | .error e => some (onErr e) | .ok _ => none
  match prepFail with
  | some errReport => errReport
  | none =>
    match prep with
    | .ok r => runBody r
    | .error e => onErr e

theorem prepFailureGuard_agrees_with_abort {R E : Type}
    (prep : Except E R) (onErr : E → R) (runBody : R → R) :
    prepFailureGuard prep onErr runBody =
      match prep with
      | .error e => onErr e
      | .ok r => runBody r := by
  cases prep <;> rfl

/-!
## 12. Staged `Record.` / `StructRecord.`, `defrecord` contract projection & `struct-copy` lenses

Models the Class-style / Typeclass-style staged record architecture in `gerbil-poo`:
- `types/gerbil-types.ss` (`StructRecord.` `.object<-`/`.<-object` bidirectional
  isomorphism, zero-copy `.validate`, `struct-copy` `.field-lens`, and sound
  `poo-type->gerbil-type-syntax` static carrier projection);
- `types/associative.ss` & `types/relation.ss` (`Record.` / `StructRecord.`
  `.row-syntax` projection into finite row expressions).
-/

/-- Abstract fixed-schema record carrier indexed by a finite list of field names. -/
abbrev StructRow (K V : Type) := List (K × V)

/-- Lookup in an ordered association list matching POO object slot lookup. -/
def rowLookup {K V : Type} [DecidableEq K] : StructRow K V → K → Option V
  | [], _ => none
  | (k', v) :: rest, k => if k' = k then some v else rowLookup rest k

/-- Project a compiled struct's positional fields into an open POO object alist
(`.object<-`). -/
def structToObject {K V : Type} (names : List K) (vals : List V) : StructRow K V :=
  names.zip vals

/-- Pack an open POO object alist back into positional struct fields (`.<-object`). -/
def objectToStruct {K V : Type} [DecidableEq K]
    (names : List K) (obj : StructRow K V) : Option (List V) :=
  names.mapM (rowLookup obj)

private theorem rowLookup_zip_self {K V : Type} [DecidableEq K] :
    ∀ (names : List K) (vals : List V),
      names.Nodup → names.length = vals.length →
      ∀ k v, (k, v) ∈ names.zip vals → rowLookup (names.zip vals) k = some v
  | [], [], _, _, _, _, hMem => by simp at hMem
  | n :: ns, v :: vs, hNodup, hLen, k, w, hMem => by
    rw [List.nodup_cons] at hNodup
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hMem
    simp only [List.zip_cons_cons, rowLookup]
    rcases hMem with ⟨rfl, rfl⟩ | hTail
    · simp
    · have hNe : n ≠ k := by
        intro hEq
        subst hEq
        exact hNodup.1 (List.of_mem_zip hTail).1
      simp only [hNe, ↓reduceIte]
      exact rowLookup_zip_self ns vs hNodup.2 (Nat.succ.inj hLen) k w hTail

private theorem mapM_rowLookup_zip {K V : Type} [DecidableEq K]
    (full : StructRow K V) :
    ∀ (names : List K) (vals : List V),
      names.length = vals.length →
      (∀ k v, (k, v) ∈ names.zip vals → rowLookup full k = some v) →
      names.mapM (rowLookup full) = some vals
  | [], [], _, _ => rfl
  | n :: ns, v :: vs, hLen, hLookup => by
    have hHead : rowLookup full n = some v :=
      hLookup n v (by simp)
    have hTail : ns.mapM (rowLookup full) = some vs :=
      mapM_rowLookup_zip full ns vs (Nat.succ.inj hLen) (fun k w hMem =>
        hLookup k w (by simp [hMem]))
    simp [List.mapM_cons, hHead, hTail]

/-- Class-style (`StructRecord`) to Typeclass-style (`object`) round-trip isomorphism:
`.<-object (.object<- s) = some s` for distinct schema field names. -/
theorem structRecord_object_roundtrip {K V : Type} [DecidableEq K]
    (names : List K) (vals : List V)
    (hNodup : names.Nodup) (hLen : names.length = vals.length) :
    objectToStruct names (structToObject names vals) = some vals := by
  unfold objectToStruct structToObject
  exact mapM_rowLookup_zip (names.zip vals) names vals hLen
    (rowLookup_zip_self names vals hNodup hLen)

/-- Zero-copy `StructRecord.` `.validate`: when every field validator is identity on
an already-valid value, validation returns the exact original field vector unchanged. -/
def validateStructFields {V : Type} (validators : List (V → V)) (vals : List V) : List V :=
  (validators.zip vals).map (fun (f, v) => f v)

theorem structRecord_validate_preserves_valid {V : Type}
    (validators : List (V → V)) (vals : List V)
    (hLen : validators.length = vals.length)
    (hId : ∀ p ∈ validators.zip vals, p.1 p.2 = p.2) :
    validateStructFields validators vals = vals := by
  induction validators generalizing vals with
  | nil =>
    cases vals with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons f fs ih =>
    cases vals with
    | nil => simp at hLen
    | cons v vs =>
      have hHead : f v = v := hId (f, v) (by simp)
      have hTail : validateStructFields fs vs = vs :=
        ih vs (Nat.succ.inj hLen) (fun p hMem => hId p (by simp [hMem]))
      show f v :: validateStructFields fs vs = v :: vs
      rw [hHead, hTail]

/-- Abstract Gerbil v0.19.1 runtime value tags and POO type descriptors used to
certify conservative static field-contract projection in `defrecord`. -/
inductive GerbilCarrier where
  | any
  | int
  | str
  | sym
  | bool
  | bytes
  | pair
  | vec
  | list
  | proc
  | maybe (inner : GerbilCarrier)
  deriving DecidableEq, Repr

inductive PooScalarKind where
  | integer
  | uint
  | uintN (bits : Nat)
  | string
  | symbol
  | bool
  | bytes
  | bytesN (len : Nat)
  | nullable (inner : PooScalarKind)
  | other
  deriving DecidableEq, Repr

/-- Projection matching `poo-type->gerbil-type-syntax` in `types/gerbil-types.ss`. -/
def projectGerbilCarrier : PooScalarKind → GerbilCarrier
  | .integer => .int
  | .uint => .int
  | .uintN _ => .int
  | .string => .str
  | .symbol => .sym
  | .bool => .bool
  | .bytes => .bytes
  | .bytesN _ => .bytes
  | .nullable inner => .maybe (projectGerbilCarrier inner)
  | .other => .any

/-- Runtime value universe for carrier-projection soundness. -/
inductive HostVal where
  | int (n : Int)
  | str (s : String)
  | sym (s : String)
  | bool (b : Bool)
  | bytes (bs : List Nat)
  | other
  deriving DecidableEq, Repr

def satisfiesGerbilCarrier : GerbilCarrier → HostVal → Bool
  | .any, _ => true
  | .int, .int _ => true
  | .str, .str _ => true
  | .sym, .sym _ => true
  | .bool, .bool _ => true
  | .bytes, .bytes _ => true
  | .maybe _, .bool false => true
  | .maybe inner, v => satisfiesGerbilCarrier inner v
  | _, _ => false

def satisfiesPooScalar : PooScalarKind → HostVal → Bool
  | .integer, .int _ => true
  | .uint, .int n => decide (n ≥ 0)
  | .uintN bits, .int n => decide (n ≥ 0 ∧ n < (2 ^ bits : Nat))
  | .string, .str _ => true
  | .symbol, .sym _ => true
  | .bool, .bool _ => true
  | .bytes, .bytes _ => true
  | .bytesN len, .bytes bs => decide (bs.length = len)
  | .nullable _, .bool false => true
  | .nullable inner, v => satisfiesPooScalar inner v
  | .other, _ => true
  | _, _ => false

/-- Soundness of `defrecord`'s static contract projection: every value admitted by a
POO type satisfies its projected Gerbil v0.19.1 carrier contract (no false rejections). -/
theorem gerbilCarrierProjection_sound (t : PooScalarKind) (v : HostVal)
    (hPoo : satisfiesPooScalar t v = true) :
    satisfiesGerbilCarrier (projectGerbilCarrier t) v = true := by
  induction t with
  | integer => cases v <;> simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]
  | uint => cases v <;> simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]
  | uintN bits => cases v <;> simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]
  | string => cases v <;> simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]
  | symbol => cases v <;> simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]
  | bool => cases v <;> simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]
  | bytes => cases v <;> simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]
  | bytesN len => cases v <;> simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]
  | other => simp [projectGerbilCarrier, satisfiesGerbilCarrier]
  | nullable inner ih =>
    cases v with
    | bool b =>
      cases b <;> simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]
    | _ =>
      simp_all [satisfiesPooScalar, projectGerbilCarrier, satisfiesGerbilCarrier]

/-- Pure functional `struct-copy` field lens on a positional struct representation. -/
def structLensGet {V : Type} (idx : Nat) (s : List V) (default : V) : V :=
  s.getD idx default

def structLensSet {V : Type} (idx : Nat) (v : V) (s : List V) : List V :=
  s.set idx v

theorem structRecordLens_getPut {V : Type} (idx : Nat) (s : List V) (default : V)
    (hLt : idx < s.length) :
    structLensSet idx (structLensGet idx s default) s = s := by
  simp [structLensGet, structLensSet, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hLt]

theorem structRecordLens_putGet {V : Type} (idx : Nat) (v : V) (s : List V) (default : V)
    (hLt : idx < s.length) :
    structLensGet idx (structLensSet idx v s) default = v := by
  simp [structLensGet, structLensSet, List.getD_eq_getElem?_getD,
        List.getElem?_set_self hLt]

theorem structRecordLens_putPut {V : Type} (idx : Nat) (v₁ v₂ : V) (s : List V) :
    structLensSet idx v₂ (structLensSet idx v₁ s) = structLensSet idx v₂ s := by
  simp [structLensSet]

/-- Projected finite row representation matching `Record.` and `StructRecord.` `.row-syntax`. -/
structure RowFieldSpec (K T : Type) where
  name : K
  fieldType : T
  optional : Bool
  deriving DecidableEq, Repr

structure ProjectedRow (K T : Type) where
  fields : List (K × T × Bool)
  closed : Bool
  deriving DecidableEq, Repr

def projectRecordRow {K T : Type} (specs : List (RowFieldSpec K T)) (sealed : Bool) :
    ProjectedRow K T :=
  { fields := specs.map (fun s => (s.name, s.fieldType, s.optional)), closed := sealed }

theorem recordRowProjection_preserves_fields_and_closure {K T : Type}
    (specs : List (RowFieldSpec K T)) (sealed : Bool) :
    (projectRecordRow specs sealed).fields.length = specs.length ∧
    (projectRecordRow specs sealed).closed = sealed ∧
    (projectRecordRow specs sealed).fields.map Prod.fst = specs.map RowFieldSpec.name := by
  simp [projectRecordRow, Function.comp_def]

end LeanPoo.Proof.Gerbil.RuntimeCacheAlignment
