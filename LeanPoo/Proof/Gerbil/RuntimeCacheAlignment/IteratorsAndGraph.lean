-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

namespace LeanPoo.Proof.Gerbil.RuntimeCacheAlignment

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


end LeanPoo.Proof.Gerbil.RuntimeCacheAlignment
