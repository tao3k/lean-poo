-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

namespace LeanPoo.Proof.Gerbil.RuntimeCacheAlignment

/-!
## 14. LTUO Ch. 9 Method Combinations, Monadic Effective Methods & Prepared Combiner Soundness

Models and proves the semantic and optimization invariants of:
- `mop/methods/combination.ss` (single-pass `partition-standard`, empty-layer
  `prepare-standard-core` specialization, O(n) linear `append-policy`, `product`,
  `progn-policy`, `most-specific-last`, and `identity-with-one-argument?`);
- `mop/methods/protocol.ss` (first-match `partition-qualified`, pure functional
  `prepare-monadic` in `Option` and `StateM`, and revision-verified weak-keyed
  `make-cached-combiner` soundness);
- `mop/methods/dispatch.ss` (tight `eq?`-based `shape-equal?` decision procedure).
-/

/-- Standard method qualifier tag matching `mop/methods/combination.ss`. -/
inductive StdQualifier where
  | around | before | primary | after | other
  deriving DecidableEq, Repr

/-- Standard contribution carrying a qualifier and payload body. -/
structure StdContrib (B : Type) where
  qualifier : StdQualifier
  body : B
  deriving DecidableEq, Repr

/-- Single-pass accumulator matching `partition-standard` in `mop/methods/combination.ss`.
Notice `after` is accumulated directly in reverse (most-specific-last) order. -/
def partitionStandardLoop {B : Type} :
    List (StdContrib B) → List B → List B → List B → List B →
    List B × List B × List B × List B
  | [], ar, bf, pr, af => (ar.reverse, bf.reverse, pr.reverse, af)
  | c :: rest, ar, bf, pr, af =>
    match c.qualifier with
    | .around  => partitionStandardLoop rest (c.body :: ar) bf pr af
    | .before  => partitionStandardLoop rest ar (c.body :: bf) pr af
    | .primary => partitionStandardLoop rest ar bf (c.body :: pr) af
    | .after   => partitionStandardLoop rest ar bf pr (c.body :: af)
    | .other   => partitionStandardLoop rest ar bf pr af

def partitionStandard {B : Type} (cs : List (StdContrib B)) :
    List B × List B × List B × List B :=
  partitionStandardLoop cs [] [] [] []

/-- Four-pass reference filter matching the original `group` helper. -/
def filterQualifier {B : Type} (q : StdQualifier) (cs : List (StdContrib B)) : List B :=
  cs.filterMap fun c => if c.qualifier = q then some c.body else none

private theorem partitionStandardLoop_spec {B : Type} :
    ∀ (cs : List (StdContrib B)) (ar bf pr af : List B),
      partitionStandardLoop cs ar bf pr af =
        (ar.reverse ++ filterQualifier .around cs,
         bf.reverse ++ filterQualifier .before cs,
         pr.reverse ++ filterQualifier .primary cs,
         (filterQualifier .after cs).reverse ++ af)
  | [], ar, bf, pr, af => by
    simp [partitionStandardLoop, filterQualifier]
  | c :: rest, ar, bf, pr, af => by
    cases hq : c.qualifier <;>
      simp [partitionStandardLoop, filterQualifier, hq,
            partitionStandardLoop_spec, List.append_assoc]

/-- Single-pass `partition-standard` agrees identically with 4 separate qualifier
filter passes and yields `after` directly in reversed (most-specific-last) order. -/
theorem partitionStandard_eq_four_passes {B : Type} (cs : List (StdContrib B)) :
    partitionStandard cs =
      (filterQualifier .around cs,
       filterQualifier .before cs,
       filterQualifier .primary cs,
       (filterQualifier .after cs).reverse) := by
  simpa [partitionStandard] using partitionStandardLoop_spec cs [] [] [] []

/-- Sequence side-effect actions in any monad. -/
def runSidesM {M : Type → Type} [Monad M] (sides : List (M Unit)) : M Unit :=
  sides.foldr (fun act rest => act >>= fun _ => rest) (pure ())

/-- Full standard core execution: before → primary → after (already reversed). -/
def fullStandardCoreM {M : Type → Type} [Monad M] {R : Type}
    (before : List (M Unit)) (primary : M R) (afterRev : List (M Unit)) : M R := do
  runSidesM before
  let result ← primary
  runSidesM afterRev
  return result

/-- Empty-layer specialized core matching `prepare-standard-core` & `prepare-monadic`. -/
def specializedStandardCoreM {M : Type → Type} [Monad M] {R : Type}
    (before : List (M Unit)) (primary : M R) (afterRev : List (M Unit)) : M R :=
  match before, afterRev with
  | [], [] => primary
  | bs, [] => runSidesM bs >>= fun _ => primary
  | [], af => primary >>= fun r => runSidesM af >>= fun _ => pure r
  | bs, af => runSidesM bs >>= fun _ => primary >>= fun r => runSidesM af >>= fun _ => pure r

/-- Empty-layer specialization in `prepare-standard-core` / `prepare-monadic`
preserves exact monadic semantics for every lawful monad. -/
theorem emptyLayerStandard_eq_full {M : Type → Type} [Monad M] [LawfulMonad M] {R : Type}
    (before : List (M Unit)) (primary : M R) (afterRev : List (M Unit)) :
    specializedStandardCoreM before primary afterRev =
      fullStandardCoreM before primary afterRev := by
  cases before <;> cases afterRev <;>
    simp [specializedStandardCoreM, fullStandardCoreM, runSidesM]

/-- Right-to-left chunk flattener matching `flatten-reversed-chunks` in `mop/methods/combination.ss`. -/
def flattenReversedChunksLoop {α : Type} : List (List α) → List α → List α
  | [], acc => acc
  | chunk :: rest, acc => flattenReversedChunksLoop rest (chunk ++ acc)

def flattenReversedChunks {α : Type} : List (List α) → List α
  | [] => []
  | last :: rest => flattenReversedChunksLoop rest last

private theorem flattenReversedChunksLoop_spec {α : Type} :
    ∀ (revChunks : List (List α)) (acc : List α),
      flattenReversedChunksLoop revChunks acc = revChunks.reverse.flatten ++ acc
  | [], acc => by simp [flattenReversedChunksLoop]
  | chunk :: rest, acc => by
    simp [flattenReversedChunksLoop, flattenReversedChunksLoop_spec, List.append_assoc]

/-- O(n) linear `append-policy` (reverse chunk accumulation + right-to-left flatten)
equals `chunks.flatten` (and left-fold `append`) for every list of chunks. -/
theorem linearAppendPolicy_eq_flatten {α : Type} (chunks : List (List α)) :
    flattenReversedChunks chunks.reverse = chunks.flatten := by
  cases hRev : chunks.reverse with
  | nil =>
    have hNil : chunks = [] := List.reverse_eq_nil_iff.mp hRev
    subst hNil
    rfl
  | cons last rest =>
    have hEq : chunks = rest.reverse ++ [last] := by
      have := congrArg List.reverse hRev
      simpa using this
    rw [flattenReversedChunks, flattenReversedChunksLoop_spec, hEq]
    simp

/-- Simple reduction model supporting `most-specific-first` / `most-specific-last`
and `identity-with-one-argument?`. -/
inductive SimpleOrder where
  | mostSpecificFirst
  | mostSpecificLast
  deriving DecidableEq, Repr

structure SimpleReducer (I A R : Type) where
  empty : A
  first : I → A
  step : I → A → A
  finish : A → R

def runSimpleValues {I A R : Type} (p : SimpleReducer I A R)
    (order : SimpleOrder) (values : List I) : R :=
  let ordered := match order with
    | .mostSpecificFirst => values
    | .mostSpecificLast => values.reverse
  match ordered with
  | [] => p.finish p.empty
  | v :: rest => p.finish (rest.foldl (fun acc x => p.step x acc) (p.first v))

def productReducer : SimpleReducer Nat Nat Nat where
  empty := 1
  first := id
  step := fun x acc => acc * x
  finish := id

def prognReducer (α : Type) : SimpleReducer α (Option α) (Option α) where
  empty := none
  first := some
  step := fun x _ => some x
  finish := id

/-- `product` (`*`) simple policy equals left-fold multiplication with unit `1`. -/
theorem productPolicy_eq_foldl (values : List Nat) :
    runSimpleValues productReducer .mostSpecificFirst values =
      values.foldl (· * ·) 1 := by
  cases values with
  | nil => rfl
  | cons v rest =>
    simp [runSimpleValues, productReducer]

private theorem foldl_const_some {α : Type} :
    ∀ (xs : List α) (init : α),
      xs.foldl (fun _ x => some x) (some init) = (init :: xs).getLast?
  | [], _ => rfl
  | x :: rest, init => by
    rw [List.foldl_cons, foldl_const_some rest x]
    rfl

/-- `progn-policy` returns `none` on empty and the final item value otherwise. -/
theorem prognPolicy_eq_getLast {α : Type} (values : List α) :
    runSimpleValues (prognReducer α) .mostSpecificFirst values = values.getLast? := by
  cases values with
  | nil => rfl
  | cons v rest =>
    simpa [runSimpleValues, prognReducer] using foldl_const_some rest v

/-- `most-specific-last` order equals `most-specific-first` on reversed items. -/
theorem simpleOrder_mostSpecificLast_eq_reverse {I A R : Type}
    (p : SimpleReducer I A R) (values : List I) :
    runSimpleValues p .mostSpecificLast values =
      runSimpleValues p .mostSpecificFirst values.reverse := rfl

/-- When `identity-with-one-argument?` is enabled on a singleton method group,
direct invocation returns the sole item value without `first`/`finish` wrapping. -/
def runSimpleWithIdentityOne {I A : Type} (p : SimpleReducer I A I)
    (idOne : Bool) (order : SimpleOrder) (values : List I) : I :=
  let ordered := match order with
    | .mostSpecificFirst => values
    | .mostSpecificLast => values.reverse
  match idOne, ordered with
  | true, [sole] => sole
  | _, _ => runSimpleValues p order values

theorem simpleIdentityOneArg_single_eq_direct {I A : Type}
    (p : SimpleReducer I A I) (order : SimpleOrder) (sole : I) :
    runSimpleWithIdentityOne p true order [sole] = sole := by
  cases order <;> rfl

/-- Declarative multi-group first-match partitioning matching `partition-qualified`
in `mop/methods/protocol.ss` and `clos-partition-long-methods` in `mop/clos/method-combination.ss`. -/
structure GroupSpec (Q : Type) where
  name : Nat
  matchesQ : Q → Bool
  order : SimpleOrder

/-- Find index of the first matching group. -/
def firstMatchingGroupIdx {Q : Type} (groups : List (GroupSpec Q)) (q : Q) : Option Nat :=
  let rec go (idx : Nat) : List (GroupSpec Q) → Option Nat
    | [] => none
    | g :: rest => if g.matchesQ q then some idx else go (idx + 1) rest
  go 0 groups

private theorem firstMatchingGroupIdx_go_lt {Q : Type} :
    ∀ (groups : List (GroupSpec Q)) (q : Q) (base idx : Nat),
      firstMatchingGroupIdx.go q base groups = some idx →
      base ≤ idx ∧ idx < base + groups.length
  | [], _, _, _, h => by simp [firstMatchingGroupIdx.go] at h
  | g :: rest, q, base, idx, h => by
    simp only [firstMatchingGroupIdx.go] at h
    split at h
    · injection h with hEq
      subst hEq
      simp only [List.length_cons]
      omega
    · have ⟨hGe, hLt⟩ := firstMatchingGroupIdx_go_lt rest q (base + 1) idx h
      simp only [List.length_cons]
      omega

/-- Every matched group index is strictly within bounds and represents the unique
earliest matching group in declaration order. -/
private theorem firstMatchingGroupIdx_go_spec {Q : Type} :
    ∀ (groups : List (GroupSpec Q)) (q : Q) (base idx : Nat),
      firstMatchingGroupIdx.go q base groups = some idx →
      (∃ g, groups[idx - base]? = some g ∧ g.matchesQ q = true) ∧
      (∀ j < idx - base, ∀ g, groups[j]? = some g → g.matchesQ q = false)
  | [], _, _, _, h => by simp [firstMatchingGroupIdx.go] at h
  | g :: rest, q, base, idx, h => by
    simp only [firstMatchingGroupIdx.go] at h
    cases hMatch : g.matchesQ q with
    | true =>
      simp [hMatch] at h
      subst h
      refine ⟨⟨g, by simp, hMatch⟩, ?_⟩
      intro j hj
      omega
    | false =>
      simp [hMatch] at h
      have ⟨hGe, _⟩ := firstMatchingGroupIdx_go_lt rest q (base + 1) idx h
      have ⟨⟨g', hGet, hG'Match⟩, hPrev⟩ := firstMatchingGroupIdx_go_spec rest q (base + 1) idx h
      have hSub : idx - base = (idx - (base + 1)) + 1 := by omega
      refine ⟨⟨g', ?_, hG'Match⟩, ?_⟩
      · rw [hSub]; simpa using hGet
      · intro j hj g0 hGet0
        cases j with
        | zero =>
          simp at hGet0
          subst hGet0
          exact hMatch
        | succ j' =>
          have hj' : j' < idx - (base + 1) := by omega
          exact hPrev j' hj' g0 (by simpa using hGet0)

theorem qualifiedPartition_firstMatch_sound {Q : Type}
    (groups : List (GroupSpec Q)) (q : Q) (idx : Nat)
    (hHit : firstMatchingGroupIdx groups q = some idx) :
    idx < groups.length ∧
    (∃ g, groups[idx]? = some g ∧ g.matchesQ q = true) ∧
    (∀ j < idx, ∀ g, groups[j]? = some g → g.matchesQ q = false) := by
  have hBounds := firstMatchingGroupIdx_go_lt groups q 0 idx hHit
  have hSpec := firstMatchingGroupIdx_go_spec groups q 0 idx hHit
  refine ⟨by omega, ?_, ?_⟩
  · simpa using hSpec.1
  · simpa using hSpec.2

/-- Monadic standard effective method short-circuiting in `Option`:
a failing `before` step stops execution and runs no `primary` or `after`. -/
theorem monadicEffective_option_shortCircuits_before {R : Type}
    (beforeHead : Option Unit) (beforeTail : List (Option Unit))
    (primary : Option R) (afterRev : List (Option Unit))
    (hFail : beforeHead = none) :
    fullStandardCoreM (M := Option) (beforeHead :: beforeTail) primary afterRev = none := by
  subst hFail
  rfl

/-- Monadic standard effective method short-circuiting in `Option`:
a failing `primary` returns `none` and runs no `after` methods. -/
theorem monadicEffective_option_shortCircuits_primary {R : Type}
    (afterRev : List (Option Unit)) :
    fullStandardCoreM (M := Option) ([] : List (Option Unit)) (none : Option R) afterRev = none := by
  rfl

/-- Monadic standard effective method in `StateM (List Tag)` appends events strictly
in `before (MSF) → primary → after (MSL)` order while preserving the primary result. -/
def emitEvent {Tag : Type} (t : Tag) : StateM (List Tag) Unit :=
  fun log => ((), log ++ [t])

def emitPrimary {Tag R : Type} (t : Tag) (val : R) : StateM (List Tag) R :=
  fun log => (val, log ++ [t])

private theorem runSidesM_emitEvent {Tag : Type} :
    ∀ (tags : List Tag) (log : List Tag),
      (runSidesM (M := StateM (List Tag)) (tags.map emitEvent)).run log = ((), log ++ tags)
  | [], log => by simp [runSidesM, StateT.run, pure, StateT.pure]
  | t :: rest, log => by
    change (runSidesM (M := StateM (List Tag)) (rest.map emitEvent)).run (log ++ [t]) =
      ((), log ++ t :: rest)
    rw [runSidesM_emitEvent rest (log ++ [t])]
    simp [List.append_assoc]

theorem monadicEffective_state_preserves_order {Tag R : Type}
    (beforeTags : List Tag) (primaryTag : Tag) (val : R) (afterTags : List Tag)
    (initLog : List Tag) :
    (fullStandardCoreM (M := StateM (List Tag))
      (beforeTags.map emitEvent)
      (emitPrimary primaryTag val)
      (afterTags.reverse.map emitEvent)).run initLog =
    (val, initLog ++ beforeTags ++ [primaryTag] ++ afterTags.reverse) := by
  change
    (let (_, s1) := (runSidesM (M := StateM (List Tag)) (beforeTags.map emitEvent)).run initLog
     let (r, s2) := StateT.run (emitPrimary primaryTag val) s1
     let (_, s3) := (runSidesM (M := StateM (List Tag)) (afterTags.reverse.map emitEvent)).run s2
     (r, s3)) = _
  rw [runSidesM_emitEvent]
  change
    (let (r, s2) := (val, (initLog ++ beforeTags) ++ [primaryTag])
     let (_, s3) := (runSidesM (M := StateM (List Tag)) (afterTags.reverse.map emitEvent)).run s2
     (r, s3)) = _
  dsimp only
  rw [runSidesM_emitEvent]

/-- Revision-verified prepared combiner cache model matching `make-cached-combiner`
in `mop/methods/protocol.ss`. -/
structure CombinerWorld (Elem Compiled : Type) where
  elems : List Elem
  elemRevs : List Nat
  combRev : Nat
  typeRev : Nat
  extraRev : Nat
  compile : List Elem → Nat → Nat → Nat → Compiled

structure CachedCombinerEntry (Elem Compiled : Type) where
  savedElems : List Elem
  savedElemRevs : List Nat
  savedCombRev : Nat
  savedTypeRev : Nat
  savedExtraRev : Nat
  compiled : Compiled

def cacheEntryValid {Elem Compiled : Type} [DecidableEq Elem]
    (w : CombinerWorld Elem Compiled) (e : CachedCombinerEntry Elem Compiled) : Bool :=
  decide (e.savedElems = w.elems ∧
          e.savedElemRevs = w.elemRevs ∧
          e.savedCombRev = w.combRev ∧
          e.savedTypeRev = w.typeRev ∧
          e.savedExtraRev = w.extraRev)

def lookupOrCompile {Elem Compiled : Type} [DecidableEq Elem]
    (w : CombinerWorld Elem Compiled) (cached : Option (CachedCombinerEntry Elem Compiled)) : Compiled :=
  match cached with
  | some e => if cacheEntryValid w e then e.compiled else w.compile w.elems w.combRev w.typeRev w.extraRev
  | none   => w.compile w.elems w.combRev w.typeRev w.extraRev

/-- Any cache entry produced from a consistent snapshot returns the exact same
compiled effective method as fresh compilation whenever `cacheEntryValid` holds. -/
theorem preparedCombinerCache_hit_sound {Elem Compiled : Type} [DecidableEq Elem]
    (w : CombinerWorld Elem Compiled) (e : CachedCombinerEntry Elem Compiled)
    (hOrigin : e.compiled = w.compile e.savedElems e.savedCombRev e.savedTypeRev e.savedExtraRev) :
    lookupOrCompile w (some e) = w.compile w.elems w.combRev w.typeRev w.extraRev := by
  unfold lookupOrCompile
  dsimp only
  split
  · rename_i hVal
    unfold cacheEntryValid at hVal
    rw [decide_eq_true_eq] at hVal
    rcases hVal with ⟨hE, hER, hC, hT, hX⟩
    rw [hOrigin, hE, hC, hT, hX]
  · rfl

/-- Tight `eq?`-based symbol-matrix equality matching `shape-equal?` in `mop/methods/dispatch.ss`. -/
def symListEq {S : Type} [DecidableEq S] : List S → List S → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x = y) && symListEq xs ys
  | _, _ => false

def shapeEqual {S : Type} [DecidableEq S] : List (List S) → List (List S) → Bool
  | [], [] => true
  | x :: xs, y :: ys => symListEq x y && shapeEqual xs ys
  | _, _ => false

private theorem symListEq_iff_eq {S : Type} [DecidableEq S] :
    ∀ (a b : List S), symListEq a b = true ↔ a = b
  | [], [] => by simp [symListEq]
  | [], _ :: _ => by simp [symListEq]
  | _ :: _, [] => by simp [symListEq]
  | x :: xs, y :: ys => by
    simp [symListEq, symListEq_iff_eq]

/-- `shape-equal?` is a sound and complete decision procedure for dispatch shape equality. -/
theorem shapeEqual_iff_eq {S : Type} [DecidableEq S] :
    ∀ (a b : List (List S)), shapeEqual a b = true ↔ a = b
  | [], [] => by simp [shapeEqual]
  | [], _ :: _ => by simp [shapeEqual]
  | _ :: _, [] => by simp [shapeEqual]
  | x :: xs, y :: ys => by
    simp [shapeEqual, symListEq_iff_eq, shapeEqual_iff_eq]

end LeanPoo.Proof.Gerbil.RuntimeCacheAlignment
