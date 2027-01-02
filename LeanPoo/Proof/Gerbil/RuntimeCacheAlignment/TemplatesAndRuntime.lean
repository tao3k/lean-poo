-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

namespace LeanPoo.Proof.Gerbil.RuntimeCacheAlignment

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


end LeanPoo.Proof.Gerbil.RuntimeCacheAlignment
