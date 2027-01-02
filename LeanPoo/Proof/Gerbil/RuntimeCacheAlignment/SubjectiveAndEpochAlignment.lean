-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

/-!
Kernel-verified alignment models (§15) for `gerbil-poo`:
- Subjective dispatch (`mop/methods/subjective.ss`): `first`/`last` lexicographic
  axis placement, priority reversal, and `ReaderT`/`StateT` nested scope subject
  restoration with cache preservation.
- Delimited-control & algebraic effect combinations (`mop/methods/effects.ss`):
  `FirstYield` vs `AllYield` duality, suffix short-circuiting, `AbortCombination`
  phase skipping, multishot `ChooseBranch` flatMap semantics, and `:std/monad` bridge.
- Orthogonal protocols & calling conventions (`mop/methods/orthogonal.ss`):
  pure retroactive extension isolation, disjoint protocol composition, required-op
  conformance inspection, and arbitrary-arity curried accepter/invoker roundtrip.
- Runtime optimizations (`object/state.ss`, `object/construction.ss`,
  `mop/clos/types.ss`, `mop/clos/method-combination.ss`, `mop/methods/dispatch.ss`):
  single-pass `clos-partition-short-methods`, global POO mutation epoch invalidation,
  post-body `pure-dispatch-cache` soundness & `ClosEffectiveMethod` spine check,
  single-parent plain-constant slot assembly, and revision-checked validator caches.
-/

namespace LeanPoo.Proof.Gerbil.RuntimeCacheAlignment

-- ============================================================================
-- §15.1 Subjective Dispatch: Axis Placement, Priority & Scoped Cache Threading
-- ============================================================================

inductive SubjectivePos where
  | first
  | last
  deriving DecidableEq, Repr

def subjectivePath {α : Type} (pos : SubjectivePos) (subj : α) (explicit : List α) : List α :=
  match pos with
  | .first => subj :: explicit
  | .last  => explicit ++ [subj]

theorem subjectivePath_length {α : Type} (pos : SubjectivePos) (subj : α) (explicit : List α) :
    (subjectivePath pos subj explicit).length = explicit.length + 1 := by
  cases pos <;> simp [subjectivePath]

/-- Lexicographic rank comparison for 2-axis dispatch (lower rank = more specific). -/
def lexBefore2 (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Moving the implicit subject from `first` to `last` reverses relative priority
    between a subject-specialized method `(0, 1)` and an item-specialized method `(1, 0)`. -/
theorem subjectivePriority_reverses_first_vs_last :
    lexBefore2 (0, 1) (1, 0) = true ∧ lexBefore2 (1, 0) (0, 1) = false := by
  decide

/-- Pure `ReaderT`/`StateT` scope model matching `subjective-run` / `with-subject`. -/
structure SubjectiveScopeState (Subj Key : Type) where
  current : Subj
  cache   : List Key
  deriving DecidableEq

def scopeTouch {Subj Key : Type} [BEq Key]
    (keyOf : Subj → Key) (st : SubjectiveScopeState Subj Key) : SubjectiveScopeState Subj Key :=
  let k := keyOf st.current
  { st with cache := if st.cache.contains k then st.cache else k :: st.cache }

def withNestedSubject {Subj Key : Type}
    (inner : Subj) (body : SubjectiveScopeState Subj Key → SubjectiveScopeState Subj Key)
    (st : SubjectiveScopeState Subj Key) : SubjectiveScopeState Subj Key :=
  let outer := st.current
  let after := body { st with current := inner }
  { after with current := outer }

/-- Nested `with-subject` always restores the outer subject while preserving all
    cache entries learned inside the nested scope. -/
theorem subjectiveScope_withSubject_restores_and_keeps_cache {Subj Key : Type}
    [BEq Key] [LawfulBEq Key]
    (keyOf : Subj → Key) (outer inner : Subj) (initCache : List Key) :
    let st0 : SubjectiveScopeState Subj Key := { current := outer, cache := initCache }
    let st1 := scopeTouch keyOf st0
    let st2 := withNestedSubject inner (scopeTouch keyOf) st1
    st2.current = outer ∧
      (∀ k, k ∈ st1.cache → k ∈ st2.cache) ∧
      keyOf inner ∈ st2.cache := by
  dsimp only [withNestedSubject, scopeTouch]
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk
    by_cases h : (if initCache.contains (keyOf outer) then initCache else keyOf outer :: initCache).contains (keyOf inner) = true
    · simp only [h, ↓reduceIte]; exact hk
    · simp only [h]; exact List.mem_cons_of_mem _ hk
  · by_cases h : (if initCache.contains (keyOf outer) then initCache else keyOf outer :: initCache).contains (keyOf inner) = true
    · simp only [h, ↓reduceIte]; exact List.contains_iff_mem.mp h
    · simp only [h]; exact List.mem_cons_self ..

-- ============================================================================
-- §15.2 Delimited-Control & Algebraic Effect Method Combinations
-- ============================================================================

/-- Direct-style yield model: each method optionally emits a value (`some v`) or
    finishes without yielding (`none`). -/
def firstYield {α : Type} (methods : List (Option α)) (default : α) : α :=
  match methods with
  | [] => default
  | some v :: _ => v
  | none :: rest => firstYield rest default

def allYield {α : Type} (methods : List (Option α)) : List α :=
  match methods with
  | [] => []
  | some v :: rest => v :: allYield rest
  | none :: rest => allYield rest

/-- LTUO Ch. 9 delimited-control duality: `FirstYieldCombination.` returns the
    exact head of `AllYieldCombination.` (or `default` when no method yields). -/
theorem firstYield_eq_head_of_allYield {α : Type} (methods : List (Option α)) (default : α) :
    firstYield methods default = (allYield methods).head?.getD default := by
  induction methods with
  | nil => rfl
  | cons m rest ih =>
    cases m with
    | none => simp [firstYield, allYield, ih]
    | some v => simp [firstYield, allYield]

/-- Count of methods actually invoked by `firstYield` vs `allYield`. -/
def firstYieldInvocations {α : Type} : List (Option α) → Nat
  | [] => 0
  | some _ :: _ => 1
  | none :: rest => 1 + firstYieldInvocations rest

/-- Short-circuit guarantee: when the first method yields, `FirstYieldCombination.`
    invokes strictly 1 method and skips the entire suffix. -/
theorem firstYield_shortCircuits_suffix {α : Type} (v : α) (rest : List (Option α)) :
    firstYieldInvocations (some v :: rest) = 1 ∧
      firstYield (some v :: rest) v = v :=
  ⟨rfl, rfl⟩

/-- Abortable standard combination model over trace state `List Tag`. -/
inductive AbortOutcome (α : Type) where
  | cont (val : α)
  | abort (val : α)
  deriving DecidableEq

def runAbortableBefore {α Tag : Type}
    (befores : List (Tag × Option α)) (primary : Tag × α) (afters : List Tag) :
    α × List Tag :=
  let rec go (bs : List (Tag × Option α)) (trace : List Tag) : α × List Tag :=
    match bs with
    | [] => (primary.2, trace ++ [primary.1] ++ afters)
    | (tag, some abortVal) :: _ => (abortVal, trace ++ [tag])
    | (tag, none) :: rest => go rest (trace ++ [tag])
  go befores []

/-- Performing `AbortCombination v` in a `before` method returns `v` immediately
    without executing remaining `before`, `primary`, or `after` phases. -/
theorem abortableStandard_before_skips_primary_and_after {α Tag : Type}
    (tag : Tag) (v : α) (restBefores : List (Tag × Option α))
    (primary : Tag × α) (afters : List Tag) :
    runAbortableBefore ((tag, some v) :: restBefores) primary afters = (v, [tag]) := rfl

/-- Multishot `ChooseBranch` handler model (`resume-multishot` via `List.flatMap`). -/
def nondetCombine {α β γ : Type} (outerChoices : List α) (innerChoices : List β)
    (combine : α → β → γ) : List γ :=
  outerChoices.flatMap fun a => innerChoices.flatMap fun b => [combine a b]

theorem nondetChoice_flatMap_sound {α β γ : Type}
    (outerChoices : List α) (innerChoices : List β) (combine : α → β → γ) :
    nondetCombine outerChoices innerChoices combine =
      outerChoices.flatMap (fun a => innerChoices.map (combine a)) := by
  unfold nondetCombine
  congr 1
  funext a
  induction innerChoices with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons, ih]

/-- Native `:std/monad` adapter preserves all three monad laws for any lawful `M`. -/
theorem stdMonadBridge_preserves_laws {M : Type → Type} [Monad M] [LawfulMonad M]
    {α β γ : Type} (a : α) (ma : M α) (f : α → M β) (g : β → M γ) :
    (pure a >>= f = f a) ∧
    (ma >>= pure = ma) ∧
    ((ma >>= f) >>= g = ma >>= fun x => f x >>= g) :=
  ⟨pure_bind a f, bind_pure ma, bind_assoc ma f g⟩

-- ============================================================================
-- §15.3 Orthogonal Protocols & Abstract Calling Conventions
-- ============================================================================

structure ProtoOpSpec (Op Method : Type) where
  name      : Op
  required  : Bool
  methods   : List Method
  deriving DecidableEq

def protoLookup {Op Method : Type} [BEq Op]
    (ops : List (ProtoOpSpec Op Method)) (name : Op) : Option (ProtoOpSpec Op Method) :=
  ops.find? (fun spec => spec.name == name)

def protoExtend {Op Method : Type} [BEq Op]
    (ops : List (ProtoOpSpec Op Method)) (name : Op) (m : Method) :
    List (ProtoOpSpec Op Method) :=
  ops.map fun spec =>
    if spec.name == name then { spec with methods := m :: spec.methods } else spec

/-- Pure retroactive extension leaves other operations untouched and prepends to target op. -/
theorem protocolExtension_updates_only_target {Op Method : Type} [BEq Op] [LawfulBEq Op]
    (ops : List (ProtoOpSpec Op Method)) (target other : Op) (m : Method)
    (hNe : other ≠ target) :
    protoLookup (protoExtend ops target m) other = protoLookup ops other := by
  induction ops with
  | nil => rfl
  | cons spec rest ih =>
    unfold protoExtend protoLookup at ih ⊢
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases hEq : spec.name = target
    · have hT : (spec.name == target) = true := beq_iff_eq.mpr hEq
      have hOther : (spec.name == other) = false := beq_false_of_ne (fun h => hNe (h ▸ hEq))
      simp only [hT, ↓reduceIte, hOther]
      exact ih
    · have hT : (spec.name == target) = false := beq_false_of_ne hEq
      simp only [hT, Bool.false_eq_true, ↓reduceIte]
      cases (spec.name == other)
      · exact ih
      · rfl

/-- Disjoint protocol composition preserves every operation from both protocols. -/
theorem composeProtocols_disjoint_lookup {Op Method : Type} [BEq Op] [LawfulBEq Op]
    (left right : List (ProtoOpSpec Op Method)) (op : Op)
    (hDisjoint : ∀ s ∈ left, ∀ t ∈ right, s.name ≠ t.name) :
    (∀ spec, protoLookup left op = some spec → protoLookup (left ++ right) op = some spec) ∧
    (∀ spec, protoLookup right op = some spec → protoLookup (left ++ right) op = some spec) := by
  constructor
  · intro spec hL
    induction left with
    | nil => simp [protoLookup] at hL
    | cons x xs ih =>
      unfold protoLookup at hL ⊢
      rw [List.cons_append, List.find?_cons]
      rw [List.find?_cons] at hL
      cases hX : (x.name == op)
      · rw [hX] at hL
        exact ih (fun s hs t ht => hDisjoint s (List.mem_cons_of_mem _ hs) t ht) hL
      · rw [hX] at hL
        exact hL
  · intro spec hR
    have hSpecMem : spec ∈ right ∧ (spec.name == op) = true := by
      have h1 := List.mem_of_find?_eq_some hR
      have h2 := List.find?_some hR
      exact ⟨h1, h2⟩
    have hOpEq : spec.name = op := eq_of_beq hSpecMem.2
    induction left with
    | nil => simpa [protoLookup] using hR
    | cons x xs ih =>
      have hNe : x.name ≠ op := hOpEq ▸ hDisjoint x (List.mem_cons_self ..) spec hSpecMem.1
      have hX : (x.name == op) = false := beq_false_of_ne hNe
      unfold protoLookup at ih ⊢
      rw [List.cons_append, List.find?_cons, hX]
      exact ih (fun s hs t ht => hDisjoint s (List.mem_cons_of_mem _ hs) t ht)

def missingRequiredOps {Op Method : Type} (ops : List (ProtoOpSpec Op Method)) : List Op :=
  ops.filterMap fun spec =>
    if spec.required && spec.methods.isEmpty then some spec.name else none

def protocolSatisfied {Op Method : Type} (ops : List (ProtoOpSpec Op Method)) : Bool :=
  (missingRequiredOps ops).isEmpty

/-- `protocol-satisfied?` holds iff every required operation has ≥ 1 applicable method. -/
theorem protocolSatisfied_iff_all_required_nonempty {Op Method : Type}
    (ops : List (ProtoOpSpec Op Method)) :
    protocolSatisfied ops = true ↔
      ∀ spec ∈ ops, spec.required = true → spec.methods ≠ [] := by
  induction ops with
  | nil => simp [protocolSatisfied, missingRequiredOps]
  | cons spec rest ih =>
    simp only [protocolSatisfied, missingRequiredOps, List.filterMap_cons]
    by_cases hReq : spec.required = true
    · cases hMs : spec.methods with
      | nil =>
        simp only [hReq, List.isEmpty_nil, Bool.and_true, ↓reduceIte, List.isEmpty_cons,
          Bool.false_eq_true, false_iff]
        intro hAll
        exact hAll spec (List.mem_cons_self ..) hReq hMs
      | cons m ms =>
        simp only [hReq, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [show (List.filterMap (fun s => if s.required && s.methods.isEmpty then some s.name else none) rest).isEmpty =
            protocolSatisfied rest from rfl, ih]
        constructor
        · intro h s hs hSReq
          rcases List.mem_cons.mp hs with rfl | hMem
          · simp [hMs]
          · exact h s hMem hSReq
        · intro h s hs hSReq
          exact h s (List.mem_cons_of_mem _ hs) hSReq
    · have hReqF : spec.required = false := Bool.eq_false_iff.mpr hReq
      simp only [hReqF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [show (List.filterMap (fun s => if s.required && s.methods.isEmpty then some s.name else none) rest).isEmpty =
          protocolSatisfied rest from rfl, ih]
      constructor
      · intro h s hs hSReq
        rcases List.mem_cons.mp hs with rfl | hMem
        · exact absurd hSReq hReq
        · exact h s hMem hSReq
      · intro h s hs hSReq
        exact h s (List.mem_cons_of_mem _ hs) hSReq

/-- Dependent curried function type of fixed arity `n` over argument type `α`. -/
def CurriedFn (α R : Type) : Nat → Type
  | 0 => R
  | n + 1 => α → CurriedFn α R n

def curriedAccepter {α R : Type} : (n : Nat) → (List α → R) → CurriedFn α R n
  | 0, k => k []
  | n + 1, k => fun a => curriedAccepter n (fun rest => k (a :: rest))

def curriedInvoker {α R : Type} : (n : Nat) → CurriedFn α R n → List α → Option R
  | 0, f, [] => some f
  | 0, _, _ :: _ => none
  | _ + 1, _, [] => none
  | n + 1, f, a :: rest => curriedInvoker n (f a) rest

/-- Arbitrary-arity currying roundtrip: `curried-invoker` applied to `curried-accepter`
    delivers the exact argument list to continuation `k`. -/
theorem curriedConvention_roundtrip {α R : Type} (n : Nat) (k : List α → R)
    (args : List α) (hLen : args.length = n) :
    curriedInvoker n (curriedAccepter n k) args = some (k args) := by
  induction n generalizing k args with
  | zero =>
    cases args with
    | nil => rfl
    | cons _ _ => simp at hLen
  | succ n ih =>
    cases args with
    | nil => simp at hLen
    | cons a rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      exact ih (fun r => k (a :: r)) rest hLen

-- ============================================================================
-- §15.4 CLOS Short Partitioning, Global Mutation Epoch, Single-Parent Slots & Validators
-- ============================================================================

structure ShortMethod (Method Qual : Type) where
  qual   : Qual
  method : Method
  deriving DecidableEq

/-- Single-pass `clos-partition-short-methods` model. -/
def partitionShortSingle {Method Qual : Type} [BEq Qual]
    (aroundQ shortQ : Qual) (ranked : List (ShortMethod Method Qual)) :
    List Method × List Method :=
  let rec go (rest : List (ShortMethod Method Qual)) (ar pr : List Method) :
      List Method × List Method :=
    match rest with
    | [] => (ar.reverse, pr.reverse)
    | m :: xs =>
      if m.qual == aroundQ then go xs (m.method :: ar) pr
      else if m.qual == shortQ then go xs ar (m.method :: pr)
      else go xs ar pr
  go ranked [] []

/-- Single-pass `clos-partition-short-methods` equals the two-pass filter reference
    whenever `aroundQ ≠ shortQ`. -/
theorem closPartitionShort_eq_two_passes {Method Qual : Type} [BEq Qual] [LawfulBEq Qual]
    (aroundQ shortQ : Qual) (hNe : aroundQ ≠ shortQ)
    (ranked : List (ShortMethod Method Qual)) :
    partitionShortSingle aroundQ shortQ ranked =
      ((ranked.filter (fun m => m.qual == aroundQ)).map ShortMethod.method,
       (ranked.filter (fun m => m.qual == shortQ)).map ShortMethod.method) := by
  suffices h : ∀ (ar pr : List Method),
      partitionShortSingle.go aroundQ shortQ ranked ar pr =
        (ar.reverse ++ (ranked.filter (fun m => m.qual == aroundQ)).map ShortMethod.method,
         pr.reverse ++ (ranked.filter (fun m => m.qual == shortQ)).map ShortMethod.method) by
    simpa [partitionShortSingle] using h [] []
  induction ranked with
  | nil => intro ar pr; simp [partitionShortSingle.go]
  | cons m rest ih =>
    intro ar pr
    unfold partitionShortSingle.go
    by_cases hA : m.qual = aroundQ
    · have hAB : (m.qual == aroundQ) = true := beq_iff_eq.mpr hA
      have hSB : (m.qual == shortQ) = false := beq_false_of_ne (hA ▸ hNe)
      simp only [hAB, ↓reduceIte, List.filter_cons, hSB, List.map_cons]
      rw [ih (m.method :: ar) pr]
      simp [List.reverse_cons, List.append_assoc]
    · have hAB : (m.qual == aroundQ) = false := beq_false_of_ne hA
      by_cases hS : m.qual = shortQ
      · have hSB : (m.qual == shortQ) = true := beq_iff_eq.mpr hS
        simp only [hAB, Bool.false_eq_true, ↓reduceIte, hSB, List.filter_cons, List.map_cons]
        rw [ih ar (m.method :: pr)]
        simp [List.reverse_cons, List.append_assoc]
      · have hSB : (m.qual == shortQ) = false := beq_false_of_ne hS
        simp only [hAB, hSB, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        exact ih ar pr

/-- Global POO mutation epoch model (`%global-object-mutation-epoch` in `object/state.ss`). -/
structure EpochRuntime (Obj : Type) where
  epoch     : Nat
  revision  : Obj → Nat
  allConst  : Obj → Bool

def advanceRevision {Obj : Type} [DecidableEq Obj] (rt : EpochRuntime Obj) (target : Obj) :
    EpochRuntime Obj :=
  { rt with
    epoch    := rt.epoch + 1
    revision := fun o => if o = target then rt.revision o + 1 else rt.revision o }

/-- Every POO slot mutation strictly advances the global epoch, invalidating any
    earlier `cachedEpoch` snapshot immediately in O(1). -/
theorem mutationEpoch_advances_on_any_edit {Obj : Type} [DecidableEq Obj]
    (rt : EpochRuntime Obj) (target : Obj) :
    (advanceRevision rt target).epoch ≠ rt.epoch ∧
      rt.epoch < (advanceRevision rt target).epoch := by
  simp [advanceRevision]

/-- Epoch-guarded `pure-dispatch-cache` usability predicate (`pure-cache-usable?` in `mop/clos/types.ss`). -/
structure PureDispatchGuard where
  active          : Bool
  bodyEntered     : Bool
  allConstant     : Bool
  cachedEpoch     : Nat
  quiet           : Bool
  stockValidators : Bool
  deriving DecidableEq

def pureCacheUsable (g : PureDispatchGuard) (liveEpoch : Nat) (allowPostBody : Bool) : Bool :=
  g.active &&
  (liveEpoch == g.cachedEpoch) &&
  (!g.bodyEntered || (allowPostBody && g.allConstant)) &&
  g.quiet &&
  g.stockValidators

/-- Soundness of post-body epoch caching:
    (1) After body entry, `allowPostBody = false` (`ClosEffectiveMethod`) NEVER hits cache,
        forcing live spine re-validation against raw `set-car!`/`set-cdr!` tampering.
    (2) After body entry, `allowPostBody = true` hits ONLY if `active`, `quiet`, `stockValidators`,
        `allConstant`, AND `liveEpoch = cachedEpoch` ALL hold simultaneously. -/
theorem postBodyCache_hit_sound (g : PureDispatchGuard) (liveEpoch : Nat) :
    (g.bodyEntered = true → pureCacheUsable g liveEpoch false = false) ∧
    (g.bodyEntered = true → pureCacheUsable g liveEpoch true = true →
      g.active = true ∧ liveEpoch = g.cachedEpoch ∧ g.allConstant = true ∧
      g.quiet = true ∧ g.stockValidators = true) := by
  constructor
  · intro hBody
    simp [pureCacheUsable, hBody]
  · intro hBody hHit
    simp only [pureCacheUsable, hBody, Bool.not_true, Bool.false_or, Bool.true_and,
      Bool.and_eq_true, beq_iff_eq] at hHit
    rcases hHit with ⟨⟨⟨⟨hAct, hEp⟩, hConst⟩, hQuiet⟩, hStock⟩
    exact ⟨hAct, hEp, hConst, hQuiet, hStock⟩

/-- Single-parent constant slot table assembly (`plain-root-slot-entries` in `object/construction.ss`). -/
def tablePut {K V : Type} [BEq K] (tbl : List (K × V)) (k : K) (v : V) : List (K × V) :=
  (k, v) :: tbl.filter (fun p => !(p.1 == k))

def tableLookup {K V : Type} [BEq K] (tbl : List (K × V)) (k : K) : Option V :=
  (tbl.find? (fun p => p.1 == k)).map Prod.snd

def fillEntries {K V : Type} [BEq K] (tbl : List (K × V)) (entries : List (K × V)) : List (K × V) :=
  entries.foldl (fun acc kv => tablePut acc kv.1 kv.2) tbl

/-- Populating parent entries then child entries directly equals folding `rev [child, parent]`. -/
theorem singleParentConstantSlots_eq_assemble {K V : Type} [BEq K]
    (superEntries childEntries : List (K × V)) :
    fillEntries (fillEntries [] superEntries) childEntries =
      ([childEntries, superEntries].reverse.flatten).foldl (fun acc kv => tablePut acc kv.1 kv.2) [] := by
  simp [fillEntries, List.foldl_append]

/-- Revision-checked cached validator (`apply-cached-validator` in `mop/methods/dispatch.ss`). -/
def applyCachedValidator {α : Type}
    (observed : Bool) (cachedRev liveRev : Nat) (isAny : Bool)
    (cachedFn liveFn : α → α) (x : α) : α :=
  if !observed && (liveRev == cachedRev) then
    if isAny then x else cachedFn x
  else
    liveFn x

/-- Revision-checked validator agrees with `liveFn` whenever unobserved, revision matches,
    and cached/any behavior matches `liveFn` at that revision; falls back to `liveFn`
    immediately on any observer activation or revision change. -/
theorem cachedValidator_hit_sound {α : Type}
    (observed : Bool) (cachedRev liveRev : Nat) (isAny : Bool)
    (cachedFn liveFn : α → α) (x : α)
    (hAgree : liveRev = cachedRev → (if isAny then x else cachedFn x) = liveFn x) :
    applyCachedValidator observed cachedRev liveRev isAny cachedFn liveFn x = liveFn x := by
  unfold applyCachedValidator
  by_cases hCond : (!observed && (liveRev == cachedRev)) = true
  · simp only [hCond, ↓reduceIte]
    have hEq : liveRev = cachedRev := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      exact hCond.2
    exact hAgree hEq
  · simp [hCond]

end LeanPoo.Proof.Gerbil.RuntimeCacheAlignment
