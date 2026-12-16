import LeanPoo.Object.MOP
import LeanPoo.Object.SimplePolicies
import LeanPoo.Object.SimpleCombinationSemantics
import LeanPoo.Object.MethodCombinationSemantics
import LeanPoo.Proof.Protocol
import LeanPoo.Proof.Refinement

/-!
Proof-carrying MOP dispatch protocols built directly on `LeanPoo.Object.Multimethod`,
`LeanPoo.Object.MethodCombination`, `LeanPoo.Proof.Protocol`, and
`LeanPoo.Proof.Refinement`.

This module provides four composable, domain-agnostic verification laws:
1. **Modular Method-Index Quantifier (`IndexAll` / `allCandidates`)**:
   Adding a new single- or multi-dispatch specialization (`register`, `contribute`,
   `registerWhen`) requires proving the invariant property ONLY for the new method.
2. **Conjunctive Multi-Axis MOP Policy Monotonicity (`conjunctivePolicy`)**:
   Extending a C4 conjunctive authorization generic via `contribute` or `registerWhen`
   monotonically tightens authorization (`extended.referenceCall args = .ok true →
   base.referenceCall args = .ok true`) and preserves `CacheSound`, automatically
   lifting any `Protocol` and yielding a `ProtocolRefinement` with zero re-proof of
   the state transitions.
3. **Live Cached MOP Execution (`CachedState` / `cachedPolicyProtocol`)**:
   A stateful system warming its `ShapeCache` step-by-step preserves BOTH the domain
   invariant `inv` AND `generic.CacheSound` across arbitrary multi-step traces while
   matching uncached `referenceCall` at every step.
4. **CLOS Standard Combination Soundness (`ContributionPreservesInv` / `standardDispatchProtocol`)**:
   When every `:around`, `:before`, `:primary`, and `:after` contribution in a
   `Multimethod.standard` (and its missing fallback) preserves `inv` on `StateM State`,
   the complete C4-combined effective method preserves `inv` and forms a `Protocol`.
-/

namespace LeanPoo.Proof.DispatchProtocol

open LeanPoo.Object
open LeanPoo.Object.MethodCombination
open LeanPoo.Proof
open LeanPoo.Functional.Transformation

/-! ## 0. `Specializer` Equality Helper -/

private theorem specializer_beq_iff (a b : Specializer) :
    (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqSpecializer.beq]

private theorem specializer_beq_false_iff (a b : Specializer) :
    (a == b) = false ↔ a ≠ b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqSpecializer.beq]

/-! ## 1. Modular Sparse-Index Quantifier -/

mutual
  /-- Inductive universal predicate over every method stored in a sparse `MethodIndex`. -/
  def IndexAll {Method : Type} (P : Method → Prop) : MethodIndex Method → Prop
    | .node values children => (∀ m ∈ values, P m) ∧ ChildrenAll P children

  /-- Inductive universal predicate over child entries of a sparse `MethodIndex`. -/
  def ChildrenAll {Method : Type} (P : Method → Prop) :
      List (Specializer × MethodIndex Method) → Prop
    | [] => True
    | entry :: rest => IndexAll P entry.2 ∧ ChildrenAll P rest
end

theorem IndexAll.empty {Method : Type} (P : Method → Prop) :
    IndexAll P (MethodIndex.empty : MethodIndex Method) :=
  ⟨(fun _ h => by cases h), trivial⟩

private theorem childrenAll_iff {Method : Type} {P : Method → Prop}
    (children : List (Specializer × MethodIndex Method)) :
    ChildrenAll P children ↔ ∀ entry ∈ children, IndexAll P entry.2 := by
  induction children with
  | nil => simp [ChildrenAll]
  | cons head tail ih =>
    simp only [ChildrenAll, ih, List.mem_cons, forall_eq_or_imp]

private theorem child?_all {Method : Type} {P : Method → Prop}
    {children : List (Specializer × MethodIndex Method)}
    (hChildren : ChildrenAll P children)
    (name : Specializer) (child : MethodIndex Method)
    (hFound : MethodIndex.child? children name = some child) :
    IndexAll P child := by
  induction children with
  | nil => simp [MethodIndex.child?] at hFound
  | cons head tail ih =>
    rcases head with ⟨k, v⟩
    rcases hChildren with ⟨hHead, hTail⟩
    simp only [MethodIndex.child?] at hFound
    split at hFound
    · cases hFound; exact hHead
    · exact ih hTail hFound

theorem IndexAll.alter {Method : Type} {P : Method → Prop}
    (index : MethodIndex Method) (path : List Specializer)
    (change : List Method → List Method)
    (hIndex : IndexAll P index)
    (hChange : ∀ ms, (∀ m ∈ ms, P m) → ∀ m ∈ change ms, P m) :
    IndexAll P (index.alter path change) := by
  induction path generalizing index with
  | nil =>
    cases index with
    | node values children =>
      unfold MethodIndex.alter
      exact ⟨hChange values hIndex.1, hIndex.2⟩
  | cons name rest ih =>
    cases index with
    | node values children =>
      unfold MethodIndex.alter
      dsimp only
      have hChildAll : IndexAll P ((MethodIndex.child? children name).getD MethodIndex.empty) := by
        cases hC : MethodIndex.child? children name with
        | none => exact IndexAll.empty P
        | some c => exact child?_all hIndex.2 name c hC
      have hUpdated : IndexAll P
          (((MethodIndex.child? children name).getD MethodIndex.empty).alter rest change) :=
        ih _ hChildAll
      have hOld : ∀ entry ∈ children, IndexAll P entry.2 :=
        (childrenAll_iff children).mp hIndex.2
      refine ⟨hIndex.1, (childrenAll_iff _).mpr ?_⟩
      by_cases hAny : children.any (fun entry => entry.1 == name) = true
      · simp only [hAny, ↓reduceIte]
        intro entry hMem
        rcases List.mem_map.mp hMem with ⟨orig, hOrig, rfl⟩
        by_cases hK : (orig.1 == name) = true
        · simp only [hK, ↓reduceIte]; exact hUpdated
        · simp only [hK]; exact hOld orig hOrig
      · simp only [hAny]
        intro entry hMem
        rcases List.mem_append.mp hMem with hL | hR
        · exact hOld entry hL
        · simp only [List.mem_singleton] at hR
          subst hR
          exact hUpdated

theorem IndexAll.insert {Method : Type} {P : Method → Prop}
    (index : MethodIndex Method) (path : List Specializer) (m : Method)
    (hIndex : IndexAll P index) (hM : P m) :
    IndexAll P (index.insert path m) :=
  IndexAll.alter index path (fun _ => [m]) hIndex (by
    intro _ _ x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hM)

theorem IndexAll.prepend {Method : Type} {P : Method → Prop}
    (index : MethodIndex Method) (path : List Specializer) (m : Method)
    (hIndex : IndexAll P index) (hM : P m) :
    IndexAll P (index.prepend path m) :=
  IndexAll.alter index path (m :: ·) hIndex (by
    intro ms hMs x hx
    rcases List.mem_cons.mp hx with rfl | hTail
    · exact hM
    · exact hMs x hTail)

theorem IndexAll.lookup {Method : Type} {P : Method → Prop}
    (index : MethodIndex Method) (path : List Specializer)
    (hIndex : IndexAll P index) :
    ∀ m ∈ index.lookup path, P m := by
  induction path generalizing index with
  | nil =>
    cases index with
    | node values children => simpa [MethodIndex.lookup] using hIndex.1
  | cons name rest ih =>
    cases index with
    | node values children =>
      unfold MethodIndex.lookup
      cases hC : MethodIndex.child? children name with
      | none => intro m hm; cases hm
      | some child =>
        exact ih child (child?_all hIndex.2 name child hC)

theorem IndexAll.reference {Method : Type} {P : Method → Prop}
    (index : MethodIndex Method) (orders : List (List Specializer))
    (hIndex : IndexAll P index) :
    ∀ m ∈ index.reference orders, P m := by
  intro m hMem
  unfold MethodIndex.reference at hMem
  rcases List.mem_flatMap.mp hMem with ⟨path, _, hIn⟩
  exact IndexAll.lookup index path hIndex m hIn

/-- Universal predicate over every candidate method registered in a `Multimethod`. -/
def allCandidates {Args Method Result : Type}
    (P : Method → Prop) (generic : Multimethod Args Method Result) : Prop :=
  IndexAll (fun c => P c.method) generic.index

theorem register_allCandidates {Args Method Result : Type} {P : Method → Prop}
    {generic updated : Multimethod Args Method Result}
    {specs : List Specializer} {m : Method}
    (hAll : allCandidates P generic) (hM : P m)
    (hReg : generic.register specs m = .ok updated) :
    allCandidates P updated := by
  unfold Multimethod.register at hReg
  split at hReg
  · cases hReg
  · cases hReg
    exact IndexAll.insert generic.index specs (.always m) hAll hM

theorem contribute_allCandidates {Args Method Result : Type} {P : Method → Prop}
    {generic updated : Multimethod Args Method Result}
    {specs : List Specializer} {m : Method}
    (hAll : allCandidates P generic) (hM : P m)
    (hContrib : generic.contribute specs m = .ok updated) :
    allCandidates P updated := by
  unfold Multimethod.contribute at hContrib
  split at hContrib
  · cases hContrib
  · cases hContrib
    exact IndexAll.prepend generic.index specs (.always m) hAll hM

theorem registerWhen_allCandidates {Args Method Result : Type} {P : Method → Prop}
    {generic updated : Multimethod Args Method Result}
    {specs : List Specializer} {pred : Args → Bool} {m : Method}
    (hAll : allCandidates P generic) (hM : P m)
    (hReg : generic.registerWhen specs pred m = .ok updated) :
    allCandidates P updated := by
  unfold Multimethod.registerWhen at hReg
  split at hReg
  · cases hReg
  · cases hReg
    exact IndexAll.prepend generic.index specs (.when pred m) hAll hM

/-- Every method actually selected for an argument tuple satisfies `P`. -/
theorem selected_all_of_allCandidates {Args Method Result : Type} {P : Method → Prop}
    (generic : Multimethod Args Method Result) (hAll : allCandidates P generic)
    (args : Args) (m : Method)
    (hMem : m ∈ ((generic.index.reference
      ((generic.precedence args).map fun order => order.map Specializer.prototype ++ [.any])).filterMap
      (MethodCandidate.selected args))) :
    P m := by
  rcases List.mem_filterMap.mp hMem with ⟨cand, hCand, hSel⟩
  have hP := IndexAll.reference generic.index _ hAll cand hCand
  unfold MethodCandidate.selected at hSel
  split at hSel
  · cases hSel; exact hP
  · cases hSel

/-! ## 2. Monotonicity of `prepend` and Conjunctive Multi-Axis MOP Policy -/

private theorem child?_map_update {Method : Type}
    (children : List (Specializer × MethodIndex Method))
    (name query : Specializer) (updated : MethodIndex Method)
    (hAny : children.any (fun entry => entry.1 == name) = true) :
    MethodIndex.child?
      (children.map fun entry => if entry.1 == name then (name, updated) else entry)
      query =
    if query == name then some updated else MethodIndex.child? children query := by
  induction children with
  | nil => simp at hAny
  | cons head tail ih =>
    rcases head with ⟨k, v⟩
    simp only [List.any_cons, Bool.or_eq_true] at hAny
    simp only [List.map_cons]
    by_cases hk : k = name
    · subst hk
      have hkT : (k == k) = true := (specializer_beq_iff k k).mpr rfl
      simp only [hkT, ↓reduceIte, MethodIndex.child?]
      by_cases hq : query = k
      · subst hq
        simp only [hkT, ↓reduceIte]
      · have hkqF : (k == query) = false := (specializer_beq_false_iff k query).mpr (Ne.symm hq)
        have hqkF : (query == k) = false := (specializer_beq_false_iff query k).mpr hq
        simp only [hkqF, hqkF, Bool.false_eq_true, ↓reduceIte]
        cases hRest : tail.any (fun entry => entry.1 == k) with
        | true =>
          rw [ih hRest]
          simp only [hqkF, Bool.false_eq_true, ↓reduceIte]
        | false =>
          have hId : tail.map (fun entry => if entry.1 == k then (k, updated) else entry) = tail := by
            clear ih hAny
            induction tail with
            | nil => rfl
            | cons e es ihMap =>
              simp only [List.any_cons, Bool.or_eq_false_iff] at hRest
              simp [hRest.1, ihMap hRest.2]
          rw [hId]
    · have hkF : (k == name) = false := (specializer_beq_false_iff k name).mpr hk
      have hTailAny : tail.any (fun entry => entry.1 == name) = true := by
        rcases hAny with hL | hR
        · exact absurd ((specializer_beq_iff k name).mp hL) hk
        · exact hR
      simp only [hkF, Bool.false_eq_true, ↓reduceIte, MethodIndex.child?]
      by_cases hkq : k = query
      · subst hkq
        have hkkT : (k == k) = true := (specializer_beq_iff k k).mpr rfl
        simp only [hkkT, hkF, Bool.false_eq_true, ↓reduceIte]
      · have hkqF : (k == query) = false := (specializer_beq_false_iff k query).mpr hkq
        simp only [hkqF, Bool.false_eq_true, ↓reduceIte]
        exact ih hTailAny

private theorem child?_append_new {Method : Type}
    (children : List (Specializer × MethodIndex Method))
    (name query : Specializer) (updated : MethodIndex Method)
    (hNone : children.any (fun entry => entry.1 == name) = false) :
    MethodIndex.child? (children ++ [(name, updated)]) query =
      if query == name then some updated else MethodIndex.child? children query := by
  induction children with
  | nil =>
    simp only [List.nil_append, MethodIndex.child?]
    by_cases hq : query = name
    · subst hq
      have hT : (query == query) = true := (specializer_beq_iff query query).mpr rfl
      simp [hT]
    · have hF1 : (name == query) = false := (specializer_beq_false_iff name query).mpr (Ne.symm hq)
      have hF2 : (query == name) = false := (specializer_beq_false_iff query name).mpr hq
      simp [hF1, hF2]
  | cons head tail ih =>
    rcases head with ⟨k, v⟩
    simp only [List.any_cons, Bool.or_eq_false_iff] at hNone
    simp only [List.cons_append, MethodIndex.child?]
    by_cases hkq : k = query
    · subst hkq
      have hT : (k == k) = true := (specializer_beq_iff k k).mpr rfl
      simp [hT, hNone.1]
    · have hF : (k == query) = false := (specializer_beq_false_iff k query).mpr hkq
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact ih hNone.2

private theorem child?_none_of_any_false {Method : Type}
    (children : List (Specializer × MethodIndex Method)) (name : Specializer)
    (hNone : children.any (fun entry => entry.1 == name) = false) :
    MethodIndex.child? children name = none := by
  induction children with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨k, v⟩
    simp only [List.any_cons, Bool.or_eq_false_iff] at hNone
    simp [MethodIndex.child?, hNone.1, ih hNone.2]

/-- Prepending a method at `path` never removes any previously indexed method at
any specialization tuple `query`. -/
theorem mem_lookup_prepend {Method : Type}
    (index : MethodIndex Method) (path query : List Specializer) (item m : Method)
    (hMem : m ∈ index.lookup query) :
    m ∈ (index.prepend path item).lookup query := by
  induction path generalizing index query with
  | nil =>
    cases index with
    | node values children =>
      cases query with
      | nil => simpa [MethodIndex.prepend, MethodIndex.alter, MethodIndex.lookup] using List.mem_cons_of_mem item hMem
      | cons q qs => simpa [MethodIndex.prepend, MethodIndex.alter, MethodIndex.lookup] using hMem
  | cons name rest ih =>
    cases index with
    | node values children =>
      cases query with
      | nil => simpa [MethodIndex.prepend, MethodIndex.alter, MethodIndex.lookup] using hMem
      | cons q qs =>
        unfold MethodIndex.prepend MethodIndex.alter MethodIndex.lookup at ⊢
        unfold MethodIndex.lookup at hMem
        cases hAny : children.any (fun entry => entry.1 == name) with
        | true =>
          simp only [↓reduceIte]
          rw [child?_map_update children name q _ hAny]
          by_cases hEq : q = name
          · subst hEq
            have hT : (q == q) = true := (specializer_beq_iff q q).mpr rfl
            simp only [hT, ↓reduceIte, Option.map_some, Option.getD_some]
            cases hC : MethodIndex.child? children q with
            | none => simp [hC] at hMem
            | some child =>
              simp only [hC, Option.map_some, Option.getD_some] at hMem ⊢
              exact ih child qs hMem
          · have hF : (q == name) = false := (specializer_beq_false_iff q name).mpr hEq
            simp only [hF, Bool.false_eq_true, ↓reduceIte]
            exact hMem
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [child?_append_new children name q _ hAny]
          by_cases hEq : q = name
          · subst hEq
            have hNone := child?_none_of_any_false children q hAny
            simp [hNone] at hMem
          · have hF : (q == name) = false := (specializer_beq_false_iff q name).mpr hEq
            simp only [hF, Bool.false_eq_true, ↓reduceIte]
            exact hMem

theorem mem_reference_prepend {Method : Type}
    (index : MethodIndex Method) (path : List Specializer)
    (orders : List (List Specializer)) (item m : Method)
    (hMem : m ∈ index.reference orders) :
    m ∈ (index.prepend path item).reference orders := by
  unfold MethodIndex.reference at hMem ⊢
  rcases List.mem_flatMap.mp hMem with ⟨q, hQ, hIn⟩
  exact List.mem_flatMap.mpr ⟨q, hQ, mem_lookup_prepend index path q item m hIn⟩

/-- A conjunctive single- or multi-dispatch MOP authorization generic over C4
hierarchies. Every applicable rule (`contribute` / `registerWhen`) must return
`true` under `MethodCombination.SimplePolicy.all`. -/
def conjunctivePolicy {Args : Type}
    (arity : Nat) (precedence : Args → List (List String)) :
    Multimethod Args (Args → Bool) Bool :=
  { arity
    precedence
    combine := fun checks args =>
      SimplePolicy.all.reduce (checks.toList.map (fun check => check args)) }

/-- Single-dispatch conjunctive MOP policy over any Lean type with `[C4Dispatch α]`. -/
def conjunctivePolicy1 {State α : Type} [C4Dispatch α] :
    Multimethod (State × α) ((State × α) → Bool) Bool :=
  conjunctivePolicy 1 (fun pair => [C4Dispatch.precedence pair.2])

/-- Binary multiple-dispatch conjunctive MOP policy over any pair `[C4Dispatch α]` × `[C4Dispatch β]`. -/
def conjunctivePolicy2 {State α β : Type} [C4Dispatch α] [C4Dispatch β] :
    Multimethod (State × (α × β)) ((State × (α × β)) → Bool) Bool :=
  conjunctivePolicy 2 (fun pair =>
    [C4Dispatch.precedence pair.2.1, C4Dispatch.precedence pair.2.2])

theorem conjunctivePolicy_cacheSound {Args : Type}
    (arity : Nat) (precedence : Args → List (List String)) :
    (conjunctivePolicy arity precedence).CacheSound :=
  Multimethod.cacheSound_of_empty _ rfl

/-- Characterization of conjunctive MOP approval on any `Multimethod` using
`SimplePolicy.all`. -/
theorem conjunctive_reference_eq_true_iff {Args : Type}
    (generic : Multimethod Args (Args → Bool) Bool)
    (hComb : generic.combine = fun checks args =>
      SimplePolicy.all.reduce (checks.toList.map (fun check => check args)))
    (args : Args) :
    generic.referenceCall args = .ok true ↔
      (generic.precedence args).length = generic.arity ∧
      ∀ cand ∈ generic.index.reference
        ((generic.precedence args).map fun order => order.map Specializer.prototype ++ [.any]),
        cand.applies args = true → cand.method args = true := by
  unfold Multimethod.referenceCall
  rw [hComb]
  by_cases hArity : (generic.precedence args).length = generic.arity
  · simp only [hArity, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, true_and]
    rw [SimplePolicy.all_values, List.all_eq_true]
    constructor
    · intro hAll cand hCand hApp
      have hMemSel : cand.method ∈ List.filterMap (MethodCandidate.selected args)
          (generic.index.reference
            ((generic.precedence args).map fun order => order.map Specializer.prototype ++ [.any])) :=
        List.mem_filterMap.mpr ⟨cand, hCand, by simp [MethodCandidate.selected, hApp]⟩
      have hMemMap : cand.method args ∈ List.map (fun check => check args)
          (List.filterMap (MethodCandidate.selected args)
            (generic.index.reference
              ((generic.precedence args).map fun order => order.map Specializer.prototype ++ [.any]))) :=
        List.mem_map.mpr ⟨cand.method, hMemSel, rfl⟩
      exact hAll (cand.method args) hMemMap
    · intro hAll b hB
      rcases List.mem_map.mp hB with ⟨p, hP, rfl⟩
      rcases List.mem_filterMap.mp hP with ⟨cand, hCand, hSel⟩
      unfold MethodCandidate.selected at hSel
      split at hSel
      · rename_i hApp
        cases hSel
        exact hAll cand hCand hApp
      · cases hSel
  · have hBne : ((generic.precedence args).length != generic.arity) = true := by
      simpa [bne_iff_ne] using hArity
    simp [hBne, hArity]

/-- Adding an unconditional conjunctive rule via `contribute` monotonically
tightens authorization and preserves `CacheSound`. -/
theorem conjunctive_contribute_refines {Args : Type}
    {base extended : Multimethod Args (Args → Bool) Bool}
    (hComb : base.combine = fun checks args =>
      SimplePolicy.all.reduce (checks.toList.map (fun check => check args)))
    {specs : List Specializer} {rule : Args → Bool}
    (hExt : base.contribute specs rule = .ok extended) :
    extended.CacheSound ∧
    (extended.combine = fun checks args =>
      SimplePolicy.all.reduce (checks.toList.map (fun check => check args))) ∧
    ∀ args, extended.referenceCall args = .ok true → base.referenceCall args = .ok true := by
  unfold Multimethod.contribute at hExt
  split at hExt
  · cases hExt
  · cases hExt
    refine ⟨Multimethod.cacheSound_of_empty _ rfl, hComb, ?_⟩
    intro args hOk
    let ext : Multimethod Args (Args → Bool) Bool :=
      { base with index := base.index.prepend specs (.always rule), cache := {} }
    have hExtComb : ext.combine = fun checks args =>
        SimplePolicy.all.reduce (checks.toList.map (fun check => check args)) := hComb
    have hOk' := (conjunctive_reference_eq_true_iff ext hExtComb args).mp hOk
    rw [conjunctive_reference_eq_true_iff base hComb args]
    refine ⟨hOk'.1, fun cand hCand hApp => ?_⟩
    exact hOk'.2 cand (mem_reference_prepend base.index specs _ (.always rule) cand hCand) hApp

/-- Adding a value-guarded conjunctive rule via `registerWhen` monotonically
tightens authorization and preserves `CacheSound`. -/
theorem conjunctive_registerWhen_refines {Args : Type}
    {base extended : Multimethod Args (Args → Bool) Bool}
    (hComb : base.combine = fun checks args =>
      SimplePolicy.all.reduce (checks.toList.map (fun check => check args)))
    {specs : List Specializer} {pred rule : Args → Bool}
    (hExt : base.registerWhen specs pred rule = .ok extended) :
    extended.CacheSound ∧
    (extended.combine = fun checks args =>
      SimplePolicy.all.reduce (checks.toList.map (fun check => check args))) ∧
    ∀ args, extended.referenceCall args = .ok true → base.referenceCall args = .ok true := by
  unfold Multimethod.registerWhen at hExt
  split at hExt
  · cases hExt
  · cases hExt
    refine ⟨Multimethod.cacheSound_of_empty _ rfl, hComb, ?_⟩
    intro args hOk
    let ext : Multimethod Args (Args → Bool) Bool :=
      { base with index := base.index.prepend specs (.when pred rule), cache := {} }
    have hExtComb : ext.combine = fun checks args =>
        SimplePolicy.all.reduce (checks.toList.map (fun check => check args)) := hComb
    have hOk' := (conjunctive_reference_eq_true_iff ext hExtComb args).mp hOk
    rw [conjunctive_reference_eq_true_iff base hComb args]
    refine ⟨hOk'.1, fun cand hCand hApp => ?_⟩
    exact hOk'.2 cand (mem_reference_prepend base.index specs _ (.when pred rule) cand hCand) hApp

/-- Lift any `Protocol` by guarding it with a MOP policy `policy.referenceCall (s, e) = .ok true`. -/
@[instance_reducible] def withMopPolicy {State Effect Method : Type}
    (base : Protocol State Effect)
    (policy : Multimethod (State × Effect) Method Bool) : Protocol State Effect :=
  Protocol.applyMixin (Protocol.guardMixin (fun s e => policy.referenceCall (s, e) = .ok true)) base

/-- Extending a conjunctive MOP policy via `contribute` or `registerWhen` yields
an automatic `ProtocolRefinement` to the base MOP-guarded protocol with zero
re-proof of the underlying state transitions. -/
def conjunctivePolicyRefinement {State Effect : Type}
    (base : Protocol State Effect)
    (policy extended : Multimethod (State × Effect) ((State × Effect) → Bool) Bool)
    (hTight : ∀ args, extended.referenceCall args = .ok true → policy.referenceCall args = .ok true) :
    ProtocolRefinement
      (withMopPolicy base extended).authorized
      (withMopPolicy base extended).transition
      (withMopPolicy base policy) where
  project := id
  sim := fun s e _ _ hAuth hStep => Or.inr ⟨e, ⟨hAuth.1, hTight (s, e) hAuth.2⟩, hStep⟩

/-! ## 3. Live Cached MOP Protocol (Joint Invariant + `CacheSound` Preservation) -/

/-- Live runtime state pairing a domain state `State` with a warming
`Multimethod` whose `ShapeCache` evolves on every dispatch call. -/
structure CachedState (State Effect Method : Type) where
  domain : State
  policy : Multimethod (State × Effect) Method Bool

/-- Live cached MOP protocol: each step executes `s.policy.call (s.domain, e)`,
warming the `ShapeCache` while preserving BOTH `base.inv` AND `CacheSound`. -/
@[instance_reducible] def cachedPolicyProtocol {State Effect Method : Type}
    (base : Protocol State Effect) :
    Protocol (CachedState State Effect Method) Effect where
  inv cs := base.inv cs.domain ∧ cs.policy.CacheSound
  authorized cs e := base.authorized cs.domain e ∧ cs.policy.referenceCall (cs.domain, e) = .ok true
  transition cs e cs' :=
    base.transition cs.domain e cs'.domain ∧
    cs.policy.call (cs.domain, e) = .ok (true, cs'.policy)
  step_sound := by
    intro cs e cs' hInv hAuth hStep
    exact ⟨base.step_sound cs.domain e cs'.domain hInv.1 hAuth.1 hStep.1,
      cs.policy.call_preserves hInv.2 (cs.domain, e) true cs'.policy hStep.2⟩

/-- Along any live cached trace, the shape cache stays `CacheSound` and every
step's cached result matches uncached C4 `referenceCall`. -/
theorem cachedPolicy_trace_sound {State Effect Method : Type}
    (base : Protocol State Effect)
    {cs0 cs1 : CachedState State Effect Method} {tr : List Effect}
    (hInit : base.inv cs0.domain ∧ cs0.policy.CacheSound)
    (hTr : AuthorizedTrace (cachedPolicyProtocol base).toEffectSystem cs0 tr cs1) :
    base.inv cs1.domain ∧ cs1.policy.CacheSound :=
  (cachedPolicyProtocol base).trace_sound hInit hTr

/-- A cache-sound call produces `.ok (true, nextPolicy)` iff uncached
`referenceCall` approves the call. -/
theorem cached_call_approved_iff_reference {State Effect Method : Type}
    (policy : Multimethod (State × Effect) Method Bool)
    (hSound : policy.CacheSound) (s : State) (e : Effect) :
    (∃ nextPolicy, policy.call (s, e) = .ok (true, nextPolicy)) ↔
      policy.referenceCall (s, e) = .ok true := by
  have hCorr := policy.call_correct hSound (s, e)
  constructor
  · rintro ⟨next, hCall⟩
    rw [hCall] at hCorr
    simpa [Except.map] using hCorr.symm
  · intro hRef
    rw [hRef] at hCorr
    cases hCall : policy.call (s, e) with
    | error err => simp [hCall, Except.map] at hCorr
    | ok pair =>
      rcases pair with ⟨b, next⟩
      simp [hCall, Except.map] at hCorr
      subst hCorr
      exact ⟨next, rfl⟩

/-! ## 4. CLOS Standard Combination (`:around`/`:before`/`:primary`/`:after`) Soundness -/

/-- A `:before` or `:after` side method on `StateM State` preserves `inv`. -/
def SidePreservesInv {State Effect : Type} (inv : State → Prop)
    (m : SideMethod Effect (StateM State)) : Prop :=
  ∀ s e, inv s → inv (m e s).2

/-- A `:primary` or `:around` submethod on `StateM State` preserves `inv`
whenever its `next` continuation preserves `inv`. -/
def SubPreservesInv {State Effect R : Type} (inv : State → Prop)
    (m : SubMethod Effect (StateM State) R) : Prop :=
  ∀ (next : Unit → StateM State R),
    (∀ s, inv s → inv (next () s).2) →
    ∀ s e, inv s → inv (m next e s).2

/-- Modular invariant-preservation predicate for a CLOS `Contribution`. -/
def ContributionPreservesInv {State Effect R : Type} (inv : State → Prop) :
    Contribution Effect (StateM State) R → Prop
  | .primary m => SubPreservesInv inv m
  | .before m => SidePreservesInv inv m
  | .after m => SidePreservesInv inv m
  | .around m => SubPreservesInv inv m

theorem runSides_preserves_inv {State Effect : Type} {inv : State → Prop}
    (methods : List (SideMethod Effect (StateM State)))
    (hAll : ∀ m ∈ methods, SidePreservesInv inv m)
    (s : State) (e : Effect) (hInv : inv s) :
    inv (runSides methods e s).2 := by
  induction methods generalizing s with
  | nil => exact hInv
  | cons m rest ih =>
    have hM : SidePreservesInv inv m := hAll m (List.mem_cons_self ..)
    have hRest : ∀ x ∈ rest, SidePreservesInv inv x :=
      fun x hx => hAll x (List.mem_cons_of_mem m hx)
    exact ih hRest (m e s).2 (hM s e hInv)

theorem callChain_preserves_inv {State Effect R : Type} {inv : State → Prop}
    (methods : List (SubMethod Effect (StateM State) R))
    (onExhausted : Effect → StateM State R)
    (hAll : ∀ m ∈ methods, SubPreservesInv inv m)
    (hExh : ∀ s e, inv s → inv (onExhausted e s).2)
    (s : State) (e : Effect) (hInv : inv s) :
    inv (callChain methods onExhausted e s).2 := by
  induction methods generalizing s with
  | nil => exact hExh s e hInv
  | cons m rest ih =>
    have hM : SubPreservesInv inv m := hAll m (List.mem_cons_self ..)
    have hRest : ∀ x ∈ rest, SubPreservesInv inv x :=
      fun x hx => hAll x (List.mem_cons_of_mem m hx)
    exact hM (fun _ => callChain rest onExhausted e) (fun s' hs' => ih hRest s' hs') s e hInv

private theorem foldr_prepend_preserves {State Effect R : Type} {inv : State → Prop}
    (contribs : List (Contribution Effect (StateM State) R))
    (hAll : ∀ c ∈ contribs, ContributionPreservesInv inv c) :
    let m := contribs.foldr (fun c acc => acc.prepend c) ({} : Methods Effect (StateM State) R)
    (∀ x ∈ m.primary, SubPreservesInv inv x) ∧
    (∀ x ∈ m.before, SidePreservesInv inv x) ∧
    (∀ x ∈ m.after, SidePreservesInv inv x) ∧
    (∀ x ∈ m.around, SubPreservesInv inv x) := by
  induction contribs with
  | nil => simp
  | cons c rest ih =>
    have hC := hAll c (List.mem_cons_self ..)
    have hR := ih (fun x hx => hAll x (List.mem_cons_of_mem c hx))
    rcases hR with ⟨hP, hB, hA, hAr⟩
    cases c with
    | primary f =>
      refine ⟨fun x hx => ?_, hB, hA, hAr⟩
      rcases List.mem_cons.mp hx with rfl | hT
      · exact hC
      · exact hP x hT
    | before f =>
      refine ⟨hP, fun x hx => ?_, hA, hAr⟩
      rcases List.mem_cons.mp hx with rfl | hT
      · exact hC
      · exact hB x hT
    | after f =>
      refine ⟨hP, hB, fun x hx => ?_, hAr⟩
      rcases List.mem_cons.mp hx with rfl | hT
      · exact hC
      · exact hA x hT
    | around f =>
      refine ⟨hP, hB, hA, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hT
      · exact hC
      · exact hAr x hT

/-- If every `:around`, `:before`, `:primary`, and `:after` contribution in a
`Multimethod.standard` (plus `onMissing`) preserves `inv`, then executing the
C4-dispatched effective method preserves `inv` for every effect. -/
theorem standard_reference_preserves_inv {State Effect R : Type}
    {inv : State → Prop}
    (generic : Multimethod Effect (Contribution Effect (StateM State) R) (StateM State R))
    (onMissing : Effect → StateM State R)
    (hComb : generic.combine = fun contributions args =>
      let methods := contributions.toList.foldr
        (fun contribution methods => methods.prepend contribution)
        ({} : Methods Effect (StateM State) R)
      (effective methods onMissing) args)
    (hAll : allCandidates (ContributionPreservesInv inv) generic)
    (hMiss : ∀ s e, inv s → inv (onMissing e s).2)
    (s : State) (e : Effect) (action : StateM State R)
    (hInv : inv s) (hRef : generic.referenceCall e = .ok action) :
    inv (action s).2 := by
  unfold Multimethod.referenceCall at hRef
  dsimp only at hRef
  split at hRef
  · cases hRef
  · cases hRef
    rw [hComb]
    have hSelAll : ∀ c ∈ ((generic.index.reference
      ((generic.precedence e).map fun order => order.map Specializer.prototype ++ [.any])).filterMap
      (MethodCandidate.selected e)), ContributionPreservesInv inv c :=
      fun c hc => selected_all_of_allCandidates generic hAll e c hc
    let selected := (generic.index.reference
      ((generic.precedence e).map fun order => order.map Specializer.prototype ++ [.any])).filterMap
      (MethodCandidate.selected e)
    let methods : Methods Effect (StateM State) R :=
      selected.foldr (fun c acc => acc.prepend c) {}
    have hGroups := foldr_prepend_preserves selected hSelAll
    rcases hGroups with ⟨hP, hB, hA, hAr⟩
    change inv (effective methods onMissing e s).2
    unfold effective
    refine callChain_preserves_inv methods.around _ hAr ?_ s e hInv
    intro s1 e1 hInv1
    have hAfterBefore : inv (runSides methods.before e1 s1).2 :=
      runSides_preserves_inv methods.before hB s1 e1 hInv1
    have hAfterPrimary : inv (callChain methods.primary onMissing e1 (runSides methods.before e1 s1).2).2 :=
      callChain_preserves_inv methods.primary onMissing hP hMiss _ e1 hAfterBefore
    have hAfterRev : ∀ x ∈ methods.after.reverse, SidePreservesInv inv x :=
      fun x hx => hA x (List.mem_reverse.mp hx)
    exact runSides_preserves_inv methods.after.reverse hAfterRev _ e1 hAfterPrimary

/-- Turn any invariant-preserving `Multimethod.standard` generic into a
certified `Protocol State Effect` whose transitions are dispatched by CLOS C4
method combination. -/
@[instance_reducible] def standardDispatchProtocol {State Effect R : Type}
    (inv : State → Prop) (authorized : State → Effect → Prop)
    (generic : Multimethod Effect (Contribution Effect (StateM State) R) (StateM State R))
    (onMissing : Effect → StateM State R)
    (hComb : generic.combine = fun contributions args =>
      let methods := contributions.toList.foldr
        (fun contribution methods => methods.prepend contribution)
        ({} : Methods Effect (StateM State) R)
      (effective methods onMissing) args)
    (hAll : allCandidates (ContributionPreservesInv inv) generic)
    (hMiss : ∀ s e, inv s → inv (onMissing e s).2) :
    Protocol State Effect where
  inv := inv
  authorized := authorized
  transition s e s' := ∃ action, generic.referenceCall e = .ok action ∧ (action s).2 = s'
  step_sound := by
    intro s e s' hInv _ hStep
    rcases hStep with ⟨action, hRef, rfl⟩
    exact standard_reference_preserves_inv generic onMissing hComb hAll hMiss s e action hInv hRef

end LeanPoo.Proof.DispatchProtocol
