-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

/-!
Kernel-verified alignment models (§16) for `gerbil-poo`:
- Generalized specializers & Cecil-style predicate/EQL dispatch over sparse
  `MethodIndex` (`mop/methods/specializers.ss`): strict rank hierarchy
  (`eql > predicate > prototype > any`), antisymmetry of `compareSpec`,
  base-precedence inheritance, conjunctive predicate specificity, and sparse
  base-key candidate narrowing soundness.
- Direct-style algebraic `CallNext` / `NextMethod?` & tail-equivalence
  replacement validation (`mop/methods/effects.ss`): zero-capture tail
  semantics, argument preservation on `none`, `around` vs `primary` replacement
  scoping with respect to `after`, and tail-equivalence admission.
- Optional / keyword / rest / curried-required calling conventions
  (`mop/methods/conventions.ss`): default filling and curried-required parity.
- Runtime optimizations (`object/construction.ss`, `mop/methods/orthogonal.ss`,
  `mop/methods/subjective.ss`): arbitrary-depth plain-chain single-pass slot
  assembly equivalence, revision-checked weak descriptor evidence soundness,
  and warm `protocol-call` identity preservation.
-/

namespace LeanPoo.Proof.Gerbil.RuntimeCacheAlignment

-- ============================================================================
-- §16.1 Generalized Specializers & Sparse Base-Key Narrowing Soundness
-- ============================================================================

inductive GenSpec where
  | any
  | prototype (target : String)
  | predicate (base : GenSpec) (preds : List String)
  | eql (val : Nat) (base : GenSpec)
  deriving DecidableEq, Repr

def specRank : GenSpec → Nat
  | .any            => 0
  | .prototype _    => 1
  | .predicate _ _  => 2
  | .eql _ _        => 3

theorem specRank_strict_hierarchy (t : String) (b : GenSpec) (ps : List String) (v : Nat) :
    specRank (.eql v b) > specRank (.predicate b ps) ∧
    specRank (.predicate b ps) > specRank (.prototype t) ∧
    specRank (.prototype t) > specRank .any := by
  simp [specRank]

def cplIndex (target : String) : List String → Nat
  | []      => 1000000
  | x :: xs => if x == target then 0 else cplIndex target xs + 1

def listSubset (small big : List String) : Bool :=
  small.all (fun p => big.contains p)

def compareNat (a b : Nat) : Int :=
  if a < b then -1 else if a > b then 1 else 0

theorem compareNat_antiSymmetric (a b : Nat) : compareNat a b = -(compareNat b a) := by
  unfold compareNat
  by_cases h1 : a < b
  · have h2 : ¬ b < a := Nat.not_lt.mpr (Nat.le_of_lt h1)
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]

def comparePredLists (ps1 ps2 : List String) : Int :=
  let d1 := ps1.length
  let d2 := ps2.length
  if d1 > d2 && listSubset ps2 ps1 then -1
  else if d2 > d1 && listSubset ps1 ps2 then 1
  else compareNat d2 d1

theorem comparePredLists_antiSymmetric (ps1 ps2 : List String) :
    comparePredLists ps1 ps2 = -(comparePredLists ps2 ps1) := by
  unfold comparePredLists
  by_cases h1 : ps1.length > ps2.length ∧ listSubset ps2 ps1 = true
  · have h2 : ¬ (ps2.length > ps1.length ∧ listSubset ps1 ps2 = true) := by
      intro h; omega
    simp [h1.1, h1.2, h2]
  · by_cases h2 : ps2.length > ps1.length ∧ listSubset ps1 ps2 = true
    · simp [h1, h2.1, h2.2]
    · have hb1 : (decide (ps1.length > ps2.length) && listSubset ps2 ps1) = false := by
        cases hc : listSubset ps2 ps1 <;> simp_all
      have hb2 : (decide (ps2.length > ps1.length) && listSubset ps1 ps2) = false := by
        cases hc : listSubset ps1 ps2 <;> simp_all
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
      exact compareNat_antiSymmetric ps2.length ps1.length

def compareSpec (a b : GenSpec) (cpl : List String) : Int :=
  let ra := specRank a
  let rb := specRank b
  if ra > rb then -1
  else if ra < rb then 1
  else
    match a, b with
    | .any, .any => 0
    | .prototype ta, .prototype tb =>
        if ta == tb then 0 else compareNat (cplIndex ta cpl) (cplIndex tb cpl)
    | .predicate ba psa, .predicate bb psb =>
        let bc := compareSpec ba bb cpl
        if bc != 0 then bc else comparePredLists psa psb
    | .eql _ ba, .eql _ bb =>
        compareSpec ba bb cpl
    | _, _ => 0

theorem compareSpec_antiSymmetric (a b : GenSpec) (cpl : List String) :
    compareSpec a b cpl = -(compareSpec b a cpl) := by
  match a, b with
  | .any, .any => simp [compareSpec, specRank]
  | .any, .prototype _ => simp [compareSpec, specRank]
  | .any, .predicate _ _ => simp [compareSpec, specRank]
  | .any, .eql _ _ => simp [compareSpec, specRank]
  | .prototype _, .any => simp [compareSpec, specRank]
  | .prototype ta, .prototype tb =>
      simp only [compareSpec, specRank, Nat.lt_irrefl, ↓reduceIte]
      by_cases h : ta = tb
      · subst h; simp
      · have h1 : (ta == tb) = false := beq_false_of_ne h
        have h2 : (tb == ta) = false := beq_false_of_ne (Ne.symm h)
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact compareNat_antiSymmetric (cplIndex ta cpl) (cplIndex tb cpl)
  | .prototype _, .predicate _ _ => simp [compareSpec, specRank]
  | .prototype _, .eql _ _ => simp [compareSpec, specRank]
  | .predicate _ _, .any => simp [compareSpec, specRank]
  | .predicate _ _, .prototype _ => simp [compareSpec, specRank]
  | .predicate ba psa, .predicate bb psb =>
      simp only [compareSpec, specRank, Nat.lt_irrefl, ↓reduceIte]
      have ih := compareSpec_antiSymmetric ba bb cpl
      by_cases h : compareSpec ba bb cpl = 0
      · have h' : compareSpec bb ba cpl = 0 := by omega
        simp only [h, h', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact comparePredLists_antiSymmetric psa psb
      · have h' : compareSpec bb ba cpl ≠ 0 := by omega
        have hb1 : (compareSpec ba bb cpl != 0) = true := bne_iff_ne.mpr h
        have hb2 : (compareSpec bb ba cpl != 0) = true := bne_iff_ne.mpr h'
        simp only [hb1, hb2, ↓reduceIte]
        exact ih
  | .predicate _ _, .eql _ _ => simp [compareSpec, specRank]
  | .eql _ _, .any => simp [compareSpec, specRank]
  | .eql _ _, .prototype _ => simp [compareSpec, specRank]
  | .eql _ _, .predicate _ _ => simp [compareSpec, specRank]
  | .eql _ ba, .eql _ bb =>
      simp only [compareSpec, specRank, Nat.lt_irrefl, ↓reduceIte]
      exact compareSpec_antiSymmetric ba bb cpl

theorem eql_strictly_precedes_nonEql (v : Nat) (be other : GenSpec) (cpl : List String)
    (hNonEql : specRank other < 3) :
    compareSpec (.eql v be) other cpl = -1 := by
  cases other <;> simp [compareSpec, specRank] at hNonEql ⊢

theorem predicate_inherits_base_precedence (b1 b2 : GenSpec) (ps1 ps2 : List String)
    (cpl : List String) (hBase : compareSpec b1 b2 cpl = -1) :
    compareSpec (.predicate b1 ps1) (.predicate b2 ps2) cpl = -1 := by
  simp [compareSpec, specRank, hBase]

theorem listSubset_tail (p : String) (ps : List String) :
    listSubset ps (p :: ps) = true := by
  unfold listSubset
  rw [List.all_eq_true]
  intro x hx
  simp [hx]

theorem predicate_conjunction_strictly_more_specific (b : GenSpec) (p : String) (ps : List String)
    (cpl : List String) (hBaseEq : compareSpec b b cpl = 0) :
    compareSpec (.predicate b (p :: ps)) (.predicate b ps) cpl = -1 := by
  have hSub := listSubset_tail p ps
  simp [compareSpec, specRank, hBaseEq, comparePredLists, hSub]

/-- Sparse base key extracted for `MethodIndex` lookup (`none` = universal `any`). -/
def specBaseKey : GenSpec → Option String
  | .any           => none
  | .prototype t   => some t
  | .predicate b _ => specBaseKey b
  | .eql _ b       => specBaseKey b

def baseKeyMatches (key : Option String) (cpl : List String) : Bool :=
  match key with
  | none   => true
  | some t => cpl.contains t

def specMatches (evalPred : String → Nat → Bool) (s : GenSpec) (v : Nat) (cpl : List String) : Bool :=
  match s with
  | .any           => true
  | .prototype t   => cpl.contains t
  | .predicate b ps => specMatches evalPred b v cpl && ps.all (fun p => evalPred p v)
  | .eql target b  => (target == v) && specMatches evalPred b v cpl

/-- Soundness of sparse `MethodIndex` candidate narrowing: any argument satisfying
    a generalized specializer (prototype, predicate, or eql) MUST match its extracted
    base key in the C4 precedence list, so sparse lookup never drops an applicable method. -/
theorem sparseBaseKey_soundness (evalPred : String → Nat → Bool) (s : GenSpec)
    (v : Nat) (cpl : List String) (hMatch : specMatches evalPred s v cpl = true) :
    baseKeyMatches (specBaseKey s) cpl = true := by
  induction s with
  | any => rfl
  | prototype t =>
      simpa [specBaseKey, baseKeyMatches, specMatches] using hMatch
  | predicate b ps ih =>
      simp only [specMatches, Bool.and_eq_true] at hMatch
      simpa [specBaseKey] using ih hMatch.1
  | eql target b ih =>
      simp only [specMatches, Bool.and_eq_true] at hMatch
      simpa [specBaseKey] using ih hMatch.2

-- ============================================================================
-- §16.2 Direct-Style Algebraic CallNext / NextMethod? & Tail-Equivalence
-- ============================================================================

/-- Direct-style method outcome using `CallNext` (optional replacement args)
    and `NextMethod?` (boolean flag indicating whether a tail exists). -/
inductive DirectAction (Args Res : Type) where
  | ret (value : Res)
  | callNext (replacement : Option Args) (finish : Res → Res)

def runDirectChain {Args Res : Type}
    (methods : List (Args → Bool → DirectAction Args Res))
    (fallback : Args → Res)
    (args : Args) : Res :=
  match methods with
  | [] => fallback args
  | m :: rest =>
      let hasNext := !rest.isEmpty
      match m args hasNext with
      | .ret v => v
      | .callNext none finish => finish (runDirectChain rest fallback args)
      | .callNext (some newArgs) finish => finish (runDirectChain rest fallback newArgs)

theorem nextMethodP_iff_tail_nonempty {Args Res : Type}
    (rest : List (Args → Bool → DirectAction Args Res)) :
    (!rest.isEmpty) = true ↔ rest ≠ [] := by
  cases rest <;> simp

theorem directCallNext_none_preserves_args {Args Res : Type}
    (finish : Res → Res) (rest : List (Args → Bool → DirectAction Args Res))
    (fallback : Args → Res) (args : Args) :
    runDirectChain ((fun _ _ => .callNext none finish) :: rest) fallback args =
      finish (runDirectChain rest fallback args) := by
  rfl

/-- Traced direct-style standard execution: records `(beforeArgs, primaryArgs, afterArgs)`
    to prove `around` replacement flows to all inner phases while `primary` replacement
    preserves `after`'s argument row. -/
structure DirectStandardTrace (Args Res : Type) where
  result      : Res
  beforeArgs  : Args
  afterArgs   : Args
  deriving DecidableEq

def runDirectStandard {Args Res : Type}
    (aroundRepl : Option Args)
    (primaryRepl : Option Args)
    (tailPrimary : Args → Res)
    (initialArgs : Args) : DirectStandardTrace Args Res :=
  let coreArgs := aroundRepl.getD initialArgs
  let primaryArgs := primaryRepl.getD coreArgs
  { result := tailPrimary primaryArgs
    beforeArgs := coreArgs
    afterArgs := coreArgs }

theorem directCallNext_around_replaces_core_args {Args Res : Type}
    (newArgs initialArgs : Args) (tailPrimary : Args → Res) :
    let tr := runDirectStandard (some newArgs) none tailPrimary initialArgs
    tr.beforeArgs = newArgs ∧ tr.afterArgs = newArgs ∧ tr.result = tailPrimary newArgs := by
  simp [runDirectStandard]

theorem directCallNext_primary_preserves_after_args {Args Res : Type}
    (primArgs initialArgs : Args) (tailPrimary : Args → Res) :
    let tr := runDirectStandard none (some primArgs) tailPrimary initialArgs
    tr.beforeArgs = initialArgs ∧ tr.afterArgs = initialArgs ∧ tr.result = tailPrimary primArgs := by
  simp [runDirectStandard]

/-- Tail-equivalence validator (LTUO Ch. 9 Hard Exercise): accepts replacement
    arguments iff the applicable method tail for `newArgs` equals `expectedTail`. -/
def tailReplacementAllowed {Args Method : Type} [DecidableEq Method]
    (applicableTail : Args → List Method) (expectedTail : List Method) (newArgs : Args) : Bool :=
  decide (applicableTail newArgs = expectedTail)

theorem tailValidator_iff_equal_tail {Args Method : Type} [DecidableEq Method]
    (applicableTail : Args → List Method) (expectedTail : List Method) (newArgs : Args) :
    tailReplacementAllowed applicableTail expectedTail newArgs = true ↔
      applicableTail newArgs = expectedTail := by
  simp [tailReplacementAllowed]

-- ============================================================================
-- §16.3 Optional / Keyword / Curried-Required Calling Conventions
-- ============================================================================

def fillOptionals {α : Type} : List α → List α → List α
  | [], _ => []
  | d :: ds, [] => d :: fillOptionals ds []
  | _ :: ds, x :: xs => x :: fillOptionals ds xs

def resolveKeywords {V : Type} (defaults : List (String × V)) (supplied : List (String × V)) :
    List (String × V) :=
  defaults.map fun (k, d) =>
    match supplied.find? (fun p => p.1 == k) with
    | some (_, v) => (k, v)
    | none        => (k, d)

theorem fillOptionals_missing_uses_defaults {α : Type} (ds : List α) :
    fillOptionals ds [] = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [fillOptionals, ih]

theorem resolveKeywords_prefers_supplied {V : Type} (k : String) (d v : V)
    (restDef : List (String × V)) (restSup : List (String × V)) :
    resolveKeywords ((k, d) :: restDef) ((k, v) :: restSup) =
      (k, v) :: resolveKeywords restDef ((k, v) :: restSup) := by
  simp [resolveKeywords]

def curriedPrefixAccept {α β : Type} :
    (n : Nat) → (List α → List α → β) → List α → List α → β
  | 0,     k, acc, tail => k acc.reverse tail
  | _ + 1, k, acc, []   => k acc.reverse []
  | n + 1, k, acc, x :: xs => curriedPrefixAccept n k (x :: acc) xs

theorem curriedRequired_optKw_eq_uncurried {α β : Type}
    (req tail : List α) (k : List α → List α → β) :
    curriedPrefixAccept req.length k [] (req ++ tail) = k req tail := by
  suffices ∀ acc, curriedPrefixAccept req.length k acc (req ++ tail) = k (acc.reverse ++ req) tail by
    simpa using this []
  induction req with
  | nil =>
      intro acc
      simp [curriedPrefixAccept]
  | cons x xs ih =>
      intro acc
      simp only [List.length_cons, List.cons_append, curriedPrefixAccept]
      rw [ih (x :: acc)]
      simp [List.append_assoc]

-- ============================================================================
-- §16.4 Arbitrary-Depth Plain-Chain Slot Assembly & Evidence Cache Soundness
-- ============================================================================

abbrev SlotName := String
abbrev SlotSpecVal := Nat

/-- Model of two-pass `assemble-slot-funs!` when every slot spec discards super
    (`$constant-slot-spec` / `$self-slot-spec`): pass 1 overwrites each slot with
    `[spec]` in reverse C4 order, pass 2 compiles each 1-element list via `compile`. -/
def upsertAssoc {V : Type} (m : List (SlotName × V)) (k : SlotName) (v : V) :
    List (SlotName × V) :=
  match m with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: upsertAssoc rest k v

def assembleTwoPass (compile : SlotSpecVal → Nat) (chain : List (List (SlotName × SlotSpecVal))) :
    List (SlotName × Nat) :=
  let staged := chain.foldl
    (fun acc protoSlots =>
      protoSlots.foldl (fun m kv => upsertAssoc m kv.1 [kv.2]) acc)
    []
  staged.map fun (k, specs) => (k, compile (specs.headD 0))

def assemblePlainChainDirect (compile : SlotSpecVal → Nat)
    (chain : List (List (SlotName × SlotSpecVal))) : List (SlotName × Nat) :=
  chain.foldl
    (fun acc protoSlots =>
      protoSlots.foldl (fun m kv => upsertAssoc m kv.1 (compile kv.2)) acc)
    []

theorem upsertAssoc_map {V W : Type} (f : V → W) (m : List (SlotName × V)) (k : SlotName) (v : V) :
    (upsertAssoc m k v).map (fun p => (p.1, f p.2)) =
      upsertAssoc (m.map (fun p => (p.1, f p.2))) k (f v) := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
      rcases kv with ⟨k', v'⟩
      unfold upsertAssoc
      by_cases h : (k' == k) = true
      · simp [h]
      · simp [h, ih]

/-- Single-pass direct slot compilation across ANY prototype chain depth produces the
    exact same slot-fun association table as 2-pass list accumulation + compilation. -/
theorem plainChainSlots_eq_assemble (compile : SlotSpecVal → Nat)
    (chain : List (List (SlotName × SlotSpecVal))) :
    assemblePlainChainDirect compile chain = assembleTwoPass compile chain := by
  unfold assemblePlainChainDirect assembleTwoPass
  have hInner :
      ∀ (acc : List (SlotName × List SlotSpecVal)) (slots : List (SlotName × SlotSpecVal)),
        (slots.foldl (fun m kv => upsertAssoc m kv.1 [kv.2]) acc).map
            (fun p => (p.1, compile (p.2.headD 0))) =
          slots.foldl (fun m kv => upsertAssoc m kv.1 (compile kv.2))
            (acc.map (fun p => (p.1, compile (p.2.headD 0)))) := by
    intro acc slots
    induction slots generalizing acc with
    | nil => rfl
    | cons kv rest ih =>
        simp only [List.foldl_cons]
        rw [ih]
        rw [upsertAssoc_map (fun specs => compile (specs.headD 0)) acc kv.1 [kv.2]]
        rfl
  suffices ∀ (acc : List (SlotName × List SlotSpecVal)),
      (chain.foldl (fun a ps => ps.foldl (fun m kv => upsertAssoc m kv.1 [kv.2]) a) acc).map
          (fun p => (p.1, compile (p.2.headD 0))) =
        chain.foldl (fun a ps => ps.foldl (fun m kv => upsertAssoc m kv.1 (compile kv.2)) a)
          (acc.map (fun p => (p.1, compile (p.2.headD 0)))) by
    exact (this []).symm
  induction chain with
  | nil => intro acc; rfl
  | cons ps rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, hInner]

/-- Revision-checked weak evidence lookup model for `OrthogonalProtocol.`,
    `SubjectiveGeneric.`, and `Specializer.` descriptors. -/
def lookupEvidence {D : Type} (observed : Bool) (typeRev curTypeRev objRev curObjRev : Nat)
    (cached live : D) : D :=
  if !observed && typeRev == curTypeRev && objRev == curObjRev then cached else live

theorem evidenceCache_hit_sound {D : Type}
    (observed : Bool) (typeRev curTypeRev objRev curObjRev : Nat) (cached live : D)
    (hAgree : typeRev = curTypeRev → objRev = curObjRev → cached = live) :
    lookupEvidence observed typeRev curTypeRev objRev curObjRev cached live = live := by
  unfold lookupEvidence
  cases observed <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and]
  · by_cases ht : typeRev = curTypeRev
    · by_cases ho : objRev = curObjRev
      · simp [ht, ho, hAgree ht ho]
      · have hb : (objRev == curObjRev) = false := beq_false_of_ne ho
        simp [ht, hb]
    · have hb : (typeRev == curTypeRev) = false := beq_false_of_ne ht
      simp [hb]
  · rfl

/-- Warm `protocol-call` identity preservation: when `disp.call` returns the unchanged
    multimethod handle, `updateProtocolEntry` returns the exact original protocol. -/
def updateProtocolEntries {MM : Type} [DecidableEq MM]
    (entries : List (String × MM)) (op : String) (nextMM : MM) : List (String × MM) :=
  match entries.find? (fun p => p.1 == op) with
  | some (_, curMM) =>
      if curMM == nextMM then entries
      else entries.map (fun p => if p.1 == op then (op, nextMM) else p)
  | none => entries

theorem protocolWarmCall_preserves_identity {MM : Type} [DecidableEq MM]
    (entries : List (String × MM)) (op : String) (curMM : MM)
    (hHit : entries.find? (fun p => p.1 == op) = some (op, curMM)) :
    updateProtocolEntries entries op curMM = entries := by
  simp [updateProtocolEntries, hHit]

end LeanPoo.Proof.Gerbil.RuntimeCacheAlignment
