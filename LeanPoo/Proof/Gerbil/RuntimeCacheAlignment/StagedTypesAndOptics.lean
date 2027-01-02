-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

namespace LeanPoo.Proof.Gerbil.RuntimeCacheAlignment

/-!
## 12. Staged `Record.` / `StructRecord.`, `defrecord` contract projection & `struct-copy` lenses

Models the Class-style / Typeclass-style staged record architecture in `gerbil-poo`:
- `types/nominal.ss` & `types/record.ss` (`StructRecord.` `.object<-`/`.<-object`
  bidirectional isomorphism, zero-copy `.validate`, `struct-copy` `.field-lens`,
  `record-update`, and sound `poo-type->gerbil-type-syntax` static carrier projection);
- `types/record.ss` & `types/relation.ss` (`Record.` / `StructRecord.`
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

/-- Projection matching `poo-type->gerbil-type-syntax` in `types/nominal.ss`. -/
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

/-!
## 13. Staged `StructSum`, `Prism` laws, LTUO Ch. 9 `SkewLens`, and exhaustive `match-sum`

Models the staged algebraic sum / optics layer in `gerbil-poo`:
- `types/sum.ss` (`Sum.`, `StructSum.`, `defsum`, `defsum-template`, `defsum-instance`,
  `match-sum`, `.variant-prism`, `.row-syntax`),
- `types/optics.ss` (`Prism.`, `SkewLens.`, `field-lens*`, `focus-extension`),
- `types/interfaces.ss` (`PooPrism`, `PooObject-iter`, `in-object`),
- `types/relation.ss` (`sum-subtype?`).
-/

/-- Staged tagged-variant value mirroring compiled `StructSum` variants and open POO `Sum` objects. -/
structure TaggedSumVal (Tag Payload : Type) where
  tag : Tag
  payload : Payload
  deriving DecidableEq, Repr

/-- Project a staged `StructSum` variant into an open POO `Sum` object `{tag, value}`. -/
def structSumToObject {Tag K V : Type}
    (schema : Tag → Option (List K))
    (v : TaggedSumVal Tag (List V)) : Option (TaggedSumVal Tag (List (K × V))) :=
  match schema v.tag with
  | some keys => some ⟨v.tag, structToObject keys v.payload⟩
  | none => none

/-- Reconstruct a staged `StructSum` variant from an open POO `Sum` object `{tag, value}`. -/
def objectToStructSum {Tag K V : Type} [DecidableEq K]
    (schema : Tag → Option (List K))
    (o : TaggedSumVal Tag (List (K × V))) : Option (TaggedSumVal Tag (List V)) :=
  match schema o.tag with
  | some keys => (objectToStruct keys o.payload).map (fun vals => ⟨o.tag, vals⟩)
  | none => none

/-- Bidirectional `StructSum.` `.object<-` / `.<-object` isomorphism: round-trips
exactly for every declared variant whose `StructRecord.` fields have distinct names. -/
theorem structSum_object_roundtrip {Tag K V : Type} [DecidableEq K]
    (schema : Tag → Option (List K)) (keys : List K)
    (v : TaggedSumVal Tag (List V))
    (hSchema : schema v.tag = some keys)
    (hNodup : keys.Nodup) (hLen : keys.length = v.payload.length) :
    (structSumToObject schema v).bind (objectToStructSum schema) = some v := by
  simp [structSumToObject, objectToStructSum, hSchema,
        structRecord_object_roundtrip keys v.payload hNodup hLen]

/-- Staged `StructSum.` validation delegates to the matched variant's `StructRecord.` validator. -/
def validateStructSum {Tag V : Type}
    (schema : Tag → Option (List (V → V)))
    (v : TaggedSumVal Tag (List V)) : Option (TaggedSumVal Tag (List V)) :=
  match schema v.tag with
  | some validators => some ⟨v.tag, validateStructFields validators v.payload⟩
  | none => none

/-- Zero-copy validation soundness on `StructSum.`: valid variants are preserved identically. -/
theorem structSum_validate_preserves_valid {Tag V : Type}
    (schema : Tag → Option (List (V → V)))
    (validators : List (V → V))
    (v : TaggedSumVal Tag (List V))
    (hSchema : schema v.tag = some validators)
    (hLen : validators.length = v.payload.length)
    (hId : ∀ p ∈ validators.zip v.payload, p.1 p.2 = p.2) :
    validateStructSum schema v = some v := by
  simp [validateStructSum, hSchema,
        structRecord_validate_preserves_valid validators v.payload hLen hId]

/-- First-class `Prism` optic using `Option` (`Some` / `none`), matching `Prism.` and `PooPrism`. -/
structure LawfulPrism (S A : Type) where
  preview : S → Option A
  review : A → S

/-- Variant prism focusing tag `target` on a `TaggedSumVal`. -/
def variantPrism {Tag Payload : Type} [DecidableEq Tag] (target : Tag) :
    LawfulPrism (TaggedSumVal Tag Payload) Payload where
  preview s := if s.tag = target then some s.payload else none
  review a := ⟨target, a⟩

/-- Sequential composition of two prisms (`Prism.` `.compose` / `PooPrism-compose-prism`). -/
def composePrism {S A B : Type} (p1 : LawfulPrism S A) (p2 : LawfulPrism A B) :
    LawfulPrism S B where
  preview s := (p1.preview s).bind p2.preview
  review b := p1.review (p2.review b)

/-- Prism Law 1 (Preview-Review): reviewing and previewing recovers `some a` even when `a = false`. -/
theorem variantPrism_review_preview {Tag Payload : Type} [DecidableEq Tag]
    (target : Tag) (a : Payload) :
    (variantPrism target).preview ((variantPrism target).review a) = some a := by
  simp [variantPrism]

/-- Prism Law 2 (Review-Preview): any matched state reconstructs identically under `review`. -/
theorem variantPrism_preview_review {Tag Payload : Type} [DecidableEq Tag]
    (target : Tag) (s : TaggedSumVal Tag Payload) (a : Payload)
    (hHit : (variantPrism target).preview s = some a) :
    (variantPrism target).review a = s := by
  simp only [variantPrism] at hHit ⊢
  split at hHit
  · rename_i hTag
    injection hHit with hVal
    cases s
    simp_all
  · cases hHit

/-- Prism composition preserves the Preview-Review law. -/
theorem prism_compose_review_preview {S A B : Type}
    (p1 : LawfulPrism S A) (p2 : LawfulPrism A B)
    (h1 : ∀ a, p1.preview (p1.review a) = some a)
    (h2 : ∀ b, p2.preview (p2.review b) = some b)
    (b : B) :
    (composePrism p1 p2).preview ((composePrism p1 p2).review b) = some b := by
  simp [composePrism, h1, h2]

/-- Prism composition preserves the Review-Preview law. -/
theorem prism_compose_preview_review {S A B : Type}
    (p1 : LawfulPrism S A) (p2 : LawfulPrism A B)
    (h1 : ∀ s a, p1.preview s = some a → p1.review a = s)
    (h2 : ∀ a b, p2.preview a = some b → p2.review b = a)
    (s : S) (b : B)
    (hHit : (composePrism p1 p2).preview s = some b) :
    (composePrism p1 p2).review b = s := by
  simp only [composePrism] at hHit ⊢
  cases hP1 : p1.preview s with
  | none => simp [hP1] at hHit
  | some a =>
    simp [hP1] at hHit
    rw [h2 a b hHit, h1 s a hP1]

/-- LTUO Ch. 9 `SkewLens` model: `{ view : S → R ; update : (I → P) → J → Q }`. -/
structure SkewLensModel (I R P J S Q : Type) where
  view : S → R
  update : (I → P) → J → Q

def idSkewLens (I R P : Type) : SkewLensModel I R P I R P where
  view := id
  update := id

def composeSkewLens {I R P J S Q K T U : Type}
    (outer : SkewLensModel J S Q K T U)
    (inner : SkewLensModel I R P J S Q) :
    SkewLensModel I R P K T U where
  view s := inner.view (outer.view s)
  update f := outer.update (inner.update f)

/-- `SkewLens` composition is associative (category associativity law). -/
theorem skewLens_compose_assoc
    {I R P J S Q K T U L V W : Type}
    (l1 : SkewLensModel K T U L V W)
    (l2 : SkewLensModel J S Q K T U)
    (l3 : SkewLensModel I R P J S Q) :
    composeSkewLens (composeSkewLens l1 l2) l3 =
    composeSkewLens l1 (composeSkewLens l2 l3) := rfl

/-- `idSkewLens` is a left and right identity for `composeSkewLens`. -/
theorem skewLens_compose_id {I R P J S Q : Type}
    (l : SkewLensModel I R P J S Q) :
    composeSkewLens (idSkewLens J S Q) l = l ∧
    composeSkewLens l (idSkewLens I R P) = l := ⟨rfl, rfl⟩

/-- Compile-time exhaustiveness predicate mirroring `match-sum`. -/
def checkMatchSumExhaustive {Tag : Type} [DecidableEq Tag]
    (declared covered : List Tag) (hasWildcard : Bool) : Bool :=
  hasWildcard || declared.all (fun t => covered.contains t)

/-- Whenever `match-sum` accepts a match without a wildcard, every declared variant is covered. -/
theorem matchSum_exhaustive_covers_all {Tag : Type} [DecidableEq Tag]
    (declared covered : List Tag)
    (hOk : checkMatchSumExhaustive declared covered false = true) :
    ∀ t ∈ declared, t ∈ covered := by
  intro t hMem
  simp [checkMatchSumExhaustive, List.all_eq_true] at hOk
  exact hOk t hMem

/-- Projected finite `Sum` row syntax mirroring `StructSum.` `.row-syntax`. -/
structure SumVariantRowSpec (Tag K T : Type) where
  tag : Tag
  fields : List (RowFieldSpec K T)
  sealed : Bool
  deriving DecidableEq, Repr

def projectSumRow {Tag K T : Type} (specs : List (SumVariantRowSpec Tag K T)) :
    List (Tag × ProjectedRow K T) :=
  specs.map (fun s => (s.tag, projectRecordRow s.fields s.sealed))

/-- `StructSum.` `.row-syntax` preserves variant count and exact wire-order tag skeleton. -/
theorem sumRowProjection_preserves_variants {Tag K T : Type}
    (specs : List (SumVariantRowSpec Tag K T)) :
    (projectSumRow specs).length = specs.length ∧
    (projectSumRow specs).map Prod.fst = specs.map SumVariantRowSpec.tag := by
  simp [projectSumRow, Function.comp_def]


end LeanPoo.Proof.Gerbil.RuntimeCacheAlignment
