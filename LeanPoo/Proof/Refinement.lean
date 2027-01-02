import LeanPoo.Proof.Protocol

/-!
Forward simulation (refinement) homomorphisms between concrete state machines
and abstract `LeanPoo.Proof.Protocol` specifications.

Every concrete authorized step either stutters under the state projection or
simulates an authorized abstract step. Refinements transport abstract invariants
to concrete traces, compose transitively, and lift across independent products.
-/

namespace LeanPoo.Proof

open LeanPoo.Functional.Transformation

/-- Forward simulation from a concrete transition system `(cAuth, cTrans)` to an
abstract `Protocol AS AE`. -/
structure ProtocolRefinement
    {CS CE AS AE : Type}
    (cAuth : CS → CE → Prop)
    (cTrans : CS → CE → CS → Prop)
    (abs : Protocol AS AE) where
  project : CS → AS
  sim : ∀ s e s',
    abs.inv (project s) → cAuth s e → cTrans s e s' →
    project s' = project s ∨
      ∃ ae, abs.authorized (project s) ae ∧ abs.transition (project s) ae (project s')

namespace ProtocolRefinement

/-- Pull back an abstract `Protocol` along a `ProtocolRefinement` to obtain a
concrete `Protocol CS CE` whose invariant is `abs.inv ∘ project`. -/
@[instance_reducible] def toProtocol
    {CS CE AS AE : Type}
    {cAuth : CS → CE → Prop} {cTrans : CS → CE → CS → Prop}
    {abs : Protocol AS AE}
    (R : ProtocolRefinement cAuth cTrans abs) : Protocol CS CE where
  inv := fun s => abs.inv (R.project s)
  authorized := cAuth
  transition := cTrans
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases R.sim s e s' hInv hAuth hTr with hStut | ⟨ae, hA, hT⟩
    · rw [hStut]; exact hInv
    · exact abs.step_sound _ _ _ hInv hA hT

/-- Every concrete system refining `abs` automatically preserves `abs.inv ∘ project`
across arbitrary finite `AuthorizedTrace`s. -/
theorem trace_sound
    {CS CE AS AE : Type}
    {cAuth : CS → CE → Prop} {cTrans : CS → CE → CS → Prop}
    {abs : Protocol AS AE}
    (R : ProtocolRefinement cAuth cTrans abs)
    {s0 s1 : CS} {tr : List CE}
    (hInit : abs.inv (R.project s0))
    (hTr : AuthorizedTrace R.toProtocol.toEffectSystem s0 tr s1) :
    abs.inv (R.project s1) :=
  R.toProtocol.trace_sound hInit hTr

/-- Identity refinement of any `Protocol`. -/
def id {S E : Type} (P : Protocol S E) :
    ProtocolRefinement P.authorized P.transition P where
  project := _root_.id
  sim := fun _ e _ _ hAuth hTr => Or.inr ⟨e, hAuth, hTr⟩

/-- Transitive composition of two protocol refinements `C → M → A`. -/
def compose
    {S1 E1 S2 E2 S3 E3 : Type}
    {a1 : S1 → E1 → Prop} {t1 : S1 → E1 → S1 → Prop}
    {a2 : S2 → E2 → Prop} {t2 : S2 → E2 → S2 → Prop}
    {abs : Protocol S3 E3}
    (R2 : ProtocolRefinement a2 t2 abs)
    (R1 : ProtocolRefinement a1 t1 R2.toProtocol) :
    ProtocolRefinement a1 t1 abs where
  project := fun s => R2.project (R1.project s)
  sim := by
    intro s e s' hInv hAuth hTr
    rcases R1.sim s e s' hInv hAuth hTr with hStut1 | ⟨e2, hA2, hT2⟩
    · left; exact congrArg R2.project hStut1
    · exact R2.sim (R1.project s) e2 (R1.project s') hInv hA2 hT2

/-- Tightening concrete authorization with an extra guard preserves refinement. -/
def withGuard
    {CS CE AS AE : Type}
    {cAuth : CS → CE → Prop} {cTrans : CS → CE → CS → Prop}
    {abs : Protocol AS AE}
    (R : ProtocolRefinement cAuth cTrans abs)
    (extraGuard : CS → CE → Prop) :
    ProtocolRefinement (fun s e => cAuth s e ∧ extraGuard s e) cTrans abs where
  project := R.project
  sim := fun s e s' hInv hAuth hTr => R.sim s e s' hInv hAuth.1 hTr

/-- Product of two independent refinements over disjoint concrete and abstract
subsystems, yielding a refinement of `abs1.product abs2`. -/
def product
    {CS1 CE1 AS1 AE1 CS2 CE2 AS2 AE2 : Type}
    {cAuth1 : CS1 → CE1 → Prop} {cTrans1 : CS1 → CE1 → CS1 → Prop}
    {cAuth2 : CS2 → CE2 → Prop} {cTrans2 : CS2 → CE2 → CS2 → Prop}
    {abs1 : Protocol AS1 AE1} {abs2 : Protocol AS2 AE2}
    (R1 : ProtocolRefinement cAuth1 cTrans1 abs1)
    (R2 : ProtocolRefinement cAuth2 cTrans2 abs2) :
    ProtocolRefinement
      (fun (s : CS1 × CS2) (e : CE1 ⊕ CE2) =>
        match e with
        | .inl e1 => cAuth1 s.1 e1
        | .inr e2 => cAuth2 s.2 e2)
      (fun (s : CS1 × CS2) (e : CE1 ⊕ CE2) (s' : CS1 × CS2) =>
        match e with
        | .inl e1 => cTrans1 s.1 e1 s'.1 ∧ s'.2 = s.2
        | .inr e2 => cTrans2 s.2 e2 s'.2 ∧ s'.1 = s.1)
      (abs1.product abs2) where
  project := fun s => (R1.project s.1, R2.project s.2)
  sim := by
    intro s e s' hInv hAuth hTr
    cases e with
    | inl e1 =>
        rcases R1.sim s.1 e1 s'.1 hInv.1 hAuth hTr.1 with hStut | ⟨ae1, hA1, hT1⟩
        · left
          exact Prod.ext hStut (congrArg R2.project hTr.2)
        · right
          refine ⟨.inl ae1, hA1, hT1, congrArg R2.project hTr.2⟩
    | inr e2 =>
        rcases R2.sim s.2 e2 s'.2 hInv.2 hAuth hTr.1 with hStut | ⟨ae2, hA2, hT2⟩
        · left
          exact Prod.ext (congrArg R1.project hTr.2) hStut
        · right
          refine ⟨.inr ae2, hA2, hT2, congrArg R1.project hTr.2⟩

/-- Pulling back a product of refinements preserves both projected abstract
invariants across arbitrary interleaved concrete traces. -/
theorem product_trace_sound
    {CS1 CE1 AS1 AE1 CS2 CE2 AS2 AE2 : Type}
    {cAuth1 : CS1 → CE1 → Prop} {cTrans1 : CS1 → CE1 → CS1 → Prop}
    {cAuth2 : CS2 → CE2 → Prop} {cTrans2 : CS2 → CE2 → CS2 → Prop}
    {abs1 : Protocol AS1 AE1} {abs2 : Protocol AS2 AE2}
    (R1 : ProtocolRefinement cAuth1 cTrans1 abs1)
    (R2 : ProtocolRefinement cAuth2 cTrans2 abs2)
    {s0 s1 : CS1 × CS2} {tr : List (CE1 ⊕ CE2)}
    (hInit : abs1.inv (R1.project s0.1) ∧ abs2.inv (R2.project s0.2))
    (hTr : AuthorizedTrace (R1.product R2).toProtocol.toEffectSystem s0 tr s1) :
    abs1.inv (R1.project s1.1) ∧ abs2.inv (R2.project s1.2) :=
  (R1.product R2).trace_sound hInit hTr

end ProtocolRefinement

end LeanPoo.Proof
