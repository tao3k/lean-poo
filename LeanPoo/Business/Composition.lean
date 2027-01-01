import LeanPoo.Business.Metatheory

/-!
  Compositional Product Algebra & Effect Commutativity (`LeanPoo.Business.Composition`).

  Provides domain-general algebraic composition and reduction laws over
  `BusinessSpec State Effect` strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, zero SMT in the TCB):

  1. **Functorial Parallel Product (`BusinessSpec.product`)**:
     Lifts `LeanPoo.Proof.Protocol.product` onto `BusinessSpec`, automatically
     preserving joint invariants (`product_trace_sound`), providing free
     bilateral `SliceNonInterference` (`product_nonInterference_left`,
     `product_nonInterference_right`), projecting interleaved traces back to
     component traces (`product_trace_project_left`,
     `product_trace_project_right`), and commuting with `BusinessRefines`
     (`BusinessRefines.product`).
  2. **Effect Commutativity & Trace Reduction (`ObservationalCommutes`,
     `StateCommutes`, `DiamondCommutes`)**:
     Formalizes pairwise observational commutativity and Lipton-style mover
     diamonds, proving O(1) transfer under `BusinessRefines`, free commutativity
     between disjoint product components, and adjacent trace-swap invariance
     (`diamondCommutes_trace_swap`).
-/

namespace LeanPoo.Business

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Business.Metatheory

/-! ## 1. Auxiliary Trace-Splitting & Projection Helpers -/

/-- Split an `AuthorizedTrace` over a concatenated effect list `pre ++ post`
at its intermediate state. -/
theorem authorized_trace_split {S : EffectSystem} :
    ∀ {a c : S.State} {pre post : List S.Effect},
      AuthorizedTrace S a (pre ++ post) c →
      ∃ b, AuthorizedTrace S a pre b ∧ AuthorizedTrace S b post c
  | a, _, [], _, hTr => ⟨a, AuthorizedTrace.nil a, hTr⟩
  | _, _, _ :: _, _, .step hAuth hTrans hRest => by
      rcases authorized_trace_split hRest with ⟨b, hPre, hPost⟩
      exact ⟨b, AuthorizedTrace.step hAuth hTrans hPre, hPost⟩

/-- Extract all left-component effects from an interleaved sum trace. -/
def filterLeftEffects {E1 E2 : Type} : List (E1 ⊕ E2) → List E1
  | [] => []
  | .inl e1 :: rest => e1 :: filterLeftEffects rest
  | .inr _ :: rest => filterLeftEffects rest

/-- Extract all right-component effects from an interleaved sum trace. -/
def filterRightEffects {E1 E2 : Type} : List (E1 ⊕ E2) → List E2
  | [] => []
  | .inl _ :: rest => filterRightEffects rest
  | .inr e2 :: rest => e2 :: filterRightEffects rest

/-! ## 2. Functorial Parallel Product (`BusinessSpec.product`) -/

/-- Independent parallel product of two `BusinessSpec`s over disjoint state
spaces `S1 × S2` and interleaved effects `E1 ⊕ E2`, lifting
`LeanPoo.Proof.Protocol.product` with lifted threats and combined
Assume-Guarantee declarations. -/
@[instance_reducible] def BusinessSpec.product {S1 E1 S2 E2 : Type}
    (spec1 : BusinessSpec S1 E1) (spec2 : BusinessSpec S2 E2) :
    BusinessSpec (S1 × S2) (E1 ⊕ E2) where
  name := s!"{spec1.name}*{spec2.name}"
  protocol := spec1.protocol.product spec2.protocol
  threats :=
    (spec1.threats.map fun t => { t with isAttack := fun s => t.isAttack s.1 }) ++
    (spec2.threats.map fun t => { t with isAttack := fun s => t.isAttack s.2 })
  assumptions := spec1.assumptions ++ spec2.assumptions
  guarantees := spec1.guarantees ++ spec2.guarantees

/-- Threat evaluation on a product decomposes into disjunction of component
threat evaluations. -/
theorem BusinessSpec.product_anyThreatActive {S1 E1 S2 E2 : Type}
    (spec1 : BusinessSpec S1 E1) (spec2 : BusinessSpec S2 E2)
    (s : S1 × S2) :
    (spec1.product spec2).anyThreatActive s =
      (spec1.anyThreatActive s.1 || spec2.anyThreatActive s.2) := by
  unfold BusinessSpec.anyThreatActive BusinessSpec.product
  simp [List.any_append, List.any_map]
  rfl

/-- Arbitrary interleaved authorized traces of `spec1.product spec2` preserve
both component invariants simultaneously. -/
theorem BusinessSpec.product_trace_sound {S1 E1 S2 E2 : Type}
    (spec1 : BusinessSpec S1 E1) (spec2 : BusinessSpec S2 E2)
    {s0 s1 : S1 × S2} {tr : List (E1 ⊕ E2)}
    (hInit : spec1.protocol.inv s0.1 ∧ spec2.protocol.inv s0.2)
    (hTr : AuthorizedTrace (spec1.product spec2).protocol.toEffectSystem s0 tr s1) :
    spec1.protocol.inv s1.1 ∧ spec2.protocol.inv s1.2 :=
  spec1.protocol.product_trace_sound spec2.protocol hInit hTr

/-- **Free Left-Component Non-Interference**: right-component effects
(`Sum.inr _`) never modify the left component's state across arbitrary traces. -/
theorem BusinessSpec.product_nonInterference_left {S1 E1 S2 E2 : Type}
    (spec1 : BusinessSpec S1 E1) (spec2 : BusinessSpec S2 E2) :
    SliceNonInterference (spec1.product spec2) Prod.fst
      (fun e => match e with | .inr _ => True | .inl _ => False) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | step _ hTrans _ ih =>
      rename_i a e b c rest
      have hE := hDisj e (List.mem_cons_self ..)
      cases e with
      | inl _ => exact False.elim hE
      | inr _ =>
          have hRest := ih (fun e' he' => hDisj e' (List.mem_cons_of_mem _ he'))
          exact hRest.trans hTrans.2

/-- **Free Right-Component Non-Interference**: left-component effects
(`Sum.inl _`) never modify the right component's state across arbitrary traces. -/
theorem BusinessSpec.product_nonInterference_right {S1 E1 S2 E2 : Type}
    (spec1 : BusinessSpec S1 E1) (spec2 : BusinessSpec S2 E2) :
    SliceNonInterference (spec1.product spec2) Prod.snd
      (fun e => match e with | .inl _ => True | .inr _ => False) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | step _ hTrans _ ih =>
      rename_i a e b c rest
      have hE := hDisj e (List.mem_cons_self ..)
      cases e with
      | inr _ => exact False.elim hE
      | inl _ =>
          have hRest := ih (fun e' he' => hDisj e' (List.mem_cons_of_mem _ he'))
          exact hRest.trans hTrans.2

/-- **Left Trace Projection**: every authorized interleaved trace of
`spec1.product spec2` projects to a valid `AuthorizedTrace` of `spec1`. -/
theorem BusinessSpec.product_trace_project_left {S1 E1 S2 E2 : Type}
    (spec1 : BusinessSpec S1 E1) (spec2 : BusinessSpec S2 E2) :
    ∀ {s0 s1 : S1 × S2} {tr : List (E1 ⊕ E2)},
      AuthorizedTrace (spec1.product spec2).protocol.toEffectSystem s0 tr s1 →
      AuthorizedTrace spec1.protocol.toEffectSystem s0.1 (filterLeftEffects tr) s1.1
  | _, _, _, .nil s => AuthorizedTrace.nil (S := spec1.protocol.toEffectSystem) s.1
  | _, _, _, .step (effect := e) hAuth hTrans hRest => by
      cases e with
      | inl e1 =>
          exact AuthorizedTrace.step (S := spec1.protocol.toEffectSystem)
            hAuth hTrans.1 (product_trace_project_left spec1 spec2 hRest)
      | inr _ =>
          have hSub := product_trace_project_left spec1 spec2 hRest
          rw [hTrans.2] at hSub
          exact hSub

/-- **Right Trace Projection**: every authorized interleaved trace of
`spec1.product spec2` projects to a valid `AuthorizedTrace` of `spec2`. -/
theorem BusinessSpec.product_trace_project_right {S1 E1 S2 E2 : Type}
    (spec1 : BusinessSpec S1 E1) (spec2 : BusinessSpec S2 E2) :
    ∀ {s0 s1 : S1 × S2} {tr : List (E1 ⊕ E2)},
      AuthorizedTrace (spec1.product spec2).protocol.toEffectSystem s0 tr s1 →
      AuthorizedTrace spec2.protocol.toEffectSystem s0.2 (filterRightEffects tr) s1.2
  | _, _, _, .nil s => AuthorizedTrace.nil (S := spec2.protocol.toEffectSystem) s.2
  | _, _, _, .step (effect := e) hAuth hTrans hRest => by
      cases e with
      | inl _ =>
          have hSub := product_trace_project_right spec1 spec2 hRest
          rw [hTrans.2] at hSub
          exact hSub
      | inr e2 =>
          exact AuthorizedTrace.step (S := spec2.protocol.toEffectSystem)
            hAuth hTrans.1 (product_trace_project_right spec1 spec2 hRest)

/-- **Componentwise Refinement Functoriality**: refining two components
independently lifts automatically to a refinement of their parallel product
with zero whole-system re-proof. -/
theorem Metatheory.BusinessRefines.product {S1 E1 S2 E2 : Type}
    {c1 p1 : BusinessSpec S1 E1} {c2 p2 : BusinessSpec S2 E2}
    (h1 : BusinessRefines c1 p1) (h2 : BusinessRefines c2 p2) :
    BusinessRefines (c1.product c2) (p1.product p2) where
  inv_implies s h := ⟨h1.inv_implies s.1 h.1, h2.inv_implies s.2 h.2⟩
  auth_antitone s e h := by
    cases e with
    | inl e1 => exact h1.auth_antitone s.1 e1 h
    | inr e2 => exact h2.auth_antitone s.2 e2 h
  trans_antitone s e s' h := by
    cases e with
    | inl e1 => exact ⟨h1.trans_antitone s.1 e1 s'.1 h.1, h.2⟩
    | inr e2 => exact ⟨h2.trans_antitone s.2 e2 s'.2 h.1, h.2⟩
  threat_monotone s h := by
    rw [BusinessSpec.product_anyThreatActive] at h ⊢
    cases hOr : Bool.or_eq_true _ _ |>.mp h with
    | inl hL => simp [h1.threat_monotone s.1 hL]
    | inr hR => simp [h2.threat_monotone s.2 hR]

/-! ## 3. Effect Commutativity & Trace-Reduction Algebra -/

/-- **Observational Commutativity**: starting from any valid state `s`, whenever
both authorized two-step orderings `s -[e1]-> s1 -[e2]-> s12` and
`s -[e2]-> s2 -[e1]-> s21` exist, they produce the exact same observation
`obs s12 = obs s21`. -/
def ObservationalCommutes {State Effect Obs : Type}
    (spec : BusinessSpec State Effect)
    (obs : State → Obs) (e1 e2 : Effect) : Prop :=
  ∀ s s1 s2 s12 s21,
    spec.protocol.inv s →
    spec.protocol.authorized s e1 →
    spec.protocol.transition s e1 s1 →
    spec.protocol.authorized s1 e2 →
    spec.protocol.transition s1 e2 s12 →
    spec.protocol.authorized s e2 →
    spec.protocol.transition s e2 s2 →
    spec.protocol.authorized s2 e1 →
    spec.protocol.transition s2 e1 s21 →
    obs s12 = obs s21

/-- **Full-State Commutativity**: specialization of `ObservationalCommutes`
with `obs := id`. -/
abbrev StateCommutes {State Effect : Type}
    (spec : BusinessSpec State Effect) (e1 e2 : Effect) : Prop :=
  ObservationalCommutes spec id e1 e2

/-- **Mover Diamond Commutativity**: whenever an authorized sequence
`s -[e1]-> s1 -[e2]-> s12` starts from a valid state `s`, the swapped sequence
`s -[e2]-> s2 -[e1]-> s12` is also authorized and reaches the exact same state
`s12`. -/
def DiamondCommutes {State Effect : Type}
    (spec : BusinessSpec State Effect) (e1 e2 : Effect) : Prop :=
  ∀ s s1 s12,
    spec.protocol.inv s →
    spec.protocol.authorized s e1 →
    spec.protocol.transition s e1 s1 →
    spec.protocol.authorized s1 e2 →
    spec.protocol.transition s1 e2 s12 →
    spec.protocol.authorized s e2 ∧
      ∃ s2,
        spec.protocol.transition s e2 s2 ∧
        spec.protocol.authorized s2 e1 ∧
        spec.protocol.transition s2 e1 s12

/-- **O(1) Refinement Transfer of Observational Commutativity**: any
`ObservationalCommutes` law proved on `parent` transfers automatically to
every refined `child` prototype without re-proving any transitions. -/
theorem Metatheory.BusinessRefines.preserves_observationalCommutes {State Effect Obs : Type}
    {child parent : BusinessSpec State Effect}
    (hRef : BusinessRefines child parent)
    (obs : State → Obs) (e1 e2 : Effect)
    (hComm : ObservationalCommutes parent obs e1 e2) :
    ObservationalCommutes child obs e1 e2 := by
  intro s s1 s2 s12 s21 hInv hA1 hT1 hA2 hT2 hB1 hU1 hB2 hU2
  exact hComm s s1 s2 s12 s21
    (hRef.inv_implies s hInv)
    (hRef.auth_antitone s e1 hA1) (hRef.trans_antitone s e1 s1 hT1)
    (hRef.auth_antitone s1 e2 hA2) (hRef.trans_antitone s1 e2 s12 hT2)
    (hRef.auth_antitone s e2 hB1) (hRef.trans_antitone s e2 s2 hU1)
    (hRef.auth_antitone s2 e1 hB2) (hRef.trans_antitone s2 e1 s21 hU2)

/-- **Free Cross-Component Diamond Commutativity**: in a parallel product
`spec1.product spec2`, every left-component effect `.inl e1` and every
right-component effect `.inr e2` satisfy `DiamondCommutes`. -/
theorem BusinessSpec.product_disjoint_diamond {S1 E1 S2 E2 : Type}
    (spec1 : BusinessSpec S1 E1) (spec2 : BusinessSpec S2 E2)
    (e1 : E1) (e2 : E2) :
    DiamondCommutes (spec1.product spec2) (.inl e1) (.inr e2) := by
  intro s s1 s12 _ hA1 hT1 hA2 hT2
  rcases s with ⟨a, b⟩
  rcases s1 with ⟨a1, b1⟩
  rcases s12 with ⟨a12, b12⟩
  rcases hT1 with ⟨hStep1, hB1Eq⟩
  rcases hT2 with ⟨hStep2, hA12Eq⟩
  dsimp only at hB1Eq hA12Eq hA1 hA2 hStep1 hStep2
  subst hB1Eq
  subst hA12Eq
  exact ⟨hA2, ⟨(a, b12), ⟨hStep2, rfl⟩, hA1, ⟨hStep1, rfl⟩⟩⟩

/-- **Free Cross-Component Observational Commutativity (Deterministic Components)**:
when each component's transition relation is deterministic, disjoint product
effects satisfy `StateCommutes`. -/
theorem BusinessSpec.product_disjoint_commutes {S1 E1 S2 E2 : Type}
    (spec1 : BusinessSpec S1 E1) (spec2 : BusinessSpec S2 E2)
    (hDet1 : ∀ s e s' s'', spec1.protocol.transition s e s' →
      spec1.protocol.transition s e s'' → s' = s'')
    (hDet2 : ∀ s e s' s'', spec2.protocol.transition s e s' →
      spec2.protocol.transition s e s'' → s' = s'')
    (e1 : E1) (e2 : E2) :
    StateCommutes (spec1.product spec2) (.inl e1) (.inr e2) := by
  intro s s1 s2 s12 s21 _ _ hT1 _ hT2 _ hU1 _ hU2
  rcases s with ⟨a, b⟩
  rcases s1 with ⟨a1, b1⟩
  rcases s2 with ⟨a2, b2⟩
  rcases s12 with ⟨a12, b12⟩
  rcases s21 with ⟨a21, b21⟩
  rcases hT1 with ⟨hT1a, hT1b⟩
  rcases hT2 with ⟨hT2b, hT2a⟩
  rcases hU1 with ⟨hU1b, hU1a⟩
  rcases hU2 with ⟨hU2a, hU2b⟩
  dsimp only at hT1a hT1b hT2a hT2b hU1a hU1b hU2a hU2b
  have ha : a12 = a21 := by
    rw [hT2a]
    exact hDet1 a e1 a1 a21 hT1a (hU1a ▸ hU2a)
  have hb : b12 = b21 := by
    rw [hU2b]
    exact hDet2 b e2 b12 b2 (hT1b ▸ hT2b) hU1b
  exact Prod.ext ha hb

/-- **Trace-Level Adjacent Swap Invariance**: if `e1` and `e2` satisfy
`DiamondCommutes spec e1 e2`, then swapping adjacent `[e1, e2]` to `[e2, e1]`
anywhere inside an authorized trace `pre ++ [e1, e2] ++ post` starting from a
valid state yields a valid `AuthorizedTrace` ending in the exact same state. -/
theorem diamondCommutes_trace_swap {State Effect : Type}
    (spec : BusinessSpec State Effect)
    {e1 e2 : Effect}
    (hDiam : DiamondCommutes spec e1 e2)
    {s0 sFinal : State} {pre post : List Effect}
    (hInit : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 (pre ++ [e1, e2] ++ post) sFinal) :
    AuthorizedTrace spec.protocol.toEffectSystem s0 (pre ++ [e2, e1] ++ post) sFinal := by
  rw [List.append_assoc] at hTr ⊢
  rcases authorized_trace_split hTr with ⟨sMid, hPre, hTail⟩
  have hInvMid : spec.protocol.inv sMid := spec.trace_sound hInit hPre
  cases hTail with
  | step hA1 hT1 hTail1 =>
      cases hTail1 with
      | step hA2 hT2 hPost =>
          rcases hDiam sMid _ _ hInvMid hA1 hT1 hA2 hT2 with
            ⟨hSwapA2, s2, hSwapT2, hSwapA1, hSwapT1⟩
          exact authorized_trace_append hPre
            (AuthorizedTrace.step hSwapA2 hSwapT2
              (AuthorizedTrace.step hSwapA1 hSwapT1 hPost))

end LeanPoo.Business
