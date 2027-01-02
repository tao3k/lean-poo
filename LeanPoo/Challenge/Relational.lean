/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Relational, Migration & Equivariance Refutation Primitives
  (`LeanPoo.Challenge.Relational`).

  Isolated domain-agnostic witness engines separated from `Contract.lean` to
  eliminate flat-namespace pollution:
  - Order-dependence / interleaving commutativity divergence
    (`InterleavingWitness`, `verifyInterleavingDivergence`,
     `searchInterleavingDivergence`);
  - Cross-version state-migration invariant breakage
    (`StateMigrationWitness`, `verifyMigrationBreakage`,
     `searchMigrationBreakage`);
  - Isomorphic-perturbation equivariance / anti-hardcoding refutation
    (`IsomorphicWitness`, `verifyIsomorphicBreakage`,
     `searchIsomorphicBreakage`).

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Contract

namespace LeanPoo.Challenge.Relational

open Lean (Json)

private theorem findSome?_some_rel {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (y : β), xs.findSome? f = some y → ∃ x ∈ xs, f x = some y
  | [], _, h => by simp [List.findSome?] at h
  | x :: xs, y, h => by
      simp only [List.findSome?] at h
      cases hx : f x with
      | some v =>
          rw [hx] at h; injection h with hEq; subst hEq
          exact ⟨x, List.mem_cons_self, hx⟩
      | none =>
          rw [hx] at h
          obtain ⟨x', hMem, hFx⟩ := findSome?_some_rel f xs y h
          exact ⟨x', List.mem_cons_of_mem _ hMem, hFx⟩

/-! ## 1. Order-Dependence (`interleaving-schedule`) Refutation -/

/-- Concrete witness exposing adversarial action-reordering divergence:
starting from `seed`, executing `(act1, act2)` vs `(act2, act1)` lands on
`(end12, end21)` violating `orderSafe end12 end21 = true`. -/
structure InterleavingWitness (S A : Type) where
  seed : S
  act1 : A
  act2 : A
  mid12 : S
  end12 : S
  mid21 : S
  end21 : S
  deriving DecidableEq, Repr

/-- Decidable kernel checker for an `InterleavingWitness`. -/
def verifyInterleavingDivergence {S A : Type}
    (stepCheck : S → A → S → Bool) (orderSafe : S → S → Bool)
    (w : InterleavingWitness S A) : Bool :=
  stepCheck w.seed w.act1 w.mid12 &&
  stepCheck w.mid12 w.act2 w.end12 &&
  stepCheck w.seed w.act2 w.mid21 &&
  stepCheck w.mid21 w.act1 w.end21 &&
  !orderSafe w.end12 w.end21

/-- **Kernel Soundness of Interleaving Divergence**: any witness passing
`verifyInterleavingDivergence` constructively disproves order-safety of
`stepRel` with respect to `orderSafe`. -/
theorem verifyInterleavingDivergence_disproves_commutativity {S A : Type}
    (stepRel : S → A → S → Prop) (stepCheck : S → A → S → Bool)
    (hSound : ∀ s a s', stepCheck s a s' = true → stepRel s a s')
    (orderSafe : S → S → Bool) (w : InterleavingWitness S A)
    (hOk : verifyInterleavingDivergence stepCheck orderSafe w = true) :
    ¬ (∀ s a1 a2 m1 e1 m2 e2,
        stepRel s a1 m1 → stepRel m1 a2 e1 →
        stepRel s a2 m2 → stepRel m2 a1 e2 →
        orderSafe e1 e2 = true) := by
  unfold verifyInterleavingDivergence at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
  rcases hOk with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hBad⟩
  intro hSafe
  have hGood := hSafe w.seed w.act1 w.act2 w.mid12 w.end12 w.mid21 w.end21
    (hSound _ _ _ h1) (hSound _ _ _ h2) (hSound _ _ _ h3) (hSound _ _ _ h4)
  rw [hGood] at hBad; cases hBad

private def firstNextForAction {S A : Type} [DecidableEq A]
    (stepFn : S → List (A × S)) (s : S) (a : A) : Option S :=
  (stepFn s).findSome? fun p => if p.1 == a then some p.2 else none

/-- Finite search over `(seeds × pairs)` returning the first verified
order-divergence witness. -/
def searchInterleavingDivergence {S A : Type} [DecidableEq S] [DecidableEq A]
    (stepFn : S → List (A × S)) (orderSafe : S → S → Bool)
    (seeds : List S) (pairs : List (A × A)) : Option (InterleavingWitness S A) :=
  let stepCheck : S → A → S → Bool := fun s a s' =>
    (stepFn s).any fun p => p.1 == a && p.2 == s'
  seeds.findSome? fun s =>
    pairs.findSome? fun ab =>
      match firstNextForAction stepFn s ab.1, firstNextForAction stepFn s ab.2 with
      | some m12, some m21 =>
          match firstNextForAction stepFn m12 ab.2, firstNextForAction stepFn m21 ab.1 with
          | some e12, some e21 =>
              let w : InterleavingWitness S A :=
                { seed := s, act1 := ab.1, act2 := ab.2,
                  mid12 := m12, end12 := e12, mid21 := m21, end21 := e21 }
              if verifyInterleavingDivergence stepCheck orderSafe w then some w else none
          | _, _ => none
      | _, _ => none

/-- **Soundness of `searchInterleavingDivergence`**: every discovered witness
satisfies `verifyInterleavingDivergence = true`. -/
theorem searchInterleavingDivergence_sound {S A : Type} [DecidableEq S] [DecidableEq A]
    (stepFn : S → List (A × S)) (orderSafe : S → S → Bool)
    (seeds : List S) (pairs : List (A × A)) (w : InterleavingWitness S A)
    (hFound : searchInterleavingDivergence stepFn orderSafe seeds pairs = some w) :
    verifyInterleavingDivergence
      (fun s a s' => (stepFn s).any fun p => p.1 == a && p.2 == s') orderSafe w = true := by
  unfold searchInterleavingDivergence at hFound
  obtain ⟨s, _, hs⟩ := findSome?_some_rel _ seeds w hFound
  obtain ⟨ab, _, hab⟩ := findSome?_some_rel _ pairs w hs
  dsimp only at hab
  cases h1 : firstNextForAction stepFn s ab.1 <;> rw [h1] at hab
  · cases hab
  · rename_i m12
    cases h2 : firstNextForAction stepFn s ab.2 <;> rw [h2] at hab
    · cases hab
    · rename_i m21
      dsimp only at hab
      cases h3 : firstNextForAction stepFn m12 ab.2 <;> rw [h3] at hab
      · cases hab
      · rename_i e12
        cases h4 : firstNextForAction stepFn m21 ab.1 <;> rw [h4] at hab
        · cases hab
        · dsimp only at hab
          split at hab
          · injection hab with hEq; subst hEq; assumption
          · cases hab

/-- Canonical `"leanpoo.interleaving.v1"` JSON payload for order-dependence flaws. -/
def InterleavingWitness.toJson {S A : Type}
    (encodeState : S → Json) (encodeAction : A → Json) (w : InterleavingWitness S A) : Json :=
  Json.mkObj
    [ ("schema", .str "leanpoo.interleaving.v1"),
      ("seed", encodeState w.seed),
      ("act1", encodeAction w.act1),
      ("act2", encodeAction w.act2),
      ("end12", encodeState w.end12),
      ("end21", encodeState w.end21),
      ("hint", .str "enforce canonical ordering, nonce/lock sequencing, or commutative batching") ]

/-- Type-erased interleaving-schedule probe carried by `Target.interleavingProbes`. -/
structure InterleavingProbe where
  label : String
  search : Option Json

def InterleavingProbe.ofForwardStep {S A : Type} [DecidableEq S] [DecidableEq A]
    (label : String) (stepFn : S → List (A × S)) (orderSafe : S → S → Bool)
    (seeds : List S) (pairs : List (A × A))
    (encodeState : S → Json) (encodeAction : A → Json) : InterleavingProbe :=
  { label := label
    search := (searchInterleavingDivergence stepFn orderSafe seeds pairs).map
      (·.toJson encodeState encodeAction) }

/-! ## 2. Cross-Version State-Migration (`state-migration`) Refutation -/

/-- Concrete witness exposing a cross-version state migration breakage:
`invOld oldState = true` yet `invNew (migrate oldState) = false`. -/
structure StateMigrationWitness (SO SN : Type) where
  oldState : SO
  newState : SN
  deriving DecidableEq, Repr

/-- Decidable kernel checker for a `StateMigrationWitness`. -/
def verifyMigrationBreakage {SO SN : Type} [DecidableEq SN]
    (invOld : SO → Bool) (migrate : SO → SN) (invNew : SN → Bool)
    (w : StateMigrationWitness SO SN) : Bool :=
  invOld w.oldState && (w.newState == migrate w.oldState) && !invNew w.newState

/-- **Kernel Soundness of State-Migration Breakage**: any witness passing
`verifyMigrationBreakage` constructively disproves invariant preservation across
state migration `migrate`. -/
theorem verifyMigrationBreakage_disproves_preservation {SO SN : Type} [DecidableEq SN]
    (invOld : SO → Bool) (migrate : SO → SN) (invNew : SN → Bool)
    (w : StateMigrationWitness SO SN)
    (hOk : verifyMigrationBreakage invOld migrate invNew w = true) :
    ¬ (∀ s, invOld s = true → invNew (migrate s) = true) := by
  unfold verifyMigrationBreakage at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hOk
  rcases hOk with ⟨⟨hOld, hMig⟩, hBad⟩
  intro hPres
  have hNew := hPres w.oldState hOld
  rw [hMig, hNew] at hBad; cases hBad

/-- Finite search over valid prior-schema states returning the first migration
breakage witness. -/
def searchMigrationBreakage {SO SN : Type} [DecidableEq SN]
    (invOld : SO → Bool) (migrate : SO → SN) (invNew : SN → Bool)
    (oldStates : List SO) : Option (StateMigrationWitness SO SN) :=
  oldStates.findSome? fun s =>
    let w : StateMigrationWitness SO SN := { oldState := s, newState := migrate s }
    if verifyMigrationBreakage invOld migrate invNew w then some w else none

theorem searchMigrationBreakage_sound {SO SN : Type} [DecidableEq SN]
    (invOld : SO → Bool) (migrate : SO → SN) (invNew : SN → Bool)
    (oldStates : List SO) (w : StateMigrationWitness SO SN)
    (hFound : searchMigrationBreakage invOld migrate invNew oldStates = some w) :
    verifyMigrationBreakage invOld migrate invNew w = true := by
  unfold searchMigrationBreakage at hFound
  obtain ⟨s, _, hs⟩ := findSome?_some_rel _ oldStates w hFound
  dsimp only at hs
  split at hs
  · injection hs with hEq; subst hEq; assumption
  · cases hs

/-- Canonical `"leanpoo.migration-breakage.v1"` JSON payload for state-migration flaws. -/
def StateMigrationWitness.toJson {SO SN : Type}
    (encodeOld : SO → Json) (encodeNew : SN → Json) (w : StateMigrationWitness SO SN) : Json :=
  Json.mkObj
    [ ("schema", .str "leanpoo.migration-breakage.v1"),
      ("oldState", encodeOld w.oldState),
      ("newState", encodeNew w.newState),
      ("hint", .str "repair migration projection or enforce pre-migration invariant gate") ]

/-- Type-erased state-migration probe carried by `Target.migrationProbes`. -/
structure StateMigrationProbe where
  label : String
  search : Option Json

def StateMigrationProbe.ofMigration {SO SN : Type} [DecidableEq SN]
    (label : String) (invOld : SO → Bool) (migrate : SO → SN) (invNew : SN → Bool)
    (oldStates : List SO) (encodeOld : SO → Json) (encodeNew : SN → Json) : StateMigrationProbe :=
  { label := label
    search := (searchMigrationBreakage invOld migrate invNew oldStates).map
      (·.toJson encodeOld encodeNew) }

/-! ## 3. Isomorphic-Perturbation (`isomorphic-perturbation`) Equivariance Refutation -/

/-- Concrete counterexample witness exposing an isomorphic-perturbation
breakage (hardcoding, reward-hacking shortcut, representation-dependent spec
drift, or silent-fork defensive fallback). -/
structure IsomorphicWitness (I O : Type) where
  input : I
  perturbedInput : I
  baseOut : O
  perturbedOut : O
  deriving DecidableEq, Repr

/-- Decidable kernel checker for an `IsomorphicWitness`. -/
def verifyIsomorphicBreakage {I O : Type} [DecidableEq I] [DecidableEq O]
    (valid : I → Bool) (impl : I → O)
    (isoIn : I → I) (isoOut : O → O) (outEq : O → O → Bool)
    (w : IsomorphicWitness I O) : Bool :=
  valid w.input &&
  (w.perturbedInput == isoIn w.input) &&
  (w.baseOut == impl w.input) &&
  (w.perturbedOut == impl w.perturbedInput) &&
  !outEq w.perturbedOut (isoOut w.baseOut)

/-- **Kernel Soundness of Isomorphic-Perturbation Refutation**: any witness
passing `verifyIsomorphicBreakage` constructively disproves semantic
equivariance `∀ x, valid x = true → outEq (impl (isoIn x)) (isoOut (impl x)) = true`. -/
theorem verifyIsomorphicBreakage_disproves_equivariance {I O : Type}
    [DecidableEq I] [DecidableEq O]
    (valid : I → Bool) (impl : I → O)
    (isoIn : I → I) (isoOut : O → O) (outEq : O → O → Bool)
    (w : IsomorphicWitness I O)
    (hOk : verifyIsomorphicBreakage valid impl isoIn isoOut outEq w = true) :
    ¬ (∀ x, valid x = true → outEq (impl (isoIn x)) (isoOut (impl x)) = true) := by
  unfold verifyIsomorphicBreakage at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hOk
  rcases hOk with ⟨⟨⟨⟨hVal, hIn⟩, hBase⟩, hPert⟩, hBad⟩
  intro hEqv
  have hGood := hEqv w.input hVal
  rw [hPert, hIn, hBase, hGood] at hBad
  cases hBad

/-- Finite search over valid inputs returning the first isomorphic-perturbation
breakage witness. -/
def searchIsomorphicBreakage {I O : Type} [DecidableEq I] [DecidableEq O]
    (valid : I → Bool) (impl : I → O)
    (isoIn : I → I) (isoOut : O → O) (outEq : O → O → Bool)
    (inputs : List I) : Option (IsomorphicWitness I O) :=
  inputs.findSome? fun x =>
    let px := isoIn x
    let w : IsomorphicWitness I O :=
      { input := x, perturbedInput := px, baseOut := impl x, perturbedOut := impl px }
    if verifyIsomorphicBreakage valid impl isoIn isoOut outEq w then some w else none

theorem searchIsomorphicBreakage_sound {I O : Type} [DecidableEq I] [DecidableEq O]
    (valid : I → Bool) (impl : I → O)
    (isoIn : I → I) (isoOut : O → O) (outEq : O → O → Bool)
    (inputs : List I) (w : IsomorphicWitness I O)
    (hFound : searchIsomorphicBreakage valid impl isoIn isoOut outEq inputs = some w) :
    verifyIsomorphicBreakage valid impl isoIn isoOut outEq w = true := by
  unfold searchIsomorphicBreakage at hFound
  obtain ⟨x, _, hx⟩ := findSome?_some_rel _ inputs w hFound
  dsimp only at hx
  split at hx
  · injection hx with hEq; subst hEq; assumption
  · cases hx

/-- Canonical `"leanpoo.isomorphic-perturbation.v1"` JSON payload for
equivariance, hardcoding, and silent-fork breakages. -/
def IsomorphicWitness.toJson {I O : Type}
    (encodeIn : I → Json) (encodeOut : O → Json) (w : IsomorphicWitness I O) : Json :=
  Json.mkObj
    [ ("schema", .str "leanpoo.isomorphic-perturbation.v1"),
      ("input", encodeIn w.input),
      ("perturbedInput", encodeIn w.perturbedInput),
      ("baseOut", encodeOut w.baseOut),
      ("perturbedOut", encodeOut w.perturbedOut),
      ("hint", .str "remove hardcoded constants, silent-fork fallbacks, or representation-dependent spec branches") ]

/-- Type-erased isomorphic-perturbation probe carried by `Target.isomorphicProbes`. -/
structure IsomorphicProbe where
  label : String
  search : Option Json

def IsomorphicProbe.ofEquivariance {I O : Type} [DecidableEq I] [DecidableEq O]
    (label : String) (valid : I → Bool) (impl : I → O)
    (isoIn : I → I) (isoOut : O → O) (outEq : O → O → Bool)
    (inputs : List I) (encodeIn : I → Json) (encodeOut : O → Json) : IsomorphicProbe :=
  { label := label
    search := (searchIsomorphicBreakage valid impl isoIn isoOut outEq inputs).map
      (·.toJson encodeIn encodeOut) }

end LeanPoo.Challenge.Relational
