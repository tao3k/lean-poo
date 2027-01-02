import LeanPoo.Proof.Batch

/-!
Single-key obligations and zero-boilerplate certificate transport for finite
typed registries.

Patching one key (`Patch.set`) or a batch of keys (`Patch.setMany`) reuses every
untouched single-key obligation automatically through `LeanPoo.Proof.close`
without per-key case splits.
-/

namespace LeanPoo.Proof

universe u v

/-- Construct an `Obligation` depending exclusively on one typed key `k`.
Frame stability is discharged automatically once and for all. -/
def singleKeyObligation
    {Key : Type u} {Value : Key → Type v}
    (k : Key) (P : Value k → Prop) :
    Obligation Key Value where
  dependencies := [k]
  holds := fun st => P (st k)
  stable := by
    intro before after hSame hHold
    have hk : before k = after k := hSame k (by simp)
    rw [← hk]
    exact hHold

/-- Updating a distinct key `kPatch ≠ kObs` leaves any single-key obligation on
`kObs` strictly unaffected. -/
theorem single_key_unaffected
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (kObs kPatch : Key) (P : Value kObs → Prop) (v : Value kPatch)
    (hNe : kObs ≠ kPatch) :
    unaffected (singleKeyObligation kObs P) (Patch.set kPatch v) := by
  intro key hDep hTouched
  have hEq : key = kObs := by simpa [singleKeyObligation] using hDep
  have hEq2 : key = kPatch := by simpa [Patch.set] using hTouched
  exact hNe (hEq.symm.trans hEq2)

/-- Updating one key via `Patch.set` automatically transports every untouched
single-key obligation in a certified `ProofObject`. -/
theorem patch_reuses_untouched_obligation
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (obj : ProofObject Key Value)
    (cert : Certificate obj)
    (kObs kPatch : Key) (P : Value kObs → Prop) (v : Value kPatch)
    (hMem : singleKeyObligation kObs P ∈ obj.obligations)
    (hNe : kObs ≠ kPatch) :
    (singleKeyObligation kObs P).holds (append obj (Patch.set kPatch v)).state :=
  reuse obj (Patch.set kPatch v) cert (singleKeyObligation kObs P) hMem
    (single_key_unaffected kObs kPatch P v hNe)

/-- Build a uniform list of single-key obligations for any finite key registry. -/
def registryObligations
    {Key : Type u} {Value : Key → Type v}
    (keys : List Key) (invs : ∀ k, Value k → Prop) :
    List (Obligation Key Value) :=
  keys.map fun k => singleKeyObligation k (invs k)

/-- Universal certificate transport for any finite typed registry under a
single-key `Patch.set`: only the patched key requires fresh invariant evidence. -/
theorem registry_patch_preserves_certificate
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (cert : Certificate obj)
    (kPatch : Key) (nextVal : Value kPatch)
    (hNextInv : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) := by
  apply close obj (Patch.set kPatch nextVal) cert
  · intro obl hMem hAff
    rw [hObls, registryObligations, List.mem_map] at hMem
    rcases hMem with ⟨k, _, rfl⟩
    by_cases hEq : k = kPatch
    · subst hEq
      simpa [singleKeyObligation, append, Patch.set] using hNextInv
    · exact False.elim
        (hAff (single_key_unaffected (Value := Value) k kPatch (invs k) nextVal hEq))
  · intro obl hAdded
    simp [Patch.set] at hAdded

private theorem foldl_set_preserves_key_inv
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (invs : ∀ k, Value k → Prop)
    (updates : List (Sigma Value))
    (hValid : ∀ u ∈ updates, invs u.1 u.2) :
    ∀ (acc : Patch Key Value) (st : State Key Value) (k : Key),
      invs k (acc.apply st k) →
      invs k (((updates.map fun u => Patch.set u.1 u.2).foldl Patch.then acc).apply st k) := by
  induction updates with
  | nil =>
      intro acc st k hAcc
      exact hAcc
  | cons head tail ih =>
      intro acc st k hAcc
      simp only [List.map_cons, List.foldl_cons]
      have hHeadValid : invs head.1 head.2 := hValid head (by simp)
      have hTailValid : ∀ u ∈ tail, invs u.1 u.2 := fun u hu => hValid u (by simp [hu])
      apply ih hTailValid (acc.then (Patch.set head.1 head.2)) st k
      simp only [Patch.then, Patch.set]
      by_cases hEq : k = head.1
      · subst hEq
        simpa using hHeadValid
      · simpa [hEq] using hAcc

private theorem setMany_preserves_key_inv
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (invs : ∀ k, Value k → Prop)
    (updates : List (Sigma Value))
    (hValid : ∀ u ∈ updates, invs u.1 u.2)
    (st : State Key Value) (k : Key) (hInv : invs k (st k)) :
    invs k ((Patch.setMany updates).apply st k) :=
  foldl_set_preserves_key_inv invs updates hValid Patch.empty st k hInv

/-- Universal certificate transport for any finite typed registry under an
ordered multi-key batch `Patch.setMany`: every untouched key is reused via
`LeanPoo.Proof.close` and every updated key only needs evidence for its new value. -/
theorem registry_batch_preserves_certificate
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (cert : Certificate obj)
    (updates : List (Sigma Value))
    (hUpdatesValid : ∀ u ∈ updates, invs u.1 u.2) :
    Certificate (append obj (Patch.setMany updates)) := by
  apply close obj (Patch.setMany updates) cert
  · intro obl hMem _
    rw [hObls, registryObligations, List.mem_map] at hMem
    rcases hMem with ⟨k, hk, rfl⟩
    have hBefore : invs k (obj.state k) := by
      have hOwn : singleKeyObligation k (invs k) ∈ obj.obligations := by
        rw [hObls, registryObligations]
        exact List.mem_map.mpr ⟨k, hk, rfl⟩
      exact cert _ hOwn
    exact setMany_preserves_key_inv invs updates hUpdatesValid obj.state k hBefore
  · intro obl hAdded
    simp [Patch.setMany] at hAdded

end LeanPoo.Proof
