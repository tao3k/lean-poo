import LeanPoo.Object.Definition
import LeanPoo.Object.MOP
import LeanPoo.Proof.Refinement
import LeanPoo.Proof.Registry

/-!
End-to-end example combining `LeanPoo.Object.Definition` + `LeanPoo.Object.MOP`
with stuttering protocol refinement (`LeanPoo.Proof.Refinement`) and
incremental proof-registry reuse (`LeanPoo.Proof.Registry`).
-/

namespace LeanPoo.Examples.ProtocolComposition

open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation

inductive ConfigKey where
  | capacity
  | reserved
  | available
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

abbrev ConfigValue : ConfigKey → Type
  | .capacity | .reserved | .available => Nat

def buildConfig : Except String (Option Nat × Option Nat) := do
  let base ← (Object.define (Key := ConfigKey) (Value := ConfigValue) "PoolBase" do
    Declaration.Builder.default .capacity 64
    Declaration.Builder.value .reserved 8
    Declaration.Builder.slot .available (.self fun self =>
      some ((self .capacity).getD 0 - (self .reserved).getD 0))).mapError (fun _ => "base")
  let scaled ← (base.extendWith "ScaledPool" do
    Declaration.Builder.modifyInherited .capacity (Option.map (· * 2))).mapError (fun _ => "scaled")
  return (base.read .available, scaled.read .available)

#guard match buildConfig with
  | .ok (some 56, some 120) => true
  | _ => false

structure QuotaState where
  used : Nat
  limit : Nat
  deriving DecidableEq, Repr

inductive QuotaEffect where
  | alloc
  | free
  deriving DecidableEq, Repr

@[instance_reducible] def quotaProtocol : Protocol QuotaState QuotaEffect where
  inv := fun s => s.used ≤ s.limit
  authorized := fun s e =>
    match e with
    | .alloc => s.used < s.limit
    | .free => 0 < s.used
  transition := fun s e s' =>
    match e with
    | .alloc => s' = { s with used := s.used + 1 }
    | .free => s' = { s with used := s.used - 1 }
  step_sound := by
    intro s e s' hInv hAuth hTr
    cases e <;> subst hTr <;> dsimp only <;> omega

structure LoggedQuota where
  quota : QuotaState
  events : Nat
  deriving DecidableEq, Repr

inductive LoggedOp where
  | recordMetric
  | quotaOp (e : QuotaEffect)
  deriving DecidableEq, Repr

def loggedRefinement :
    ProtocolRefinement
      (fun (s : LoggedQuota) (op : LoggedOp) =>
        match op with | .recordMetric => True | .quotaOp e => quotaProtocol.authorized s.quota e)
      (fun (s : LoggedQuota) (op : LoggedOp) (s' : LoggedQuota) =>
        match op with
        | .recordMetric => s' = { s with events := s.events + 1 }
        | .quotaOp e => quotaProtocol.transition s.quota e s'.quota ∧ s'.events = s.events + 1)
      quotaProtocol where
  project := LoggedQuota.quota
  sim := by
    intro s op s' _ hAuth hTr
    cases op with
    | recordMetric =>
        left; subst hTr; rfl
    | quotaOp e =>
        right; exact ⟨e, hAuth, hTr.1⟩

theorem logged_quota_never_exceeds_limit
    {s0 s1 : LoggedQuota} {tr : List LoggedOp}
    (hInit : s0.quota.used ≤ s0.quota.limit)
    (hTr : AuthorizedTrace loggedRefinement.toProtocol.toEffectSystem s0 tr s1) :
    s1.quota.used ≤ s1.quota.limit :=
  loggedRefinement.trace_sound hInit hTr

#eval buildConfig
#print axioms logged_quota_never_exceeds_limit

end LeanPoo.Examples.ProtocolComposition
