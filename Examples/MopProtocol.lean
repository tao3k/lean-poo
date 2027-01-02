import LeanPoo.Object.MOP
import LeanPoo.Proof.DispatchProtocol

/-!
End-to-end MOP protocol example demonstrating Lean 4 native OOP (`inductive` +
`instance : C4Dispatch`) coupled with binary C4 multiple-dispatch conjunctive
authorization (`conjunctivePolicy2`), value guards, and shape-cache warming.
-/

namespace LeanPoo.Examples.MopProtocol

open LeanPoo
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Proof
open LeanPoo.Proof.DispatchProtocol

inductive Principal where
  | guest
  | member
  deriving DecidableEq, Repr

instance : C4Dispatch Principal where
  precedence
    | .guest => ["Guest", "Principal"]
    | .member => ["Member", "Principal"]

inductive Operation where
  | read
  | write (units : Nat)
  deriving DecidableEq, Repr

def Operation.units : Operation → Nat
  | .read => 0
  | .write u => u

instance : C4Dispatch Operation where
  precedence
    | .read => ["Read", "Operation"]
    | .write _ => ["Write", "Operation"]

structure AccessState where
  remaining : Nat
  deriving DecidableEq, Repr

@[instance_reducible] def quotaProtocol : Protocol AccessState (Principal × Operation) where
  inv _ := True
  authorized s req := req.2.units ≤ s.remaining
  transition s req s' := s' = { remaining := s.remaining - req.2.units }
  step_sound := fun _ _ _ _ _ _ => trivial

def accessPolicy : Multimethod (AccessState × (Principal × Operation))
    ((AccessState × (Principal × Operation)) → Bool) Bool :=
  conjunctivePolicy2

def buildAccessPolicy : Except MultimethodError
    (Multimethod (AccessState × (Principal × Operation))
      ((AccessState × (Principal × Operation)) → Bool) Bool) :=
  accessPolicy.build do
    MOP.addmethod (on2 "Guest" "Write") (fun _ => false)
    MOP.defmethodWhen (on2 "Member" "Write")
      (fun pair => pair.2.2.units > 0)
      (fun pair => pair.2.2.units ≤ pair.1.remaining)

def demo : Except String (Bool × Bool × Bool × Nat) := do
  let policy ← buildAccessPolicy.mapError (fun _ => "policy arity error")
  let st : AccessState := ⟨4⟩
  let (guestRead, p1) ← (policy.call (st, (.guest, .read))).mapError (fun _ => "c1")
  let (guestWrite, p2) ← (p1.call (st, (.guest, .write 1))).mapError (fun _ => "c2")
  let (memberWrite, p3) ← (p2.call (st, (.member, .write 3))).mapError (fun _ => "c3")
  return (guestRead, guestWrite, memberWrite, p3.cache.size)

#guard match demo with
  | .ok (true, false, true, 3) => true
  | _ => false

#eval demo

end LeanPoo.Examples.MopProtocol
