import LeanPoo.Object.MOP.Generic
import LeanPoo.Object.MultimethodCombination
import LeanPoo.Object.DispatchTable

/-!
Core Metaobject Protocol (MOP) bridge integrating Lean 4's native OOP
mechanisms (`structure ... extends ...`, `class` typeclasses, `derive_dictionary`,
and dot-notation method calls) with `LeanPoo`'s C4 single-dispatch and
multiple-dispatch `Multimethod`, `MethodCombination`, `QualifiedMethods`, and
`DispatchTable`.

No second dispatch engine, untyped runtime representation, or custom macro DSL
is introduced: every constructor and fluent method delegates directly to the
existing verified `LeanPoo.Object` and `LeanPoo.Prototype` primitives.
-/

namespace LeanPoo.Object

universe u v

/-! ## 1. Lean 4 Typeclass Bridge for C4 Dispatch (`C4Dispatch`) -/
/- `class C4Dispatch` lives in `LeanPoo.Object.Instantiation` (re-exported here);
   `C4Dispatch (Plan Key Value)` and `C4Dispatch (Memoized Key Value)` live in
   `LeanPoo.Object.Definition` alongside `Plan`/`Memoized` construction. -/

/-! ## 2. Native Record-Prototype Mixin Composition (`derive_dictionary`) -/

namespace MOP

/- `stackProto`, `on1`, `on2`, `onNames`, `onAny` live in `LeanPoo.Object.MOP.Generic`
   and are re-exported here via `import LeanPoo.Object.MOP.Generic`. -/

/-- Under `M := Id`, any CLOS `:before`/`:after` `SideMethod Receiver Id`
returns `()` unconditionally — carrying zero observable effect or veto power. -/
theorem sideMethod_id_is_noop {Receiver : Type}
    (method : MethodCombination.SideMethod Receiver Id) (receiver : Receiver) :
    method receiver = () := rfl

/-- Running an arbitrary list of CLOS `:before`/`:after` side methods under
`Id` evaluates identically to `()`. -/
theorem runSides_id_is_noop {Receiver : Type}
    (methods : List (MethodCombination.SideMethod Receiver Id)) (receiver : Receiver) :
    MethodCombination.runSides (M := Id) methods receiver = () := by
  induction methods with
  | nil => rfl
  | cons _ rest ih => exact ih

/-! ## 4. Typeclass-Driven Single- and Binary-Dispatch Constructors -/

/-- Single-dispatch CLOS standard generic over any Lean type with `[C4Dispatch α]`. -/
def standard1 {α : Type} [C4Dispatch α] {M : Type → Type} {R : Type} [Monad M]
    (onMissing : α → M R) :
    Multimethod α (MethodCombination.Contribution α M R) (M R) :=
  Multimethod.standard 1 (fun a => [C4Dispatch.precedence a]) onMissing

/-- Binary multiple-dispatch CLOS standard generic over any pair `[C4Dispatch α]` × `[C4Dispatch β]`. -/
def standard2 {α β : Type} [C4Dispatch α] [C4Dispatch β] {M : Type → Type} {R : Type} [Monad M]
    (onMissing : (α × β) → M R) :
    Multimethod (α × β) (MethodCombination.Contribution (α × β) M R) (M R) :=
  Multimethod.standard 2 (fun p => [C4Dispatch.precedence p.1, C4Dispatch.precedence p.2]) onMissing

/-- Single-dispatch simple-combination generic over `[C4Dispatch α]`. -/
def simple1 {α : Type} [C4Dispatch α] {M : Type → Type} {Item Acc R : Type} [Monad M]
    (policy : MethodCombination.SimplePolicy Item Acc R) :
    Multimethod α (MethodCombination.SimpleContribution α M Item R) (M R) :=
  Multimethod.simple 1 (fun a => [C4Dispatch.precedence a]) policy

/-- Binary multiple-dispatch simple-combination generic over `[C4Dispatch α]` × `[C4Dispatch β]`. -/
def simple2 {α β : Type} [C4Dispatch α] [C4Dispatch β] {M : Type → Type} {Item Acc R : Type} [Monad M]
    (policy : MethodCombination.SimplePolicy Item Acc R) :
    Multimethod (α × β) (MethodCombination.SimpleContribution (α × β) M Item R) (M R) :=
  Multimethod.simple 2 (fun p => [C4Dispatch.precedence p.1, C4Dispatch.precedence p.2]) policy

/-- Single-dispatch user-qualified generic over `[C4Dispatch α]`. -/
def qualified1 {α R Qualifier : Type} [C4Dispatch α]
    {Body : Qualifier → Type} [DecidableEq Qualifier]
    (interpret : QualifiedMethods Qualifier Body → α → R) :
    Multimethod α (Sigma Body) R :=
  Multimethod.qualified 1 (fun a => [C4Dispatch.precedence a]) interpret

/-- Binary multiple-dispatch user-qualified generic over `[C4Dispatch α]` × `[C4Dispatch β]`. -/
def qualified2 {α β R Qualifier : Type} [C4Dispatch α] [C4Dispatch β]
    {Body : Qualifier → Type} [DecidableEq Qualifier]
    (interpret : QualifiedMethods Qualifier Body → (α × β) → R) :
    Multimethod (α × β) (Sigma Body) R :=
  Multimethod.qualified 2 (fun p => [C4Dispatch.precedence p.1, C4Dispatch.precedence p.2]) interpret

end MOP

/-! ## 5. Transactional Builder and Lean Dot-Notation OOP API on `Multimethod` -/

namespace Multimethod

/-- A transactional batch of method declarations against one `Multimethod`.
Any arity mismatch rejects the whole batch cleanly via `Except`. -/
abbrev Edit (Args Method Result A : Type) :=
  StateT (Multimethod Args Method Result) (Except MultimethodError) A

/-- Run a `Multimethod.Edit` script and return the updated generic function. -/
def build {Args Method Result : Type}
    (generic : Multimethod Args Method Result)
    (edit : Edit Args Method Result Unit) :
    Except MultimethodError (Multimethod Args Method Result) := do
  let (_, updated) ← edit.run generic
  return updated

/-- Fluent dot-notation helpers for CLOS standard method combination. -/
def withPrimary {Args : Type} {M : Type → Type} {R : Type}
    (generic : Multimethod Args (MethodCombination.Contribution Args M R) (M R))
    (specializers : List Specializer) (body : MethodCombination.SubMethod Args M R) :
    Except MultimethodError (Multimethod Args (MethodCombination.Contribution Args M R) (M R)) :=
  generic.contribute specializers (.primary body)

def withBefore {Args : Type} {M : Type → Type} {R : Type}
    (generic : Multimethod Args (MethodCombination.Contribution Args M R) (M R))
    (specializers : List Specializer) (body : MethodCombination.SideMethod Args M) :
    Except MultimethodError (Multimethod Args (MethodCombination.Contribution Args M R) (M R)) :=
  generic.contribute specializers (.before body)

def withAfter {Args : Type} {M : Type → Type} {R : Type}
    (generic : Multimethod Args (MethodCombination.Contribution Args M R) (M R))
    (specializers : List Specializer) (body : MethodCombination.SideMethod Args M) :
    Except MultimethodError (Multimethod Args (MethodCombination.Contribution Args M R) (M R)) :=
  generic.contribute specializers (.after body)

def withAround {Args : Type} {M : Type → Type} {R : Type}
    (generic : Multimethod Args (MethodCombination.Contribution Args M R) (M R))
    (specializers : List Specializer) (body : MethodCombination.SubMethod Args M R) :
    Except MultimethodError (Multimethod Args (MethodCombination.Contribution Args M R) (M R)) :=
  generic.contribute specializers (.around body)

def withQual {Args R Qualifier : Type} {Body : Qualifier → Type}
    (generic : Multimethod Args (Sigma Body) R)
    (qualifier : Qualifier) (specializers : List Specializer) (body : Body qualifier) :
    Except MultimethodError (Multimethod Args (Sigma Body) R) :=
  generic.contribute specializers ⟨qualifier, body⟩

end Multimethod

namespace MOP

variable {Args Method Result : Type}

/-- Replace the exact specialization tuple with one unconditional method. -/
def defmethod (specializers : List Specializer) (method : Method) :
    Multimethod.Edit Args Method Result Unit := do
  let generic ← get
  match generic.register specializers method with
  | .ok updated => set updated
  | .error err => throw err

/-- Contribute an unconditional method without replacing earlier contributions
at the same specialization tuple. -/
def addmethod (specializers : List Specializer) (method : Method) :
    Multimethod.Edit Args Method Result Unit := do
  let generic ← get
  match generic.contribute specializers method with
  | .ok updated => set updated
  | .error err => throw err

/-- Add a value-guarded method at a specialization tuple. -/
def defmethodWhen (specializers : List Specializer)
    (predicate : Args → Bool) (method : Method) :
    Multimethod.Edit Args Method Result Unit := do
  let generic ← get
  match generic.registerWhen specializers predicate method with
  | .ok updated => set updated
  | .error err => throw err

section Standard

variable {M : Type → Type}

def defprimary (specializers : List Specializer)
    (method : MethodCombination.SubMethod Args M Result) :
    Multimethod.Edit Args (MethodCombination.Contribution Args M Result) (M Result) Unit :=
  addmethod specializers (.primary method)

def defbefore (specializers : List Specializer)
    (method : MethodCombination.SideMethod Args M) :
    Multimethod.Edit Args (MethodCombination.Contribution Args M Result) (M Result) Unit :=
  addmethod specializers (.before method)

def defafter (specializers : List Specializer)
    (method : MethodCombination.SideMethod Args M) :
    Multimethod.Edit Args (MethodCombination.Contribution Args M Result) (M Result) Unit :=
  addmethod specializers (.after method)

def defaround (specializers : List Specializer)
    (method : MethodCombination.SubMethod Args M Result) :
    Multimethod.Edit Args (MethodCombination.Contribution Args M Result) (M Result) Unit :=
  addmethod specializers (.around method)

def defprimaryWhen (specializers : List Specializer)
    (predicate : Args → Bool)
    (method : MethodCombination.SubMethod Args M Result) :
    Multimethod.Edit Args (MethodCombination.Contribution Args M Result) (M Result) Unit :=
  defmethodWhen specializers predicate (.primary method)

def defbeforeWhen (specializers : List Specializer)
    (predicate : Args → Bool)
    (method : MethodCombination.SideMethod Args M) :
    Multimethod.Edit Args (MethodCombination.Contribution Args M Result) (M Result) Unit :=
  defmethodWhen specializers predicate (.before method)

def defafterWhen (specializers : List Specializer)
    (predicate : Args → Bool)
    (method : MethodCombination.SideMethod Args M) :
    Multimethod.Edit Args (MethodCombination.Contribution Args M Result) (M Result) Unit :=
  defmethodWhen specializers predicate (.after method)

def defaroundWhen (specializers : List Specializer)
    (predicate : Args → Bool)
    (method : MethodCombination.SubMethod Args M Result) :
    Multimethod.Edit Args (MethodCombination.Contribution Args M Result) (M Result) Unit :=
  defmethodWhen specializers predicate (.around method)

end Standard

section SimpleAndQualified

variable {M : Type → Type} {Item : Type}

def defitem (specializers : List Specializer) (body : Args → M Item) :
    Multimethod.Edit Args (MethodCombination.SimpleContribution Args M Item Result) (M Result) Unit :=
  addmethod specializers (.item body)

def defitemWhen (specializers : List Specializer)
    (predicate : Args → Bool) (body : Args → M Item) :
    Multimethod.Edit Args (MethodCombination.SimpleContribution Args M Item Result) (M Result) Unit :=
  defmethodWhen specializers predicate (.item body)

def defSimpleAround (specializers : List Specializer)
    (body : MethodCombination.SubMethod Args M Result) :
    Multimethod.Edit Args (MethodCombination.SimpleContribution Args M Item Result) (M Result) Unit :=
  addmethod specializers (.around body)

def defqual {Qualifier : Type} {Body : Qualifier → Type}
    (qualifier : Qualifier) (specializers : List Specializer) (body : Body qualifier) :
    Multimethod.Edit Args (Sigma Body) Result Unit :=
  addmethod specializers ⟨qualifier, body⟩

def defqualWhen {Qualifier : Type} {Body : Qualifier → Type}
    (qualifier : Qualifier) (specializers : List Specializer)
    (predicate : Args → Bool) (body : Body qualifier) :
    Multimethod.Edit Args (Sigma Body) Result Unit :=
  defmethodWhen specializers predicate ⟨qualifier, body⟩

end SimpleAndQualified

end MOP

/-! ## 6. Table-Wide Cache Soundness for `DispatchTable` -/

namespace DispatchTable

variable {Key : Type} {Args Method Result : Key → Type}
variable [BEq Key] [LawfulBEq Key] [Hashable Key]

/-- Every installed generic function in the dispatch table has a sound shape cache. -/
def Sound (table : DispatchTable Key Args Method Result) : Prop :=
  ∀ key generic, table.get? key = some generic → generic.CacheSound

theorem sound_empty :
    (empty : DispatchTable Key Args Method Result).Sound := by
  intro key generic hFound
  simp [empty, get?] at hFound

theorem install_sound (table : DispatchTable Key Args Method Result)
    (hSound : table.Sound) (key : Key)
    (generic : Multimethod (Args key) (Method key) (Result key))
    (hGen : generic.CacheSound) :
    (table.install key generic).Sound := by
  intro query found hFound
  by_cases hEq : key = query
  · subst hEq
    simp only [install, get?, Std.DHashMap.get?_insert_self] at hFound
    have hSame := Option.some.inj hFound
    cases hSame
    exact hGen
  · simp only [install, get?, Std.DHashMap.get?_insert, beq_iff_eq, hEq] at hFound
    exact hSound query found hFound

theorem register_sound (table updated : DispatchTable Key Args Method Result)
    (hSound : table.Sound) (key : Key)
    (specializers : List Specializer) (method : Method key)
    (hReg : table.register key specializers method = .ok updated) :
    updated.Sound := by
  unfold register at hReg
  cases hLook : table.lookup key with
  | error e => simp [hLook, bind, Except.bind] at hReg
  | ok generic =>
    cases hStep : generic.register specializers method with
    | error e => simp [hLook, hStep, bind, Except.bind, Except.mapError] at hReg
    | ok nextGen =>
      have hEq : table.install key nextGen = updated := by
        simpa [hLook, hStep, bind, Except.bind, Except.mapError, pure, Except.pure] using hReg
      subst hEq
      have hArity : specializers.length = generic.arity := by
        unfold Multimethod.register at hStep
        split at hStep
        · cases hStep
        · rename_i hNe
          simpa using hNe
      exact install_sound table hSound key nextGen
        (generic.register_sound nextGen specializers method hArity hStep)

theorem contribute_sound (table updated : DispatchTable Key Args Method Result)
    (hSound : table.Sound) (key : Key)
    (specializers : List Specializer) (method : Method key)
    (hContrib : table.contribute key specializers method = .ok updated) :
    updated.Sound := by
  unfold contribute at hContrib
  cases hLook : table.lookup key with
  | error e => simp [hLook, bind, Except.bind] at hContrib
  | ok generic =>
    cases hStep : generic.contribute specializers method with
    | error e => simp [hLook, hStep, bind, Except.bind, Except.mapError] at hContrib
    | ok nextGen =>
      have hEq : table.install key nextGen = updated := by
        simpa [hLook, hStep, bind, Except.bind, Except.mapError, pure, Except.pure] using hContrib
      subst hEq
      have hArity : specializers.length = generic.arity := by
        unfold Multimethod.contribute at hStep
        split at hStep
        · cases hStep
        · rename_i hNe
          simpa using hNe
      exact install_sound table hSound key nextGen
        (generic.contribute_sound nextGen specializers method hArity hStep)

theorem registerWhen_sound (table updated : DispatchTable Key Args Method Result)
    (hSound : table.Sound) (key : Key)
    (specializers : List Specializer) (predicate : Args key → Bool)
    (method : Method key)
    (hReg : table.registerWhen key specializers predicate method = .ok updated) :
    updated.Sound := by
  unfold registerWhen at hReg
  cases hLook : table.lookup key with
  | error e => simp [hLook, bind, Except.bind] at hReg
  | ok generic =>
    cases hStep : generic.registerWhen specializers predicate method with
    | error e => simp [hLook, hStep, bind, Except.bind, Except.mapError] at hReg
    | ok nextGen =>
      have hEq : table.install key nextGen = updated := by
        simpa [hLook, hStep, bind, Except.bind, Except.mapError, pure, Except.pure] using hReg
      subst hEq
      have hArity : specializers.length = generic.arity := by
        unfold Multimethod.registerWhen at hStep
        split at hStep
        · cases hStep
        · rename_i hNe
          simpa using hNe
      exact install_sound table hSound key nextGen
        (generic.registerWhen_sound nextGen specializers predicate method hArity hStep)

theorem call_sound (table updated : DispatchTable Key Args Method Result)
    (hSound : table.Sound) (key : Key) (args : Args key) (res : Result key)
    (hCall : table.call key args = .ok (res, updated)) :
    updated.Sound := by
  unfold call at hCall
  cases hLook : table.lookup key with
  | error e => simp [hLook, bind, Except.bind] at hCall
  | ok generic =>
    have hGet : table.get? key = some generic := by
      unfold lookup at hLook
      cases hG : table.get? key with
      | none => simp [hG] at hLook
      | some g => simp [hG] at hLook; subst hLook; rfl
    cases hStep : generic.call args with
    | error e => simp [hLook, hStep, bind, Except.bind, Except.mapError] at hCall
    | ok pair =>
      rcases pair with ⟨r, nextGen⟩
      have hPair : r = res ∧ table.install key nextGen = updated := by
        simpa [hLook, hStep, bind, Except.bind, Except.mapError, pure, Except.pure] using hCall
      rw [← hPair.2]
      exact install_sound table hSound key nextGen
        (generic.call_preserves (hSound key generic hGet) args r nextGen hStep)

/-- Calling a generic in a cache-sound `DispatchTable` yields the exact same
result as uncached C4 `referenceCall` on that generic. -/
theorem call_correct (table : DispatchTable Key Args Method Result)
    (hSound : table.Sound) (key : Key)
    (generic : Multimethod (Args key) (Method key) (Result key))
    (hGet : table.get? key = some generic) (args : Args key) :
    (table.call key args).map Prod.fst =
      (generic.referenceCall args).mapError DispatchTableError.dispatch := by
  have hLook : table.lookup key = .ok generic := by
    simp [lookup, hGet]
  have hRef := generic.call_correct (hSound key generic hGet) args
  unfold call
  rw [hLook]
  cases hCall : generic.call args with
  | error e =>
    rw [hCall] at hRef
    have hErr : generic.referenceCall args = .error e := by
      simpa [Except.map] using hRef.symm
    simp [hCall, hErr, bind, Except.bind, Except.mapError, Except.map]
  | ok pair =>
    rcases pair with ⟨r, nextGen⟩
    rw [hCall] at hRef
    have hOk : generic.referenceCall args = .ok r := by
      simpa [Except.map] using hRef.symm
    simp [hCall, hOk, bind, Except.bind, Except.mapError, Except.map, pure, Except.pure]

end DispatchTable
end LeanPoo.Object
