import LeanPoo.Object.Definition
import LeanPoo.Prototype.MVP

/-!
Scheme-POO-inspired, Lean-idiomatic object and prototype extension surface.

All forms desugar directly to `LeanPoo.Object.Definition` (`Object.define`,
`Memoized.defineWith`, `Memoized.extendWith`, `Memoized.defineFrom`,
`Declaration.Builder`) and `LeanPoo.Prototype.Proto`. No second evaluator or
untyped runtime representation is introduced.

Import `LeanPoo.Object.Style` and enable `open scoped LeanPoo.Object.Style` to
use the compact `proto` / `extend` / `mixProto` / `slot` declaration syntax:

- `proto "Base" do ...` — root prototype (`Object.define`)
- `extend parent as "Child" do ...` — single-parent child (`Memoized.extendWith`)
- `proto "Diamond" ["Left", "Right"] in family do ...` — multi-parent C4 node (`Memoized.defineWith`)
- `mixProto "Combined" [p2, p3] from p1 do ...` — disjoint-family composition (`Memoized.defineFrom`)
- `slot .k := v` — constant direct slot (`Declaration.Builder.value`)
- `slot .k ?= v` — inherited base default (`Declaration.Builder.default`)
- `slot .k => f` — map inherited value (`Declaration.Builder.modifyInherited · (Option.map f)`)
- `slot .k =>? f` — transform inherited `Option` (`Declaration.Builder.modifyInherited`)
- `slot .k | self => body` — final-self slot (`Declaration.Builder.slot · (.self ...)`)
- `slot .k | self, super => body` — open-recursive slot (`Declaration.Builder.slot · (.computed ...)`)
-/

namespace LeanPoo.Object.Style

universe u v

/-! ## Compact Builder Combinators -/

/-- Constant direct slot (Scheme POO `(key val)`). -/
abbrev val {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (key : Key) (item : Value key) : Declaration.Builder Key Value PUnit :=
  Declaration.Builder.value key item

/-- Inherited default value (Scheme POO default slot). -/
abbrev defVal {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (key : Key) (item : Value key) : Declaration.Builder Key Value PUnit :=
  Declaration.Builder.default key item

/-- Transform an inherited present value lazily (Scheme POO `(key => f)`). -/
abbrev overrideVal {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (key : Key) (f : Value key → Value key) : Declaration.Builder Key Value PUnit :=
  Declaration.Builder.modifyInherited key (Option.map f)

/-- Transform an inherited optional slot lazily. -/
abbrev override {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (key : Key) (f : Option (Value key) → Option (Value key)) :
    Declaration.Builder Key Value PUnit :=
  Declaration.Builder.modifyInherited key f

/-- Final-self slot (Scheme POO lazy self reference). -/
abbrev fromSelf {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (key : Key) (f : Self Key Value → Option (Value key)) :
    Declaration.Builder Key Value PUnit :=
  Declaration.Builder.slot key (.self f)

/-- Open-recursive slot with final `self` and delayed `super ()`. -/
abbrev computed {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (key : Key)
    (f : Self Key Value → Prototype.Next (Option (Value key)) → Option (Value key)) :
    Declaration.Builder Key Value PUnit :=
  Declaration.Builder.slot key (.computed f)

/-! ## Record-Style Prototype Mixin Stacking -/

/-- Apply an ordered list of record-style `LeanPoo.Prototype.Proto` mixins
(most-specific first) to a base record prototype, matching Scheme POO's
`(.mix m1 m2 ... base)`. -/
@[instance_reducible] def stackProto {T : Type u}
    (mixins : List (Prototype.Proto T T T)) (base : T) : T :=
  (mixins.foldr Prototype.compose Prototype.identity) base base

theorem stackProto_nil {T : Type u} (base : T) :
    stackProto [] base = base := rfl

theorem stackProto_singleton {T : Type u}
    (m : Prototype.Proto T T T) (base : T) :
    stackProto [m] base = m base base := rfl

/-! ## Scoped Scheme-POO-Inspired Lean-Idiomatic Syntax -/

scoped syntax "slot " term:max " := " term : doElem
scoped syntax "slot " term:max " ?= " term : doElem
scoped syntax "slot " term:max " => " term : doElem
scoped syntax "slot " term:max " =>? " term : doElem
scoped syntax "slot " term:max " | " ident " => " term : doElem
scoped syntax "slot " term:max " | " ident ", " ident " => " term : doElem

scoped macro_rules
  | `(doElem| slot $k:term := $v:term) =>
      `(doElem| LeanPoo.Object.Style.val $k $v)
  | `(doElem| slot $k:term ?= $v:term) =>
      `(doElem| LeanPoo.Object.Style.defVal $k $v)
  | `(doElem| slot $k:term => $f:term) =>
      `(doElem| LeanPoo.Object.Style.overrideVal $k $f)
  | `(doElem| slot $k:term =>? $f:term) =>
      `(doElem| LeanPoo.Object.Style.override $k $f)
  | `(doElem| slot $k:term | $self:ident => $body:term) =>
      `(doElem| LeanPoo.Object.Style.fromSelf $k (fun $self => $body))
  | `(doElem| slot $k:term | $self:ident , $sup:ident => $body:term) =>
      `(doElem| LeanPoo.Object.Style.computed $k (fun $self $sup => $body))

scoped syntax "spec " "do " doSeq : term
scoped syntax "proto " term:max " do " doSeq : term
scoped syntax "proto " "(" term ", " term ") " term:max " do " doSeq : term
scoped syntax "proto " term:max " [" term,* "] " "in " term:max " do " doSeq : term
scoped syntax "extend " term:max " as " term:max " do " doSeq : term
scoped syntax "mixProto " term:max " [" term,* "] " "from " term:max " do " doSeq : term

scoped macro_rules
  | `(spec do $body:doSeq) =>
      `(LeanPoo.Object.Declaration.build do $body)
  | `(proto $name:term do $body:doSeq) =>
      `(LeanPoo.Object.define $name do $body)
  | `(proto ($k:term, $v:term) $name:term do $body:doSeq) =>
      `(LeanPoo.Object.define (Key := $k) (Value := $v) $name do $body)
  | `(proto $name:term [$parents:term,*] in $family:term do $body:doSeq) =>
      `(LeanPoo.Object.Memoized.defineWith $family $name [$parents,*] do $body)
  | `(extend $parent:term as $name:term do $body:doSeq) =>
      `(LeanPoo.Object.Memoized.extendWith $parent $name do $body)
  | `(mixProto $name:term [$others:term,*] from $first:term do $body:doSeq) =>
      `(LeanPoo.Object.Memoized.defineFrom $first $name [$others,*] do $body)

/-- Direct `slot :=` builds the exact same declaration as `Declaration.withValue`. -/
theorem build_val_eq {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (key : Key) (item : Value key) :
    (spec do slot key := item) = Declaration.empty.withValue key item := rfl

/-- Direct `slot ?=` builds the exact same declaration as `Declaration.withDefault`. -/
theorem build_defVal_eq {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (key : Key) (item : Value key) :
    (spec do slot key ?= item) = Declaration.empty.withDefault key item := rfl

/-- Direct `slot =>` builds the exact same declaration as `Declaration.Builder.modifyInherited`. -/
theorem build_overrideVal_eq {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (key : Key) (f : Value key → Value key) :
    (spec do slot key => f) =
      Declaration.build (Declaration.Builder.modifyInherited key (Option.map f)) := rfl

end LeanPoo.Object.Style
