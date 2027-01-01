import LeanPoo.Object.MOP.Core
import LeanPoo.Object.MOP.Generic
import LeanPoo.Object.MOP.SimpleGeneric
import LeanPoo.Object.Memo

/-!
Modular Metaobject Protocol (MOP) facade re-exporting:

- `LeanPoo.Object.MOP.Core` (`C4Dispatch`, `MOP.stackProto`, effectful CLOS
  constructors, `Multimethod.Edit`, and `DispatchTable` cache soundness)
- `LeanPoo.Object.MOP.Generic` (monad-free functional CLOS generic dispatch
  with `:around`, `:primary`, `:refine`, and `Proto` mixins)
- `LeanPoo.Object.MOP.SimpleGeneric` (monad-free short-form `SimplePolicy`
  method combinations with short-circuiting semantics)
- `C4Dispatch (Memoized Key Value)` (kept out of `MOP.Core` so lightweight
  functional MOP consumers do not pull `LeanPoo.Object.Memo`)

Contracts remain strictly orthogonal (`LeanPoo.Functional.ObjectContract`,
`LeanPoo.Functional.DeclarativeMetadata.Contract`).
-/

namespace LeanPoo.Object

instance {Key : Type} {Value : Key → Type} [BEq Key] [LawfulBEq Key] [Hashable Key] :
    C4Dispatch (Memoized Key Value) where
  precedence m := m.plan.precedence

end LeanPoo.Object
