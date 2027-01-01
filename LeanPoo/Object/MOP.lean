import LeanPoo.Object.MOP.Core
import LeanPoo.Object.MOP.Generic
import LeanPoo.Object.MOP.SimpleGeneric

/-!
Modular Metaobject Protocol (MOP) facade re-exporting:

- `LeanPoo.Object.MOP.Core` (`C4Dispatch`, `MOP.stackProto`, effectful CLOS
  constructors, `Multimethod.Edit`, and `DispatchTable` cache soundness)
- `LeanPoo.Object.MOP.Generic` (monad-free functional CLOS generic dispatch
  with `:around`, `:primary`, `:refine`, and `Proto` mixins)
- `LeanPoo.Object.MOP.SimpleGeneric` (monad-free short-form `SimplePolicy`
  method combinations with short-circuiting semantics)

Contracts remain strictly orthogonal (`LeanPoo.Functional.ObjectContract`,
`LeanPoo.Functional.DeclarativeMetadata.Contract`).
-/
