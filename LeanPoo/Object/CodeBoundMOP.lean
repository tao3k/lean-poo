import LeanPoo.Object.MOP
import LeanPoo.Object.SimpleCombinationSemantics
import LeanPoo.Functional.ObjectContractEmpirical

/-!
  C4 Metaobject Protocol (MOP) Real-Code Contract Extension Family
  (`LeanPoo.Object.CodeBoundMOP`).

  Directly mirrors Scheme POO/CLOS-MOP contract composition (`contract-and` and
  `policy-append`) inside `LeanPoo.Object.MOP` using `SimplePolicy.all` and
  `SimplePolicy.append` over `[C4Dispatch α]`:

  - `admissible`: C4 `SimplePolicy.all` (`contract-and`) generic function.
    Every prototype layer in `C4Dispatch.precedence x` must admit `x`; child
    extensions can only tighten, never bypass, inherited real-code contracts.
  - `diagnostics`: C4 `SimplePolicy.append` (`policy-append`) generic function
    collecting structured `ObjectContract.Issue` diagnostics across every layer.
  - `probes`: C4 `SimplePolicy.append` (`policy-append`) generic function
    accumulating all `AdversarialProbe` obligations across the C4 ancestry.
  - `sources`: C4 `SimplePolicy.append` (`policy-append`) generic function
    accumulating all bound production `(relativePath, contentDigest)` files
    across the C4 ancestry.

  Zero duplicate dispatch engines: every method dispatches through the existing
  verified `LeanPoo.Object.Multimethod` and `SimpleCombinationSemantics` kernel.
-/

namespace LeanPoo.Object

open LeanPoo.Object.MethodCombination
open LeanPoo.Functional.ObjectContract
open LeanPoo.Functional.EmpiricalRefutation

/-! ## 1. C4 Code-Bound Contract MOP Family -/

/-- A family of four C4-dispatched CLOS-MOP generics governing real-code
contract admissibility, structured diagnostics, adversarial probes, and bound
production source files for any prototype carrier `[C4Dispatch α]`. -/
structure CodeContractFamily (α Key Detail : Type) [C4Dispatch α] where
  admissible : Multimethod α (SimpleContribution α Id Bool Bool) (Id Bool)
  diagnostics : Multimethod α
    (SimpleContribution α Id (List (Issue Key Detail)) (List (Issue Key Detail)))
    (Id (List (Issue Key Detail)))
  probes : Multimethod α
    (SimpleContribution α Id (List AdversarialProbe) (List AdversarialProbe))
    (Id (List AdversarialProbe))
  sources : Multimethod α
    (SimpleContribution α Id (List (String × String)) (List (String × String)))
    (Id (List (String × String)))

namespace CodeContractFamily

/-- Empty C4 code-bound contract family with `SimplePolicy.all` (`contract-and`)
for admissibility and `SimplePolicy.append` (`policy-append`) for diagnostics,
probes, and production source files. -/
def empty (α Key Detail : Type) [C4Dispatch α] : CodeContractFamily α Key Detail where
  admissible := MOP.simple1 (M := Id) SimplePolicy.all
  diagnostics := MOP.simple1 (M := Id) (SimplePolicy.append (Issue Key Detail))
  probes := MOP.simple1 (M := Id) (SimplePolicy.append AdversarialProbe)
  sources := MOP.simple1 (M := Id) (SimplePolicy.append (String × String))

/-- A single prototype layer's real-code contract contribution to register on
prototype `protoName` in a `CodeContractFamily`. -/
structure LayerExtension (α Key Value Detail : Type) where
  protoName : String
  contract : Contract α Key Value Detail
  binding : CodeBinding α
  mapDetail : CodeBindingDetail → Detail
  path : List Key := []

/-- Atomically extend a `CodeContractFamily` with one prototype layer's
code-bound `ObjectContract` (`refineWithCodeRefutation`), its structured
diagnostics, its required `AdversarialProbe`s, and its bound production
`sourceFiles`. -/
def extendLayer {α Key Value Detail : Type} [C4Dispatch α] [DecidableEq Key]
    (family : CodeContractFamily α Key Detail)
    (layer : LayerExtension α Key Value Detail) :
    Except MultimethodError (CodeContractFamily α Key Detail) := do
  let spec := MOP.on1 layer.protoName
  let boundContract := refineWithCodeRefutation layer.contract layer.binding layer.mapDetail
  let admissible' ← family.admissible.contribute spec
    (.item fun x => pure (diagnose boundContract x layer.path).isEmpty)
  let diagnostics' ← family.diagnostics.contribute spec
    (.item fun x => pure (diagnose boundContract x layer.path))
  let probes' ← family.probes.contribute spec
    (.item fun x => pure (layer.binding.obligation x).requiredProbes)
  let sources' ← family.sources.contribute spec
    (.item fun x => pure (layer.binding.obligation x).subject.sourceFiles)
  pure { admissible := admissible'
         diagnostics := diagnostics'
         probes := probes'
         sources := sources' }

/-- Extend a `CodeContractFamily` with a pure additional `contract-and` guard
and extra adversarial probes on prototype `protoName`. -/
def extendGuard {α Key Detail : Type} [C4Dispatch α]
    (family : CodeContractFamily α Key Detail)
    (protoName : String)
    (guardCheck : α → List (Issue Key Detail))
    (extraProbes : α → List AdversarialProbe)
    (extraSources : α → List (String × String) := fun _ => []) :
    Except MultimethodError (CodeContractFamily α Key Detail) := do
  let spec := MOP.on1 protoName
  let admissible' ← family.admissible.contribute spec
    (.item fun x => pure (guardCheck x).isEmpty)
  let diagnostics' ← family.diagnostics.contribute spec
    (.item fun x => pure (guardCheck x))
  let probes' ← family.probes.contribute spec
    (.item fun x => pure (extraProbes x))
  let sources' ← family.sources.contribute spec
    (.item fun x => pure (extraSources x))
  pure { admissible := admissible'
         diagnostics := diagnostics'
         probes := probes'
         sources := sources' }

/-- Build a `CodeContractFamily` by folding a list of `LayerExtension`s. -/
def ofLayers {α Key Value Detail : Type} [C4Dispatch α] [DecidableEq Key]
    (layers : List (LayerExtension α Key Value Detail)) :
    Except MultimethodError (CodeContractFamily α Key Detail) :=
  layers.foldlM (fun fam layer => fam.extendLayer layer) (empty α Key Detail)

/-- Evaluate C4 `contract-and` admissibility across all applicable prototype
layers for `x`. -/
def checkAdmissible {α Key Detail : Type} [C4Dispatch α]
    (family : CodeContractFamily α Key Detail) (x : α) :
    Except MultimethodError Bool :=
  (family.admissible.call x).map Prod.fst

/-- Collect all C4 `policy-append` diagnostics across all applicable prototype
layers for `x`. -/
def collectDiagnostics {α Key Detail : Type} [C4Dispatch α]
    (family : CodeContractFamily α Key Detail) (x : α) :
    Except MultimethodError (List (Issue Key Detail)) :=
  (family.diagnostics.call x).map Prod.fst

/-- Collect all C4 `policy-append` `AdversarialProbe`s across all applicable
prototype layers for `x`. -/
def collectProbes {α Key Detail : Type} [C4Dispatch α]
    (family : CodeContractFamily α Key Detail) (x : α) :
    Except MultimethodError (List AdversarialProbe) :=
  (family.probes.call x).map Prod.fst

/-- Collect all C4 `policy-append` production source files across all applicable
prototype layers for `x`. -/
def collectSources {α Key Detail : Type} [C4Dispatch α]
    (family : CodeContractFamily α Key Detail) (x : α) :
    Except MultimethodError (List (String × String)) :=
  (family.sources.call x).map Prod.fst

/-- Cache soundness across all four MOP generics in a `CodeContractFamily`. -/
def CacheSound {α Key Detail : Type} [C4Dispatch α]
    (family : CodeContractFamily α Key Detail) : Prop :=
  family.admissible.CacheSound ∧
  family.diagnostics.CacheSound ∧
  family.probes.CacheSound ∧
  family.sources.CacheSound

/-! ## 2. Kernel-Checked MOP Contract-Composition Theorems -/

/-- The empty `CodeContractFamily` starts cache-sound across all four generics. -/
theorem empty_cacheSound (α Key Detail : Type) [C4Dispatch α] :
    (empty α Key Detail).CacheSound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (empty α Key Detail).admissible.cacheSound_of_empty rfl
  · exact (empty α Key Detail).diagnostics.cacheSound_of_empty rfl
  · exact (empty α Key Detail).probes.cacheSound_of_empty rfl
  · exact (empty α Key Detail).sources.cacheSound_of_empty rfl

private theorem contribute_ok_sound {Args Method Result : Type}
    (generic updated : Multimethod Args Method Result)
    (specializers : List Specializer) (method : Method)
    (h : generic.contribute specializers method = .ok updated) :
    updated.CacheSound := by
  by_cases hLen : specializers.length = generic.arity
  · exact generic.contribute_sound updated specializers method hLen h
  · exfalso
    unfold Multimethod.contribute at h
    have hNe : (specializers.length ≠ generic.arity) := hLen
    simp [hNe] at h

/-- Extending a `CodeContractFamily` with a new real-code contract layer
produces a cache-sound family across all four MOP generics (invalidation clears
stale dispatch caches automatically). -/
theorem extendLayer_cacheSound {α Key Value Detail : Type}
    [C4Dispatch α] [DecidableEq Key]
    (family updated : CodeContractFamily α Key Detail)
    (layer : LayerExtension α Key Value Detail)
    (hExt : family.extendLayer layer = .ok updated) :
    updated.CacheSound := by
  unfold extendLayer at hExt
  dsimp only [bind, Except.bind, pure, Except.pure] at hExt
  split at hExt
  · cases hExt
  · rename_i adm' h1
    split at hExt
    · cases hExt
    · rename_i diag' h2
      split at hExt
      · cases hExt
      · rename_i probes' h3
        split at hExt
        · cases hExt
        · rename_i sources' h4
          cases hExt
          exact ⟨contribute_ok_sound family.admissible adm' _ _ h1,
                 contribute_ok_sound family.diagnostics diag' _ _ h2,
                 contribute_ok_sound family.probes probes' _ _ h3,
                 contribute_ok_sound family.sources sources' _ _ h4⟩

/-- `contract-and` (`SimplePolicy.all`) semantics: the combined admissibility
verdict is `true` if and only if EVERY layer verdict in C4 order is `true`.
No child layer can override a failing parent real-code contract to `true`. -/
theorem contractAnd_true_iff (verdicts : List Bool) :
    SimplePolicy.all.reduce verdicts = true ↔ ∀ b ∈ verdicts, b = true := by
  rw [SimplePolicy.all_values, List.all_eq_true]
  simp

/-- If any layer in a C4 `contract-and` chain rejects (`false ∈ verdicts`), the
combined admissibility verdict is guaranteed `false`. -/
theorem contractAnd_rejects_of_any_false (verdicts : List Bool)
    (hFalse : false ∈ verdicts) :
    SimplePolicy.all.reduce verdicts = false := by
  cases hRes : SimplePolicy.all.reduce verdicts with
  | false => rfl
  | true =>
    have hAll := (contractAnd_true_iff verdicts).mp hRes
    exact Bool.noConfusion (hAll false hFalse)

/-- `policy-append` (`SimplePolicy.append`) semantics for probes and source
files: every item contributed by any layer in C4 precedence order is preserved
in the flattened result without silent loss. -/
theorem policyAppend_mem_iff {T : Type} (layers : List (List T)) (item : T) :
    item ∈ (SimplePolicy.append T).reduce layers ↔ ∃ layer ∈ layers, item ∈ layer := by
  rw [SimplePolicy.append_flatten, List.mem_flatten]

/-- Every adversarial probe contributed by any layer in C4 order appears in the
combined `policy-append` probe list. -/
theorem policyAppend_preserves_layer_probes
    (layers : List (List AdversarialProbe))
    (layer : List AdversarialProbe) (hLayer : layer ∈ layers)
    (probe : AdversarialProbe) (hProbe : probe ∈ layer) :
    probe ∈ (SimplePolicy.append AdversarialProbe).reduce layers :=
  (policyAppend_mem_iff layers probe).mpr ⟨layer, hLayer, hProbe⟩

/-- Every production source file contributed by any layer in C4 order appears
in the combined `policy-append` source list. -/
theorem policyAppend_preserves_layer_sources
    (layers : List (List (String × String)))
    (layer : List (String × String)) (hLayer : layer ∈ layers)
    (src : String × String) (hSrc : src ∈ layer) :
    src ∈ (SimplePolicy.append (String × String)).reduce layers :=
  (policyAppend_mem_iff layers src).mpr ⟨layer, hLayer, hSrc⟩

end CodeContractFamily

end LeanPoo.Object
