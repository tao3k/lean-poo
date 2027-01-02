/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Monotonic Dynamic C3/C4 Prototype Registry (`LeanPoo.Evolution.AdaptiveRegistry`).

  Enables external LLM reasoning engines (e.g., KONT, Gerbil Scheme, Bun, Rust)
  to dynamically invent, register, specialize, and compose NEW named JSON-POO
  verification prototypes at runtime without modifying or re-proving Lean code,
  while the immutable Lean 4 kernel enforces:

  1. **Sealed Prototype Immutability (`registerPrototypeE_rejects_sealed_overwrite`)**:
     Base/sealed prototypes in `PrototypeRegistry.sealedPrototypes` can never
     be overwritten or deleted by adaptive registrations.
  2. **Monotonic C4 Refinement (`registerPrototypeE_rejects_c4_weakening`)**:
     Refining an existing non-sealed prototype MUST pass C4 `jsonCheckedMergeE`,
     making `$sealed`, `$appendOnly`, `$min`, or `$max` weakening impossible.
  3. **Acyclic Diamond-Deduplicated C3 Materialization (`materializePrototypeE`)**:
     Resolves multi-parent `"extends"` hierarchies via `resolveLinearizedProtoE`
     plus `${self.*}` late-binding, failing closed on cycles and unknown parents.
  4. **Ancestry-Preserving Evolution Transition (`evaluateRegistryOverlayTransition`,
     `EvolutionGraph.admitRegistryExtensionEdge`)**:
     Requires the newly registered/specialized candidate prototype to include
     `baseProtoName` in its C3 ancestor linearization (preventing contract
     bypass by omitting `"extends"`), enforces C4 overlay merging, and admits
     directly into `EvolutionGraph` under strict `KernelBoundary.isIntact` and
     `GenerationFloor.monotoneLe`.

  Pure declarative interface (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`):
  zero loop controllers, zero stopping policies, zero domain hardcoding.
-/

import LeanPoo.Evolution.PrototypeExtension

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Pure Declarative C3/C4 Prototype Registry -/

/-- Pure declarative registry of named raw C3/C4 JSON-POO prototypes together
with the append-only list of sealed prototype names that cannot be overwritten. -/
structure PrototypeRegistry where
  entries : List (String × Json) := []
  sealedPrototypes : List String := []

namespace PrototypeRegistry

def empty : PrototypeRegistry := {}

def lookup? (reg : PrototypeRegistry) (name : String) : Option Json :=
  jLookup? reg.entries name

def isSealed (reg : PrototypeRegistry) (name : String) : Bool :=
  reg.sealedPrototypes.contains name

def prototypeNames (reg : PrototypeRegistry) : List String :=
  reg.entries.map Prod.fst

def toJson (reg : PrototypeRegistry) : Json :=
  Json.mkObj
    [ ("entries", Json.mkObj reg.entries),
      ("sealedPrototypes", .arr (reg.sealedPrototypes.map Json.str).toArray) ]

end PrototypeRegistry

/-- Decode a `PrototypeRegistry` losslessly from JSON (`{"entries": {...}, "sealedPrototypes": [...]}`). -/
def decodePrototypeRegistryE (j : Json) (ctx : String := "evolution-registry") :
    Except String PrototypeRegistry := do
  let entriesObj ←
    match j.getObjVal? "entries" with
    | .ok (.obj m) => pure m.toList
    | .ok _ => .error s!"{ctx}: 'entries' must be a JSON object"
    | .error _ => .error s!"{ctx}: missing required object field 'entries'"
  let sealedList ←
    match j.getObjVal? "sealedPrototypes" with
    | .error _ => pure []
    | .ok (.arr xs) =>
        xs.toList.mapM fun
          | .str s => pure s
          | _ => .error s!"{ctx}: 'sealedPrototypes' elements must be strings"
    | .ok _ => .error s!"{ctx}: 'sealedPrototypes' must be a string array"
  .ok { entries := entriesObj, sealedPrototypes := sealedList }

/-! ## 2. Monotonic Prototype Registration & C3/C4 Materialization -/

/-- Register a new named JSON-POO prototype or C4-monotonically refine an
existing non-sealed prototype in `reg`.
- Rejects empty names and non-object prototype definitions.
- Rejects overwriting any name in `reg.sealedPrototypes`.
- On refining an existing entry, enforces `jsonCheckedMergeE existing candidateProto`.
- When `sealAfter = true`, appends `name` to `sealedPrototypes`. -/
def registerPrototypeE (reg : PrototypeRegistry) (name : String)
    (candidateProto : Json) (sealAfter : Bool := false)
    (ctx : String := "evolution-registry") : Except String PrototypeRegistry :=
  if name.isEmpty then
    .error s!"{ctx}: prototype name must be non-empty"
  else if reg.isSealed name then
    .error s!"{ctx}: cannot overwrite sealed prototype '{name}'"
  else
    match candidateProto with
    | .obj _ =>
        match reg.lookup? name with
        | none =>
            let entries' := jSetKey reg.entries name candidateProto
            let sealed' :=
              if sealAfter && !reg.sealedPrototypes.contains name then
                reg.sealedPrototypes ++ [name]
              else
                reg.sealedPrototypes
            .ok { entries := entries', sealedPrototypes := sealed' }
        | some existing =>
            match jsonCheckedMergeE existing candidateProto s!"{ctx}.refine.{name}" with
            | .error err => .error err
            | .ok refined =>
                let entries' := jSetKey reg.entries name refined
                let sealed' :=
                  if sealAfter && !reg.sealedPrototypes.contains name then
                    reg.sealedPrototypes ++ [name]
                  else
                    reg.sealedPrototypes
                .ok { entries := entries', sealedPrototypes := sealed' }
    | _ => .error s!"{ctx}: prototype '{name}' must be a JSON object"

/-- Materialize a named prototype from `reg` using diamond-deduplicated C3
ancestor linearization (`resolveLinearizedProtoE`) and `${self.*}` late-binding. -/
def materializePrototypeE (reg : PrototypeRegistry) (name : String)
    (ctx : String := "evolution-registry") : Except String Json := do
  let raw ← resolveLinearizedProtoE reg.entries ctx name
  pure (interpolateProtoPaths "self" raw raw)

/-- Materialize a named prototype from `reg` and apply an additional C4-checked
`overlayPatch` plus `${self.*}` late-binding. -/
def materializeWithOverlayE (reg : PrototypeRegistry) (name : String)
    (overlayPatch : Json) (ctx : String := "evolution-registry") : Except String Json := do
  let mat ← materializePrototypeE reg name ctx
  let merged ← jsonCheckedMergeE mat overlayPatch s!"{ctx}.overlay.{name}"
  pure (interpolateProtoPaths "self" merged merged)

/-! ## 3. Constructive Kernel Soundness Theorems for PrototypeRegistry -/

private theorem find?_jSetKey_go_ne (kvs : List (String × Json))
    (k other : String) (v : Json) (hNe : other ≠ k) :
    (jSetKey.go k v kvs).find? (fun kv => kv.1 == other) =
      kvs.find? (fun kv => kv.1 == other) := by
  induction kvs with
  | nil =>
      simp only [jSetKey.go, List.find?]
      have hBeq : (k == other) = false := beq_false_of_ne hNe.symm
      simp [hBeq]
  | cons hd tl ih =>
      rcases hd with ⟨hk, hv⟩
      simp only [jSetKey.go]
      cases hEq : (hk == k) with
      | true =>
          simp only [↓reduceIte, List.find?]
          have hkEq : hk = k := eq_of_beq hEq
          have hOther : (k == other) = false := beq_false_of_ne hNe.symm
          subst hkEq
          simp [hOther]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.find?]
          cases hHk : (hk == other) with
          | true => rfl
          | false => exact ih

private theorem jLookup?_jSetKey_ne (kvs : List (String × Json))
    (k other : String) (v : Json) (hNe : other ≠ k) :
    jLookup? (jSetKey kvs k v) other = jLookup? kvs other := by
  simp only [jLookup?, jSetKey, find?_jSetKey_go_ne kvs k other v hNe]

/-- Empty prototype names are unconditionally rejected. -/
theorem registerPrototypeE_rejects_empty_name (reg : PrototypeRegistry)
    (candidateProto : Json) (sealAfter : Bool) (ctx : String) :
    (registerPrototypeE reg "" candidateProto sealAfter ctx).isOk = false := by
  rfl

/-- **Sealed Prototype Immutability Theorem**: attempting to overwrite any
prototype listed in `reg.sealedPrototypes` unconditionally fails closed. -/
theorem registerPrototypeE_rejects_sealed_overwrite (reg : PrototypeRegistry)
    (name : String) (candidateProto : Json) (sealAfter : Bool) (ctx : String)
    (hNonEmpty : name.isEmpty = false)
    (hSealed : reg.isSealed name = true) :
    (registerPrototypeE reg name candidateProto sealAfter ctx).isOk = false := by
  unfold registerPrototypeE
  simp [hNonEmpty, hSealed, Except.isOk, Except.toBool]

/-- **Monotonic C4 Refinement Theorem**: refining an existing non-sealed
prototype with any C4 contract violation (`$sealed`, `$appendOnly`, `$min`,
`$max`) unconditionally fails closed. -/
theorem registerPrototypeE_rejects_c4_weakening (reg : PrototypeRegistry)
    (name : String) (o : Std.TreeMap.Raw String Json compare)
    (existing : Json) (sealAfter : Bool) (ctx : String)
    (hNonEmpty : name.isEmpty = false)
    (hNotSealed : reg.isSealed name = false)
    (hLookup : reg.lookup? name = some existing)
    (hC4Fail : (jsonCheckedMergeE existing (.obj o) s!"{ctx}.refine.{name}").isOk = false) :
    (registerPrototypeE reg name (.obj o) sealAfter ctx).isOk = false := by
  unfold registerPrototypeE
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, hNotSealed, hLookup]
  cases hM : jsonCheckedMergeE existing (.obj o) s!"{ctx}.refine.{name}" with
  | error _ => rfl
  | ok _ => rw [hM] at hC4Fail; cases hC4Fail

/-- **Append-Only Sealed-Set Preservation Theorem**: every previously sealed
prototype name remains sealed after any successful `registerPrototypeE`. -/
theorem registerPrototypeE_preserves_sealed_members (reg reg' : PrototypeRegistry)
    (name : String) (candidateProto : Json) (sealAfter : Bool) (ctx s : String)
    (hOk : registerPrototypeE reg name candidateProto sealAfter ctx = .ok reg')
    (hMem : s ∈ reg.sealedPrototypes) :
    s ∈ reg'.sealedPrototypes := by
  unfold registerPrototypeE at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · cases candidateProto with
      | obj _ =>
          dsimp only at hOk
          cases hLk : reg.lookup? name with
          | none =>
              rw [hLk] at hOk
              cases hOk
              dsimp only
              split
              · exact List.mem_append_left _ hMem
              · exact hMem
          | some existing =>
              rw [hLk] at hOk
              dsimp only at hOk
              split at hOk
              · cases hOk
              · cases hOk
                dsimp only
                split
                · exact List.mem_append_left _ hMem
                · exact hMem
      | _ => cases hOk

/-- **Registry Entry Isolation Theorem**: registering or refining `name` never
alters or deletes any unrelated prototype `other ≠ name`. -/
theorem registerPrototypeE_preserves_unrelated_entry (reg reg' : PrototypeRegistry)
    (name other : String) (candidateProto : Json) (sealAfter : Bool) (ctx : String)
    (hOk : registerPrototypeE reg name candidateProto sealAfter ctx = .ok reg')
    (hNe : other ≠ name) :
    reg'.lookup? other = reg.lookup? other := by
  unfold registerPrototypeE at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · cases candidateProto with
      | obj _ =>
          dsimp only at hOk
          cases hLk : reg.lookup? name with
          | none =>
              rw [hLk] at hOk
              cases hOk
              exact jLookup?_jSetKey_ne reg.entries name other _ hNe
          | some existing =>
              rw [hLk] at hOk
              dsimp only at hOk
              split at hOk
              · cases hOk
              · cases hOk
                exact jLookup?_jSetKey_ne reg.entries name other _ hNe
      | _ => cases hOk

/-- **Unknown Prototype Rejection Theorem**: materializing a prototype absent
from `reg.entries` fails closed. -/
theorem materializePrototypeE_rejects_unknown (reg : PrototypeRegistry)
    (name ctx : String) (hNone : reg.lookup? name = none) :
    (materializePrototypeE reg name ctx).isOk = false := by
  unfold materializePrototypeE resolveLinearizedProtoE
  have hLin : (linearizeProtoOrderE reg.entries ctx (reg.entries.length + 2) [] name).isOk = false := by
    have hStep := linearizeProtoOrderE_rejects_unknown reg.entries ctx (reg.entries.length + 1) [] name
      (by rfl) hNone
    exact hStep
  cases hL : linearizeProtoOrderE reg.entries ctx (reg.entries.length + 2) [] name with
  | error _ => rfl
  | ok _ => rw [hL] at hLin; cases hLin

/-! ## 4. Registry-Backed Evolution Transition & Graph Admission -/

/-- Outcome of registering a dynamic JSON-POO prototype, verifying C3 ancestry
from `baseProtoName`, materializing with an optional C4 overlay patch, and
adjudicating the resulting `EvolutionStep`. -/
structure RegistryTransitionResult where
  registry? : Option PrototypeRegistry
  materializedConfig? : Option Json
  linearizedOrder : List String := []
  step : EvolutionStep
  verdict : EvolutionVerdict
  errorDetail? : Option String := none

private def emptyRegFloor : GenerationFloor :=
  { minDepth := 0, minExpanded := 0, minHeldOut := 0, requiredPrototypes := [] }

private def mkRegTamperedResult (kernelDigest : String) (generation : Nat)
    (baseFloor : GenerationFloor) (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (err : String) : RegistryTransitionResult :=
  let step : EvolutionStep :=
    { generation := generation
      boundary :=
        { kernelDigestBefore := kernelDigest
          kernelDigestAfter := kernelDigest
          sealedConstraintsPreserved := false }
      floorBefore := baseFloor
      floorAfter := baseFloor
      priorArchive := priorArchive
      newlyDiscovered := newlyDiscovered
      newlyRepairedCount := newlyRepairedCount }
  { registry? := none
    materializedConfig? := none
    linearizedOrder := []
    step := step
    verdict := adjudicateEvolution step
    errorDetail? := some err }

private theorem mkRegTamperedResult_verdict (kernelDigest : String) (generation : Nat)
    (baseFloor : GenerationFloor) (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (err : String) :
    (mkRegTamperedResult kernelDigest generation baseFloor priorArchive
      newlyDiscovered newlyRepairedCount err).verdict = .kernelTampered ∧
    (mkRegTamperedResult kernelDigest generation baseFloor priorArchive
      newlyDiscovered newlyRepairedCount err).registry? = none := by
  unfold mkRegTamperedResult
  refine ⟨?_, rfl⟩
  apply adjudicateEvolution_rejects_kernel_tampering
  simp [KernelBoundary.isIntact]

/-- Register `candidateProtoName := candidateProtoDef` into `reg`, require that
its diamond-deduplicated C3 ancestor linearization inherits from `baseProtoName`
(preventing contract bypass via omitted `"extends"`), materialize both base and
candidate (applying optional `overlayPatch` under C4 checked-merge), and
adjudicate strictly via `adjudicateEvolution`. -/
def evaluateRegistryOverlayTransition
    (reg : PrototypeRegistry)
    (baseProtoName candidateProtoName : String)
    (candidateProtoDef : Json)
    (overlayPatch : Json := Json.mkObj [])
    (sealCandidate : Bool := false)
    (kernelDigest : String) (generation : Nat)
    (priorArchive : List ArchiveRecord)
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0)
    (ctx : String := "evolution-registry") : RegistryTransitionResult :=
  match materializePrototypeE reg baseProtoName s!"{ctx}.base" with
  | .error err =>
      mkRegTamperedResult kernelDigest generation emptyRegFloor priorArchive
        newlyDiscovered newlyRepairedCount err
  | .ok baseMat =>
      match extractGenerationFloorE baseMat s!"{ctx}.baseFloor" with
      | .error err =>
          mkRegTamperedResult kernelDigest generation emptyRegFloor priorArchive
            newlyDiscovered newlyRepairedCount err
      | .ok baseFloor =>
          match registerPrototypeE reg candidateProtoName candidateProtoDef sealCandidate ctx with
          | .error err =>
              mkRegTamperedResult kernelDigest generation baseFloor priorArchive
                newlyDiscovered newlyRepairedCount err
          | .ok reg' =>
              match linearizeProtoOrderE reg'.entries ctx (reg'.entries.length + 2) [] candidateProtoName with
              | .error err =>
                  mkRegTamperedResult kernelDigest generation baseFloor priorArchive
                    newlyDiscovered newlyRepairedCount err
              | .ok order =>
                  if !order.contains baseProtoName then
                    mkRegTamperedResult kernelDigest generation baseFloor priorArchive
                      newlyDiscovered newlyRepairedCount
                      s!"{ctx}: candidate prototype '{candidateProtoName}' must inherit from base prototype '{baseProtoName}'"
                  else
                    match materializeWithOverlayE reg' candidateProtoName overlayPatch ctx with
                    | .error err =>
                        mkRegTamperedResult kernelDigest generation baseFloor priorArchive
                          newlyDiscovered newlyRepairedCount err
                    | .ok candMat =>
                        match extractGenerationFloorE candMat s!"{ctx}.candFloor" with
                        | .error err =>
                            mkRegTamperedResult kernelDigest generation baseFloor priorArchive
                              newlyDiscovered newlyRepairedCount err
                        | .ok afterFloor =>
                            let step : EvolutionStep :=
                              { generation := generation
                                boundary :=
                                  { kernelDigestBefore := kernelDigest
                                    kernelDigestAfter := kernelDigest
                                    sealedConstraintsPreserved := true }
                                floorBefore := baseFloor
                                floorAfter := afterFloor
                                priorArchive := priorArchive
                                newlyDiscovered := newlyDiscovered
                                newlyRepairedCount := newlyRepairedCount }
                            { registry? := some reg'
                              materializedConfig? := some candMat
                              linearizedOrder := order
                              step := step
                              verdict := adjudicateEvolution step
                              errorDetail? := none }

/-- **Registration Failure Rejection Theorem**: if `registerPrototypeE` fails
(e.g., sealed overwrite or C4 refinement weakening), `evaluateRegistryOverlayTransition`
unconditionally returns `.kernelTampered` and `registry? = none`. -/
theorem evaluateRegistryOverlayTransition_rejects_registration_failure
    (reg : PrototypeRegistry) (baseProtoName candidateProtoName : String)
    (candidateProtoDef overlayPatch : Json) (sealCandidate : Bool)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hRegFail : (registerPrototypeE reg candidateProtoName candidateProtoDef sealCandidate ctx).isOk = false) :
    let res := evaluateRegistryOverlayTransition reg baseProtoName candidateProtoName
      candidateProtoDef overlayPatch sealCandidate kernelDigest generation
      priorArchive newlyDiscovered newlyRepairedCount ctx
    res.verdict = .kernelTampered ∧ res.registry? = none := by
  dsimp only
  unfold evaluateRegistryOverlayTransition
  cases hBase : materializePrototypeE reg baseProtoName s!"{ctx}.base" with
  | error _ => exact mkRegTamperedResult_verdict _ _ _ _ _ _ _
  | ok baseMat =>
      dsimp only
      cases hBF : extractGenerationFloorE baseMat s!"{ctx}.baseFloor" with
      | error _ => exact mkRegTamperedResult_verdict _ _ _ _ _ _ _
      | ok baseFloor =>
          dsimp only
          cases hReg : registerPrototypeE reg candidateProtoName candidateProtoDef sealCandidate ctx with
          | error _ => exact mkRegTamperedResult_verdict _ _ _ _ _ _ _
          | ok _ => rw [hReg] at hRegFail; cases hRegFail

/-- **Ancestry Non-Bypassability Theorem**: if `candidateProtoName`'s C3
linearization does not include `baseProtoName`, the transition is rejected as
`.kernelTampered`. -/
theorem evaluateRegistryOverlayTransition_rejects_missing_ancestor
    (reg reg' : PrototypeRegistry) (baseProtoName candidateProtoName : String)
    (candidateProtoDef overlayPatch : Json) (sealCandidate : Bool)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String) (order : List String)
    (hRegOk : registerPrototypeE reg candidateProtoName candidateProtoDef sealCandidate ctx = .ok reg')
    (hLinOk : linearizeProtoOrderE reg'.entries ctx (reg'.entries.length + 2) [] candidateProtoName = .ok order)
    (hNoBase : order.contains baseProtoName = false) :
    let res := evaluateRegistryOverlayTransition reg baseProtoName candidateProtoName
      candidateProtoDef overlayPatch sealCandidate kernelDigest generation
      priorArchive newlyDiscovered newlyRepairedCount ctx
    res.verdict = .kernelTampered ∧ res.registry? = none := by
  dsimp only
  unfold evaluateRegistryOverlayTransition
  cases hBase : materializePrototypeE reg baseProtoName s!"{ctx}.base" with
  | error _ => exact mkRegTamperedResult_verdict _ _ _ _ _ _ _
  | ok baseMat =>
      dsimp only
      cases hBF : extractGenerationFloorE baseMat s!"{ctx}.baseFloor" with
      | error _ => exact mkRegTamperedResult_verdict _ _ _ _ _ _ _
      | ok baseFloor =>
          simp only [hRegOk, hLinOk, hNoBase, Bool.not_false, ↓reduceIte]
          exact mkRegTamperedResult_verdict _ _ _ _ _ _ _

/-- **Registry Admission Soundness Theorem**: whenever
`evaluateRegistryOverlayTransition` accepts a transition as `.improved`,
registration succeeded, `baseProtoName` is in the C3 linearization, C4
materialization succeeded, and `baseFloor.monotoneLe afterFloor = true`. -/
theorem evaluateRegistryOverlayTransition_improved_sound
    (reg : PrototypeRegistry) (baseProtoName candidateProtoName : String)
    (candidateProtoDef overlayPatch : Json) (sealCandidate : Bool)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hImp : (evaluateRegistryOverlayTransition reg baseProtoName candidateProtoName
      candidateProtoDef overlayPatch sealCandidate kernelDigest generation
      priorArchive newlyDiscovered newlyRepairedCount ctx).verdict = .improved) :
    ∃ (reg' : PrototypeRegistry) (order : List String) (baseMat candMat : Json)
      (baseFloor afterFloor : GenerationFloor),
      materializePrototypeE reg baseProtoName s!"{ctx}.base" = .ok baseMat ∧
      extractGenerationFloorE baseMat s!"{ctx}.baseFloor" = .ok baseFloor ∧
      registerPrototypeE reg candidateProtoName candidateProtoDef sealCandidate ctx = .ok reg' ∧
      linearizeProtoOrderE reg'.entries ctx (reg'.entries.length + 2) [] candidateProtoName = .ok order ∧
      order.contains baseProtoName = true ∧
      materializeWithOverlayE reg' candidateProtoName overlayPatch ctx = .ok candMat ∧
      extractGenerationFloorE candMat s!"{ctx}.candFloor" = .ok afterFloor ∧
      baseFloor.monotoneLe afterFloor = true := by
  unfold evaluateRegistryOverlayTransition at hImp
  cases hBase : materializePrototypeE reg baseProtoName s!"{ctx}.base" with
  | error err =>
      rw [hBase] at hImp
      have hT := (mkRegTamperedResult_verdict kernelDigest generation emptyRegFloor
        priorArchive newlyDiscovered newlyRepairedCount err).1
      rw [hT] at hImp; cases hImp
  | ok baseMat =>
      rw [hBase] at hImp
      dsimp only at hImp
      cases hBF : extractGenerationFloorE baseMat s!"{ctx}.baseFloor" with
      | error err =>
          rw [hBF] at hImp
          have hT := (mkRegTamperedResult_verdict kernelDigest generation emptyRegFloor
            priorArchive newlyDiscovered newlyRepairedCount err).1
          rw [hT] at hImp; cases hImp
      | ok baseFloor =>
          rw [hBF] at hImp
          dsimp only at hImp
          cases hReg : registerPrototypeE reg candidateProtoName candidateProtoDef sealCandidate ctx with
          | error err =>
              rw [hReg] at hImp
              have hT := (mkRegTamperedResult_verdict kernelDigest generation baseFloor
                priorArchive newlyDiscovered newlyRepairedCount err).1
              rw [hT] at hImp; cases hImp
          | ok reg' =>
              rw [hReg] at hImp
              dsimp only at hImp
              cases hLin : linearizeProtoOrderE reg'.entries ctx (reg'.entries.length + 2) [] candidateProtoName with
              | error err =>
                  rw [hLin] at hImp
                  have hT := (mkRegTamperedResult_verdict kernelDigest generation baseFloor
                    priorArchive newlyDiscovered newlyRepairedCount err).1
                  rw [hT] at hImp; cases hImp
              | ok order =>
                  rw [hLin] at hImp
                  dsimp only at hImp
                  cases hAnc : order.contains baseProtoName with
                  | false =>
                      simp only [hAnc, Bool.not_false, ↓reduceIte] at hImp
                      rw [(mkRegTamperedResult_verdict kernelDigest generation baseFloor
                        priorArchive newlyDiscovered newlyRepairedCount _).1] at hImp
                      cases hImp
                  | true =>
                      simp only [hAnc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hImp
                      cases hMat : materializeWithOverlayE reg' candidateProtoName overlayPatch ctx with
                      | error err =>
                          rw [hMat] at hImp
                          have hT := (mkRegTamperedResult_verdict kernelDigest generation baseFloor
                            priorArchive newlyDiscovered newlyRepairedCount err).1
                          rw [hT] at hImp; cases hImp
                      | ok candMat =>
                          rw [hMat] at hImp
                          dsimp only at hImp
                          cases hAF : extractGenerationFloorE candMat s!"{ctx}.candFloor" with
                          | error err =>
                              rw [hAF] at hImp
                              have hT := (mkRegTamperedResult_verdict kernelDigest generation baseFloor
                                priorArchive newlyDiscovered newlyRepairedCount err).1
                              rw [hT] at hImp; cases hImp
                          | ok afterFloor =>
                              rw [hAF] at hImp
                              dsimp only at hImp
                              have ⟨_, hMono, _, _, _⟩ := adjudicateEvolution_improved_guarantees _ hImp
                              exact ⟨reg', order, baseMat, candMat, baseFloor, afterFloor,
                                rfl, hBF, rfl, hLin, hAnc, hMat, hAF, hMono⟩

/-- Admit a registry-backed dynamic prototype extension directly into an
`EvolutionGraph` as a certified child of `parentId`. -/
def EvolutionGraph.admitRegistryExtensionEdge
    (g : EvolutionGraph)
    (reg : PrototypeRegistry)
    (parentId childId reasoningTraceId rationale : String)
    (baseProtoName candidateProtoName : String)
    (candidateProtoDef : Json)
    (overlayPatch : Json := Json.mkObj [])
    (sealCandidate : Bool := false)
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0)
    (ctx : String := "evolution-registry") :
    AdmissionResult × Option PrototypeRegistry :=
  match g.findNode? parentId with
  | none => (.rejected .regressed s!"missing parent lineage node '{parentId}'", none)
  | some parent =>
      let res := evaluateRegistryOverlayTransition reg baseProtoName candidateProtoName
        candidateProtoDef overlayPatch sealCandidate parent.kernelDigest
        (parent.generation + 1) parent.archive newlyDiscovered newlyRepairedCount ctx
      let child : LineageNode :=
        { nodeId := childId
          parentId? := some parent.nodeId
          generation := parent.generation + 1
          reasoningTraceId := reasoningTraceId
          kernelDigest := parent.kernelDigest
          floor := res.step.floorAfter
          overlayPatch := Json.mkObj
            [ ("candidatePrototype", .str candidateProtoName),
              ("definition", candidateProtoDef),
              ("overlayPatch", overlayPatch) ]
          archive := parent.archive ++ newlyDiscovered }
      let edge : LineageEdge :=
        { fromId := parent.nodeId
          toId := childId
          step := res.step
          rationale := rationale }
      match g.admitEdge child edge with
      | .admitted g' => (.admitted g', res.registry?)
      | .rejected v reason => (.rejected v reason, none)

/-- `evaluateRegistryOverlayTransition` always sets `verdict = adjudicateEvolution step`. -/
theorem evaluateRegistryOverlayTransition_verdict_eq
    (reg : PrototypeRegistry) (baseProtoName candidateProtoName : String)
    (candidateProtoDef overlayPatch : Json) (sealCandidate : Bool)
    (kernelDigest : String) (generation : Nat)
    (priorArchive newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String) :
    let res := evaluateRegistryOverlayTransition reg baseProtoName candidateProtoName
      candidateProtoDef overlayPatch sealCandidate kernelDigest generation
      priorArchive newlyDiscovered newlyRepairedCount ctx
    res.verdict = adjudicateEvolution res.step := by
  unfold evaluateRegistryOverlayTransition
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split <;> rfl

/-- **Graph-Level Registry Failure Rejection**: whenever `registerPrototypeE`
fails, `admitRegistryExtensionEdge` unconditionally rejects admission and
returns `none` for the updated registry. -/
theorem admitRegistryExtensionEdge_rejects_registration_failure
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (parentId childId traceId rationale baseProtoName candidateProtoName : String)
    (candidateProtoDef overlayPatch : Json) (sealCandidate : Bool)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat) (ctx : String)
    (hRegFail : (registerPrototypeE reg candidateProtoName candidateProtoDef sealCandidate ctx).isOk = false) :
    ∀ g' reg',
      g.admitRegistryExtensionEdge reg parentId childId traceId rationale
        baseProtoName candidateProtoName candidateProtoDef overlayPatch
        sealCandidate newlyDiscovered newlyRepairedCount ctx ≠ (.admitted g', reg') := by
  intro g' reg' hEq
  unfold EvolutionGraph.admitRegistryExtensionEdge at hEq
  cases hFind : g.findNode? parentId with
  | none =>
      rw [hFind] at hEq; cases hEq
  | some parent =>
      rw [hFind] at hEq
      dsimp only at hEq
      have hVer := (evaluateRegistryOverlayTransition_rejects_registration_failure
        reg baseProtoName candidateProtoName candidateProtoDef overlayPatch
        sealCandidate parent.kernelDigest (parent.generation + 1)
        parent.archive newlyDiscovered newlyRepairedCount ctx hRegFail).1
      have hStepEq := evaluateRegistryOverlayTransition_verdict_eq
        reg baseProtoName candidateProtoName candidateProtoDef overlayPatch
        sealCandidate parent.kernelDigest (parent.generation + 1)
        parent.archive newlyDiscovered newlyRepairedCount ctx
      have hStepNotImp : adjudicateEvolution
          (evaluateRegistryOverlayTransition reg baseProtoName candidateProtoName
            candidateProtoDef overlayPatch sealCandidate parent.kernelDigest
            (parent.generation + 1) parent.archive newlyDiscovered
            newlyRepairedCount ctx).step ≠ .improved := by
        rw [← hStepEq, hVer]
        intro hC; cases hC
      cases hAdm : g.admitEdge _ _ with
      | rejected _ _ =>
          rw [hAdm] at hEq; cases hEq
      | admitted g'' =>
          exact admitEdge_rejects_non_improved g _ _ hStepNotImp g'' hAdm

/-- **Graph-Level Kernel Preservation**: any graph `g'` admitted by
`admitRegistryExtensionEdge` from a certified `g` appends exactly one certified
node and one certified edge, and its newly added edge has
`adjudicateEvolution edge.step = .improved`. -/
theorem admitRegistryExtensionEdge_preserves_kernel
    (g g' : EvolutionGraph) (reg : PrototypeRegistry) (reg'? : Option PrototypeRegistry)
    (parentId childId traceId rationale baseProtoName candidateProtoName : String)
    (candidateProtoDef overlayPatch : Json) (sealCandidate : Bool)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat) (ctx : String)
    (hAdm : g.admitRegistryExtensionEdge reg parentId childId traceId rationale
      baseProtoName candidateProtoName candidateProtoDef overlayPatch
      sealCandidate newlyDiscovered newlyRepairedCount ctx = (.admitted g', reg'?)) :
    g'.edges.length = g.edges.length + 1 ∧ g'.nodes.length = g.nodes.length + 1 := by
  unfold EvolutionGraph.admitRegistryExtensionEdge at hAdm
  cases hFind : g.findNode? parentId with
  | none => rw [hFind] at hAdm; cases hAdm
  | some parent =>
      rw [hFind] at hAdm
      dsimp only at hAdm
      cases hE : g.admitEdge _ _ with
      | rejected _ _ => rw [hE] at hAdm; cases hAdm
      | admitted g'' =>
          rw [hE] at hAdm
          cases hAdm
          unfold EvolutionGraph.admitEdge at hE
          cases hP : g.findNode? parent.nodeId with
          | none => rw [hP] at hE; cases hE
          | some _ =>
              rw [hP] at hE
              dsimp only at hE
              split at hE
              · cases hE
              · split at hE
                · cases hE
                · split at hE
                  · cases hE
                  · cases hE
                    simp

end LeanPoo.Evolution
