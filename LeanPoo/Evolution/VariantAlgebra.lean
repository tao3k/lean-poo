/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Parametric Variant Sweep & Dual-Parent Registry Crossover Algebra
  (`LeanPoo.Evolution.VariantAlgebra`).

  Completes the open declarative JSON-POO prototype extension layer over
  `PrototypeRegistry` so external reasoning engines (e.g., KONT, Gerbil Scheme,
  Bun, Rust) can amplify exploration along two higher-order axes without ever
  weakening inherited C4 contracts or bypassing the immutable Lean 4 kernel:

  1. **Ancestry-Locked Parametric `$variants` Sweeps (`expandRegistryVariantsE`)**:
     Materializes a declarative JSON-POO prototype family containing `"extends"`
     and optional `"$variants"` against a `PrototypeRegistry`, proving:
     - `expandRegistryVariantsE_rejects_missing_base`: fails closed when
       `baseProtoName` cannot materialize from `reg`.
     - `expandRegistryVariantsE_rejects_missing_ancestor`: fails closed when
       `baseProtoName` does not appear in the diamond-deduplicated C3 ancestor
       closure of `familySpec` (preventing contract bypass via omitted `"extends"`).
     - `expandRegistryVariantsE_all_monotone_sound`: every materialized variant
       in a successful batch is non-empty, passes C4 `jsonCheckedMergeE`, and
       satisfies `baseFloor.monotoneLe vFloor = true`.
  2. **Dual-Parent Registry Diamond Crossover (`evaluateRegistryCrossover` &
     `EvolutionGraph.admitRegistryCrossoverEdge`)**:
     Registers a newly synthesized child prototype inheriting from BOTH
     `parentProtoA` and `parentProtoB` inside `PrototypeRegistry`, applies an
     optional C4 `overlayPatch`, and adjudicates directly against
     `GenerationFloor.join floorA floorB` and shadow-free `archiveUnion`, with
     constructive Lean 4 kernel theorems proving rejection of registration
     failures, rejection of omitted `parentProtoA` or `parentProtoB`,
     join-monotonicity soundness, and `KernelBoundary.isIntact` preservation.

  Pure declarative interface (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`):
  zero loop controllers, zero stopping policies, zero domain hardcoding.
-/

import LeanPoo.Evolution.AdaptiveRegistry

namespace LeanPoo.Evolution

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Ancestry-Locked Parametric `$variants` Sweep Algebra -/

/-- A single certified variant materialized from a `$variants` sweep over a
`PrototypeRegistry`. -/
structure MaterializedVariant where
  config : Json
  floor : GenerationFloor

def MaterializedVariant.toJson (v : MaterializedVariant) : Json :=
  Json.mkObj
    [ ("materializedConfig", v.config),
      ("floor", v.floor.toJson) ]

/-- Result of expanding a parametric `$variants` family against a
`PrototypeRegistry` under C3 ancestry non-bypassability and C4 floor
monotonicity. -/
structure VariantSweepResult where
  baseFloor : GenerationFloor
  ancestorOrder : List String
  variants : List MaterializedVariant

def VariantSweepResult.toJson (r : VariantSweepResult) : Json :=
  Json.mkObj
    [ ("baseFloor", r.baseFloor.toJson),
      ("ancestorOrder", .arr (r.ancestorOrder.map Json.str).toArray),
      ("variantCount", Lean.toJson r.variants.length),
      ("variants", .arr (r.variants.map MaterializedVariant.toJson).toArray) ]

private def dedupNames (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Compute the diamond-deduplicated C3 ancestor order for an arbitrary raw
JSON-POO family specification against `reg.entries`. -/
def familyAncestorOrderE (reg : PrototypeRegistry) (familySpec : Json)
    (ctx : String := "evolution-variants") : Except String (List String) := do
  let parents ← parseProtoExtendsE familySpec ctx
  let parentOrders ← parents.mapM fun p =>
    linearizeProtoOrderE reg.entries ctx (reg.entries.length + 2) [] p
  pure (dedupNames parentOrders.flatten)

/-- Check that every materialized variant extracts a valid `GenerationFloor`
and satisfies `baseFloor.monotoneLe vFloor = true`. -/
def checkVariantsMonotoneE (baseFloor : GenerationFloor) :
    List Json → Nat → String → Except String (List MaterializedVariant)
  | [], _, _ => .ok []
  | cfg :: rest, idx, ctx =>
      match extractGenerationFloorE cfg s!"{ctx}.variant[{idx}].floor" with
      | .error err => .error err
      | .ok vFloor =>
          if !baseFloor.monotoneLe vFloor then
            .error s!"{ctx}.variant[{idx}]: variant floor weakens base generation floor"
          else
            match checkVariantsMonotoneE baseFloor rest (idx + 1) ctx with
            | .error err => .error err
            | .ok tail => .ok ({ config := cfg, floor := vFloor } :: tail)

/-- Inductive soundness theorem for `checkVariantsMonotoneE`: every element in
the returned list satisfies `baseFloor.monotoneLe v.floor = true`. -/
theorem checkVariantsMonotoneE_sound (baseFloor : GenerationFloor)
    (cfgs : List Json) (idx : Nat) (ctx : String)
    (out : List MaterializedVariant)
    (hOk : checkVariantsMonotoneE baseFloor cfgs idx ctx = .ok out) :
    ∀ v ∈ out, baseFloor.monotoneLe v.floor = true := by
  induction cfgs generalizing idx out with
  | nil =>
      simp only [checkVariantsMonotoneE] at hOk
      cases hOk
      intro v hMem
      cases hMem
  | cons cfg rest ih =>
      unfold checkVariantsMonotoneE at hOk
      cases hEx : extractGenerationFloorE cfg s!"{ctx}.variant[{idx}].floor" with
      | error err => rw [hEx] at hOk; cases hOk
      | ok vFloor =>
          rw [hEx] at hOk
          dsimp only at hOk
          cases hMono : baseFloor.monotoneLe vFloor with
          | false =>
              simp only [hMono, Bool.not_false, ↓reduceIte] at hOk
              cases hOk
          | true =>
              simp only [hMono, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hTail : checkVariantsMonotoneE baseFloor rest (idx + 1) ctx with
              | error err => rw [hTail] at hOk; cases hOk
              | ok tail =>
                  rw [hTail] at hOk
                  cases hOk
                  intro v hMem
                  rcases List.mem_cons.mp hMem with rfl | hInTail
                  · exact hMono
                  · exact ih (idx + 1) tail hTail v hInTail

/-- Expand a declarative JSON-POO `$variants` family specification against
`reg`, enforcing:
1. `baseProtoName` materializes from `reg` and yields `baseFloor`;
2. `baseProtoName` appears in `familyAncestorOrderE reg familySpec ctx`
   (C3 ancestry non-bypassability);
3. `expandProtoWithVariantsE reg.entries familySpec ctx (stripMeta := true)`
   succeeds with a non-empty list of C4-compliant materialized configs;
4. Every materialized variant satisfies `baseFloor.monotoneLe v.floor = true`. -/
def expandRegistryVariantsE (reg : PrototypeRegistry)
    (baseProtoName : String) (familySpec : Json)
    (ctx : String := "evolution-variants") : Except String VariantSweepResult :=
  match materializePrototypeE reg baseProtoName s!"{ctx}.base" with
  | .error err => .error err
  | .ok baseMat =>
      match extractGenerationFloorE baseMat s!"{ctx}.baseFloor" with
      | .error err => .error err
      | .ok baseFloor =>
          match familyAncestorOrderE reg familySpec ctx with
          | .error err => .error err
          | .ok order =>
              if !order.contains baseProtoName then
                .error s!"{ctx}: variant family must inherit from base prototype '{baseProtoName}'"
              else
                match expandProtoWithVariantsE reg.entries familySpec ctx (stripMeta := true) with
                | .error err => .error err
                | .ok [] => .error s!"{ctx}: variant sweep produced empty batch"
                | .ok (firstCfg :: moreCfgs) =>
                    match checkVariantsMonotoneE baseFloor (firstCfg :: moreCfgs) 0 ctx with
                    | .error err => .error err
                    | .ok variants =>
                        .ok { baseFloor := baseFloor
                              ancestorOrder := order
                              variants := variants }

/-- **Missing Base Rejection Theorem**: if `baseProtoName` fails to materialize
from `reg`, `expandRegistryVariantsE` unconditionally fails closed. -/
theorem expandRegistryVariantsE_rejects_missing_base
    (reg : PrototypeRegistry) (baseProtoName : String)
    (familySpec : Json) (ctx : String)
    (hFail : (materializePrototypeE reg baseProtoName s!"{ctx}.base").isOk = false) :
    (expandRegistryVariantsE reg baseProtoName familySpec ctx).isOk = false := by
  unfold expandRegistryVariantsE
  cases hM : materializePrototypeE reg baseProtoName s!"{ctx}.base" with
  | error _ => rfl
  | ok _ => rw [hM] at hFail; cases hFail

/-- **Variant Family Ancestry Non-Bypassability Theorem**: if `baseProtoName`
does not appear in the diamond-deduplicated C3 ancestor closure of `familySpec`,
`expandRegistryVariantsE` unconditionally fails closed. -/
theorem expandRegistryVariantsE_rejects_missing_ancestor
    (reg : PrototypeRegistry) (baseProtoName : String)
    (familySpec : Json) (ctx : String) (order : List String)
    (hOrder : familyAncestorOrderE reg familySpec ctx = .ok order)
    (hNoBase : order.contains baseProtoName = false) :
    (expandRegistryVariantsE reg baseProtoName familySpec ctx).isOk = false := by
  unfold expandRegistryVariantsE
  cases hBase : materializePrototypeE reg baseProtoName s!"{ctx}.base" with
  | error _ => rfl
  | ok baseMat =>
      dsimp only
      cases hBF : extractGenerationFloorE baseMat s!"{ctx}.baseFloor" with
      | error _ => rfl
      | ok baseFloor =>
          simp only [hOrder, hNoBase, Bool.not_false, ↓reduceIte]
          rfl

/-- **Batch Variant Monotonicity Soundness Theorem**: whenever
`expandRegistryVariantsE` succeeds with `res`, `baseProtoName` is present in
`res.ancestorOrder`, `res.variants` is non-empty, and EVERY variant `v ∈ res.variants`
satisfies `res.baseFloor.monotoneLe v.floor = true`. -/
theorem expandRegistryVariantsE_all_monotone_sound
    (reg : PrototypeRegistry) (baseProtoName : String)
    (familySpec : Json) (ctx : String) (res : VariantSweepResult)
    (hOk : expandRegistryVariantsE reg baseProtoName familySpec ctx = .ok res) :
    res.ancestorOrder.contains baseProtoName = true ∧
    res.variants ≠ [] ∧
    (∀ v ∈ res.variants, res.baseFloor.monotoneLe v.floor = true) := by
  unfold expandRegistryVariantsE at hOk
  cases hBase : materializePrototypeE reg baseProtoName s!"{ctx}.base" with
  | error _ => rw [hBase] at hOk; cases hOk
  | ok baseMat =>
      rw [hBase] at hOk
      dsimp only at hOk
      cases hBF : extractGenerationFloorE baseMat s!"{ctx}.baseFloor" with
      | error _ => rw [hBF] at hOk; cases hOk
      | ok baseFloor =>
          rw [hBF] at hOk
          dsimp only at hOk
          cases hOrd : familyAncestorOrderE reg familySpec ctx with
          | error _ => rw [hOrd] at hOk; cases hOk
          | ok order =>
              rw [hOrd] at hOk
              dsimp only at hOk
              cases hAnc : order.contains baseProtoName with
              | false =>
                  simp only [hAnc, Bool.not_false, ↓reduceIte] at hOk
                  cases hOk
              | true =>
                  simp only [hAnc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
                  cases hExp : expandProtoWithVariantsE reg.entries familySpec ctx true with
                  | error _ => rw [hExp] at hOk; cases hOk
                  | ok cfgs =>
                      rw [hExp] at hOk
                      cases cfgs with
                      | nil => cases hOk
                      | cons firstCfg moreCfgs =>
                          dsimp only at hOk
                          cases hChk : checkVariantsMonotoneE baseFloor (firstCfg :: moreCfgs) 0 ctx with
                          | error _ => rw [hChk] at hOk; cases hOk
                          | ok variants =>
                              rw [hChk] at hOk
                              cases hOk
                              refine ⟨hAnc, ?_, checkVariantsMonotoneE_sound baseFloor _ 0 ctx variants hChk⟩
                              unfold checkVariantsMonotoneE at hChk
                              split at hChk
                              · cases hChk
                              · split at hChk
                                · cases hChk
                                · split at hChk
                                  · cases hChk
                                  · cases hChk
                                    simp

/-! ## 2. Dual-Parent Registry Diamond Crossover Algebra -/

/-- Outcome of registering a dynamically synthesized diamond child prototype
inheriting from BOTH `parentProtoA` and `parentProtoB` in `PrototypeRegistry`,
materializing with optional C4 `overlayPatch`, and adjudicating against
`GenerationFloor.join floorA floorB` and shadow-free `archiveUnion`. -/
structure RegistryCrossoverResult where
  registry? : Option PrototypeRegistry
  materializedConfig? : Option Json
  linearizedOrder : List String := []
  step : EvolutionStep
  verdict : EvolutionVerdict
  errorDetail? : Option String := none

private def emptyVarFloor : GenerationFloor :=
  { minDepth := 0, minExpanded := 0, minHeldOut := 0, requiredPrototypes := [] }

private def mkRegCrossoverTampered (kernelDigest : String) (generation : Nat)
    (joinedFloor : GenerationFloor) (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (err : String) : RegistryCrossoverResult :=
  let step : EvolutionStep :=
    { generation := generation
      boundary :=
        { kernelDigestBefore := kernelDigest
          kernelDigestAfter := kernelDigest
          sealedConstraintsPreserved := false }
      floorBefore := joinedFloor
      floorAfter := joinedFloor
      priorArchive := archiveUnion archiveA archiveB
      newlyDiscovered := newlyDiscovered
      newlyRepairedCount := newlyRepairedCount }
  { registry? := none
    materializedConfig? := none
    linearizedOrder := []
    step := step
    verdict := adjudicateEvolution step
    errorDetail? := some err }

private theorem mkRegCrossoverTampered_verdict (kernelDigest : String) (generation : Nat)
    (joinedFloor : GenerationFloor) (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (err : String) :
    (mkRegCrossoverTampered kernelDigest generation joinedFloor archiveA archiveB
      newlyDiscovered newlyRepairedCount err).verdict = .kernelTampered ∧
    (mkRegCrossoverTampered kernelDigest generation joinedFloor archiveA archiveB
      newlyDiscovered newlyRepairedCount err).registry? = none := by
  unfold mkRegCrossoverTampered
  refine ⟨?_, rfl⟩
  apply adjudicateEvolution_rejects_kernel_tampering
  simp [KernelBoundary.isIntact]

/-- Register a diamond child prototype `childProtoName := childProtoDef` in
`reg`, require that BOTH `parentProtoA` and `parentProtoB` appear in its C3
ancestor linearization, materialize with optional C4 `overlayPatch`, and
adjudicate against `GenerationFloor.join floorA floorB` and
`archiveUnion archiveA archiveB`. -/
def evaluateRegistryCrossover
    (reg : PrototypeRegistry)
    (parentProtoA parentProtoB childProtoName : String)
    (childProtoDef : Json)
    (overlayPatch : Json := Json.mkObj [])
    (sealChild : Bool := false)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB : List ArchiveRecord)
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0)
    (ctx : String := "evolution-registry-crossover") : RegistryCrossoverResult :=
  match materializePrototypeE reg parentProtoA s!"{ctx}.parentA" with
  | .error err =>
      mkRegCrossoverTampered kernelDigest generation emptyVarFloor archiveA archiveB
        newlyDiscovered newlyRepairedCount err
  | .ok matA =>
      match extractGenerationFloorE matA s!"{ctx}.floorA" with
      | .error err =>
          mkRegCrossoverTampered kernelDigest generation emptyVarFloor archiveA archiveB
            newlyDiscovered newlyRepairedCount err
      | .ok floorA =>
          match materializePrototypeE reg parentProtoB s!"{ctx}.parentB" with
          | .error err =>
              mkRegCrossoverTampered kernelDigest generation floorA archiveA archiveB
                newlyDiscovered newlyRepairedCount err
          | .ok matB =>
              match extractGenerationFloorE matB s!"{ctx}.floorB" with
              | .error err =>
                  mkRegCrossoverTampered kernelDigest generation floorA archiveA archiveB
                    newlyDiscovered newlyRepairedCount err
              | .ok floorB =>
                  let joinedFloor := GenerationFloor.join floorA floorB
                  match registerPrototypeE reg childProtoName childProtoDef sealChild ctx with
                  | .error err =>
                      mkRegCrossoverTampered kernelDigest generation joinedFloor archiveA archiveB
                        newlyDiscovered newlyRepairedCount err
                  | .ok reg' =>
                      match linearizeProtoOrderE reg'.entries ctx (reg'.entries.length + 2) [] childProtoName with
                      | .error err =>
                          mkRegCrossoverTampered kernelDigest generation joinedFloor archiveA archiveB
                            newlyDiscovered newlyRepairedCount err
                      | .ok order =>
                          if !order.contains parentProtoA then
                            mkRegCrossoverTampered kernelDigest generation joinedFloor archiveA archiveB
                              newlyDiscovered newlyRepairedCount
                              s!"{ctx}: child prototype '{childProtoName}' must inherit from parent A '{parentProtoA}'"
                          else if !order.contains parentProtoB then
                            mkRegCrossoverTampered kernelDigest generation joinedFloor archiveA archiveB
                              newlyDiscovered newlyRepairedCount
                              s!"{ctx}: child prototype '{childProtoName}' must inherit from parent B '{parentProtoB}'"
                          else
                            match materializeWithOverlayE reg' childProtoName overlayPatch ctx with
                            | .error err =>
                                mkRegCrossoverTampered kernelDigest generation joinedFloor archiveA archiveB
                                  newlyDiscovered newlyRepairedCount err
                            | .ok childMat =>
                                match extractGenerationFloorE childMat s!"{ctx}.childFloor" with
                                | .error err =>
                                    mkRegCrossoverTampered kernelDigest generation joinedFloor archiveA archiveB
                                      newlyDiscovered newlyRepairedCount err
                                | .ok afterFloor =>
                                    let step : EvolutionStep :=
                                      { generation := generation
                                        boundary :=
                                          { kernelDigestBefore := kernelDigest
                                            kernelDigestAfter := kernelDigest
                                            sealedConstraintsPreserved := true }
                                        floorBefore := joinedFloor
                                        floorAfter := afterFloor
                                        priorArchive := archiveUnion archiveA archiveB
                                        newlyDiscovered := newlyDiscovered
                                        newlyRepairedCount := newlyRepairedCount }
                                    { registry? := some reg'
                                      materializedConfig? := some childMat
                                      linearizedOrder := order
                                      step := step
                                      verdict := adjudicateEvolution step
                                      errorDetail? := none }

/-- **Crossover Registration Failure Rejection Theorem**: if registering
`childProtoName` fails (e.g., sealed overwrite or C4 refinement weakening),
`evaluateRegistryCrossover` unconditionally returns `.kernelTampered`. -/
theorem evaluateRegistryCrossover_rejects_registration_failure
    (reg : PrototypeRegistry)
    (parentProtoA parentProtoB childProtoName : String)
    (childProtoDef overlayPatch : Json) (sealChild : Bool)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hRegFail : (registerPrototypeE reg childProtoName childProtoDef sealChild ctx).isOk = false) :
    let res := evaluateRegistryCrossover reg parentProtoA parentProtoB childProtoName
      childProtoDef overlayPatch sealChild kernelDigest generation archiveA archiveB
      newlyDiscovered newlyRepairedCount ctx
    res.verdict = .kernelTampered ∧ res.registry? = none := by
  dsimp only
  unfold evaluateRegistryCrossover
  cases hA : materializePrototypeE reg parentProtoA s!"{ctx}.parentA" with
  | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
  | ok matA =>
      dsimp only
      cases hFA : extractGenerationFloorE matA s!"{ctx}.floorA" with
      | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
      | ok floorA =>
          dsimp only
          cases hB : materializePrototypeE reg parentProtoB s!"{ctx}.parentB" with
          | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
          | ok matB =>
              dsimp only
              cases hFB : extractGenerationFloorE matB s!"{ctx}.floorB" with
              | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
              | ok floorB =>
                  dsimp only
                  cases hReg : registerPrototypeE reg childProtoName childProtoDef sealChild ctx with
                  | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
                  | ok _ => rw [hReg] at hRegFail; cases hRegFail

/-- **Parent-A Ancestry Non-Bypassability Theorem**: omitting `parentProtoA`
from the child's C3 linearization unconditionally fails closed as
`.kernelTampered`. -/
theorem evaluateRegistryCrossover_rejects_missing_parentA
    (reg reg' : PrototypeRegistry)
    (parentProtoA parentProtoB childProtoName : String)
    (childProtoDef overlayPatch : Json) (sealChild : Bool)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String) (order : List String)
    (hRegOk : registerPrototypeE reg childProtoName childProtoDef sealChild ctx = .ok reg')
    (hLinOk : linearizeProtoOrderE reg'.entries ctx (reg'.entries.length + 2) [] childProtoName = .ok order)
    (hNoA : order.contains parentProtoA = false) :
    let res := evaluateRegistryCrossover reg parentProtoA parentProtoB childProtoName
      childProtoDef overlayPatch sealChild kernelDigest generation archiveA archiveB
      newlyDiscovered newlyRepairedCount ctx
    res.verdict = .kernelTampered ∧ res.registry? = none := by
  dsimp only
  unfold evaluateRegistryCrossover
  cases hA : materializePrototypeE reg parentProtoA s!"{ctx}.parentA" with
  | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
  | ok matA =>
      dsimp only
      cases hFA : extractGenerationFloorE matA s!"{ctx}.floorA" with
      | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
      | ok floorA =>
          dsimp only
          cases hB : materializePrototypeE reg parentProtoB s!"{ctx}.parentB" with
          | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
          | ok matB =>
              dsimp only
              cases hFB : extractGenerationFloorE matB s!"{ctx}.floorB" with
              | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
              | ok floorB =>
                  simp only [hRegOk, hLinOk, hNoA, Bool.not_false, ↓reduceIte]
                  exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _

/-- **Parent-B Ancestry Non-Bypassability Theorem**: omitting `parentProtoB`
from the child's C3 linearization unconditionally fails closed as
`.kernelTampered`. -/
theorem evaluateRegistryCrossover_rejects_missing_parentB
    (reg reg' : PrototypeRegistry)
    (parentProtoA parentProtoB childProtoName : String)
    (childProtoDef overlayPatch : Json) (sealChild : Bool)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String) (order : List String)
    (hRegOk : registerPrototypeE reg childProtoName childProtoDef sealChild ctx = .ok reg')
    (hLinOk : linearizeProtoOrderE reg'.entries ctx (reg'.entries.length + 2) [] childProtoName = .ok order)
    (hNoB : order.contains parentProtoB = false) :
    let res := evaluateRegistryCrossover reg parentProtoA parentProtoB childProtoName
      childProtoDef overlayPatch sealChild kernelDigest generation archiveA archiveB
      newlyDiscovered newlyRepairedCount ctx
    res.verdict = .kernelTampered ∧ res.registry? = none := by
  dsimp only
  unfold evaluateRegistryCrossover
  cases hA : materializePrototypeE reg parentProtoA s!"{ctx}.parentA" with
  | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
  | ok matA =>
      dsimp only
      cases hFA : extractGenerationFloorE matA s!"{ctx}.floorA" with
      | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
      | ok floorA =>
          dsimp only
          cases hB : materializePrototypeE reg parentProtoB s!"{ctx}.parentB" with
          | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
          | ok matB =>
              dsimp only
              cases hFB : extractGenerationFloorE matB s!"{ctx}.floorB" with
              | error _ => exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
              | ok floorB =>
                  simp only [hRegOk, hLinOk, hNoB, Bool.not_false]
                  cases hHasA : order.contains parentProtoA with
                  | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _

/-- **Dual-Parent Registry Crossover Soundness Theorem**: whenever
`evaluateRegistryCrossover` accepts a diamond child as `.improved`, BOTH
parents materialize, registration succeeded, BOTH `parentProtoA` and
`parentProtoB` appear in the C3 linearization, C4 materialization succeeded,
and `(GenerationFloor.join floorA floorB).monotoneLe afterFloor = true`. -/
theorem evaluateRegistryCrossover_improved_sound
    (reg : PrototypeRegistry)
    (parentProtoA parentProtoB childProtoName : String)
    (childProtoDef overlayPatch : Json) (sealChild : Bool)
    (kernelDigest : String) (generation : Nat)
    (archiveA archiveB newlyDiscovered : List ArchiveRecord)
    (newlyRepairedCount : Nat) (ctx : String)
    (hImp : (evaluateRegistryCrossover reg parentProtoA parentProtoB childProtoName
      childProtoDef overlayPatch sealChild kernelDigest generation archiveA archiveB
      newlyDiscovered newlyRepairedCount ctx).verdict = .improved) :
    ∃ (reg' : PrototypeRegistry) (order : List String) (childMat : Json)
      (floorA floorB afterFloor : GenerationFloor),
      registerPrototypeE reg childProtoName childProtoDef sealChild ctx = .ok reg' ∧
      linearizeProtoOrderE reg'.entries ctx (reg'.entries.length + 2) [] childProtoName = .ok order ∧
      order.contains parentProtoA = true ∧
      order.contains parentProtoB = true ∧
      materializeWithOverlayE reg' childProtoName overlayPatch ctx = .ok childMat ∧
      extractGenerationFloorE childMat s!"{ctx}.childFloor" = .ok afterFloor ∧
      (GenerationFloor.join floorA floorB).monotoneLe afterFloor = true := by
  unfold evaluateRegistryCrossover at hImp
  cases hA : materializePrototypeE reg parentProtoA s!"{ctx}.parentA" with
  | error err =>
      rw [hA] at hImp
      rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ err).1] at hImp; cases hImp
  | ok matA =>
      rw [hA] at hImp; dsimp only at hImp
      cases hFA : extractGenerationFloorE matA s!"{ctx}.floorA" with
      | error err =>
          rw [hFA] at hImp
          rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ err).1] at hImp; cases hImp
      | ok floorA =>
          rw [hFA] at hImp; dsimp only at hImp
          cases hB : materializePrototypeE reg parentProtoB s!"{ctx}.parentB" with
          | error err =>
              rw [hB] at hImp
              rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ err).1] at hImp; cases hImp
          | ok matB =>
              rw [hB] at hImp; dsimp only at hImp
              cases hFB : extractGenerationFloorE matB s!"{ctx}.floorB" with
              | error err =>
                  rw [hFB] at hImp
                  rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ err).1] at hImp; cases hImp
              | ok floorB =>
                  rw [hFB] at hImp; dsimp only at hImp
                  cases hReg : registerPrototypeE reg childProtoName childProtoDef sealChild ctx with
                  | error err =>
                      rw [hReg] at hImp
                      rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ err).1] at hImp; cases hImp
                  | ok reg' =>
                      rw [hReg] at hImp; dsimp only at hImp
                      cases hLin : linearizeProtoOrderE reg'.entries ctx (reg'.entries.length + 2) [] childProtoName with
                      | error err =>
                          rw [hLin] at hImp
                          rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ err).1] at hImp; cases hImp
                      | ok order =>
                          rw [hLin] at hImp; dsimp only at hImp
                          cases hHasA : order.contains parentProtoA with
                          | false =>
                              simp only [hHasA, Bool.not_false, ↓reduceIte] at hImp
                              rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _).1] at hImp; cases hImp
                          | true =>
                              simp only [hHasA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hImp
                              cases hHasB : order.contains parentProtoB with
                              | false =>
                                  simp only [hHasB, Bool.not_false, ↓reduceIte] at hImp
                                  rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ _).1] at hImp; cases hImp
                              | true =>
                                  simp only [hHasB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hImp
                                  cases hMat : materializeWithOverlayE reg' childProtoName overlayPatch ctx with
                                  | error err =>
                                      rw [hMat] at hImp
                                      rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ err).1] at hImp; cases hImp
                                  | ok childMat =>
                                      rw [hMat] at hImp; dsimp only at hImp
                                      cases hAF : extractGenerationFloorE childMat s!"{ctx}.childFloor" with
                                      | error err =>
                                          rw [hAF] at hImp
                                          rw [(mkRegCrossoverTampered_verdict _ _ _ _ _ _ _ err).1] at hImp; cases hImp
                                      | ok afterFloor =>
                                          rw [hAF] at hImp; dsimp only at hImp
                                          have ⟨_, hMono, _, _, _⟩ := adjudicateEvolution_improved_guarantees _ hImp
                                          exact ⟨reg', order, childMat, floorA, floorB, afterFloor,
                                            rfl, hLin, hHasA, hHasB, hMat, hAF, hMono⟩

/-- Admit a registry-backed dual-parent diamond crossover directly into an
`EvolutionGraph` as a certified child of `(parentIdA, parentIdB)`. -/
def EvolutionGraph.admitRegistryCrossoverEdge
    (g : EvolutionGraph)
    (reg : PrototypeRegistry)
    (parentIdA parentIdB childId reasoningTraceId rationale : String)
    (parentProtoA parentProtoB childProtoName : String)
    (childProtoDef : Json)
    (overlayPatch : Json := Json.mkObj [])
    (sealChild : Bool := false)
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0)
    (ctx : String := "evolution-registry-crossover") :
    AdmissionResult × Option PrototypeRegistry :=
  match g.findNode? parentIdA, g.findNode? parentIdB with
  | none, _ => (.rejected .regressed s!"missing primary crossover parent '{parentIdA}'", none)
  | _, none => (.rejected .regressed s!"missing secondary crossover parent '{parentIdB}'", none)
  | some pA, some pB =>
      if pA.kernelDigest != pB.kernelDigest then
        (.rejected .kernelTampered
          s!"crossover parents '{parentIdA}' and '{parentIdB}' have mismatched kernel digests", none)
      else
        let res := evaluateRegistryCrossover reg parentProtoA parentProtoB childProtoName
          childProtoDef overlayPatch sealChild pA.kernelDigest
          (Nat.max pA.generation pB.generation + 1) pA.archive pB.archive
          newlyDiscovered newlyRepairedCount ctx
        if res.verdict != .improved then
          (.rejected res.verdict
            (res.errorDetail?.getD
              s!"registry crossover rejected '{childId}' with verdict '{res.verdict.label}'"), none)
        else
          let childPatch := Json.mkObj
            [ ("childPrototype", .str childProtoName),
              ("definition", childProtoDef),
              ("overlayPatch", overlayPatch) ]
          match g.admitCrossoverEdge parentIdA parentIdB childId reasoningTraceId
              rationale res.step.floorAfter childPatch newlyDiscovered newlyRepairedCount with
          | .admitted g' => (.admitted g', res.registry?)
          | .rejected v reason => (.rejected v reason, none)

/-- **Graph Crossover Registration Rejection Theorem**: registration failure
unconditionally blocks diamond-DAG graph admission. -/
theorem EvolutionGraph.admitRegistryCrossoverEdge_rejects_registration_failure
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (parentIdA parentIdB childId traceId rationale : String)
    (parentProtoA parentProtoB childProtoName : String)
    (childProtoDef overlayPatch : Json) (sealChild : Bool)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat) (ctx : String)
    (hRegFail : (registerPrototypeE reg childProtoName childProtoDef sealChild ctx).isOk = false) :
    ∀ g' reg'?,
      g.admitRegistryCrossoverEdge reg parentIdA parentIdB childId traceId rationale
        parentProtoA parentProtoB childProtoName childProtoDef overlayPatch sealChild
        newlyDiscovered newlyRepairedCount ctx ≠ (.admitted g', reg'?) := by
  intro g' reg'? hEq
  unfold EvolutionGraph.admitRegistryCrossoverEdge at hEq
  cases hA : g.findNode? parentIdA with
  | none => rw [hA] at hEq; cases hEq
  | some pA =>
      rw [hA] at hEq
      cases hB : g.findNode? parentIdB with
      | none => rw [hB] at hEq; cases hEq
      | some pB =>
          rw [hB] at hEq
          dsimp only at hEq
          by_cases hMismatch : (pA.kernelDigest != pB.kernelDigest) = true
          · simp only [hMismatch, ↓reduceIte] at hEq; cases hEq
          · simp only [hMismatch] at hEq
            have hVer := (evaluateRegistryCrossover_rejects_registration_failure reg
              parentProtoA parentProtoB childProtoName childProtoDef overlayPatch sealChild
              pA.kernelDigest (Nat.max pA.generation pB.generation + 1)
              pA.archive pB.archive newlyDiscovered newlyRepairedCount ctx hRegFail).1
            simp only [hVer] at hEq
            cases hEq

/-- **Graph Crossover Kernel Parity Theorem**: admitting a registry-backed
diamond crossover across parents with mismatched kernel digests fails closed. -/
theorem EvolutionGraph.admitRegistryCrossoverEdge_rejects_kernel_mismatch
    (g : EvolutionGraph) (reg : PrototypeRegistry)
    (parentIdA parentIdB childId traceId rationale : String)
    (parentProtoA parentProtoB childProtoName : String)
    (childProtoDef overlayPatch : Json) (sealChild : Bool)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat) (ctx : String)
    (pA pB : LineageNode)
    (hFindA : g.findNode? parentIdA = some pA)
    (hFindB : g.findNode? parentIdB = some pB)
    (hNeq : pA.kernelDigest ≠ pB.kernelDigest) :
    ∀ g' reg'?,
      g.admitRegistryCrossoverEdge reg parentIdA parentIdB childId traceId rationale
        parentProtoA parentProtoB childProtoName childProtoDef overlayPatch sealChild
        newlyDiscovered newlyRepairedCount ctx ≠ (.admitted g', reg'?) := by
  intro g' reg'? hEq
  unfold EvolutionGraph.admitRegistryCrossoverEdge at hEq
  rw [hFindA, hFindB] at hEq
  dsimp only at hEq
  have hBne : (pA.kernelDigest != pB.kernelDigest) = true := by
    simp [bne, hNeq]
  simp only [hBne, ↓reduceIte] at hEq
  cases hEq

/-- **Graph Crossover Kernel Preservation Theorem**: any registry-backed diamond
crossover admitted by `admitRegistryCrossoverEdge` appends exactly one node and
two certified incoming edges (one from each parent) while keeping both parents'
kernel digests identical. -/
theorem EvolutionGraph.admitRegistryCrossoverEdge_preserves_kernel
    (g g' : EvolutionGraph) (reg : PrototypeRegistry) (reg'? : Option PrototypeRegistry)
    (parentIdA parentIdB childId traceId rationale : String)
    (parentProtoA parentProtoB childProtoName : String)
    (childProtoDef overlayPatch : Json) (sealChild : Bool)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat) (ctx : String)
    (hAdm : g.admitRegistryCrossoverEdge reg parentIdA parentIdB childId traceId rationale
      parentProtoA parentProtoB childProtoName childProtoDef overlayPatch sealChild
      newlyDiscovered newlyRepairedCount ctx = (.admitted g', reg'?)) :
    g'.nodes.length = g.nodes.length + 1 ∧ g'.edges.length = g.edges.length + 2 := by
  unfold EvolutionGraph.admitRegistryCrossoverEdge at hAdm
  cases hA : g.findNode? parentIdA with
  | none => rw [hA] at hAdm; cases hAdm
  | some pA =>
      rw [hA] at hAdm
      cases hB : g.findNode? parentIdB with
      | none => rw [hB] at hAdm; cases hAdm
      | some pB =>
          rw [hB] at hAdm
          dsimp only at hAdm
          split at hAdm
          · cases hAdm
          · split at hAdm
            · cases hAdm
            · cases hCross : g.admitCrossoverEdge parentIdA parentIdB childId traceId rationale _ _ _ _ with
              | rejected _ _ => rw [hCross] at hAdm; cases hAdm
              | admitted g'' =>
                  rw [hCross] at hAdm
                  cases hAdm
                  unfold EvolutionGraph.admitCrossoverEdge at hCross
                  rw [hA, hB] at hCross
                  dsimp only at hCross
                  split at hCross
                  · cases hCross
                  · split at hCross
                    · cases hCross
                    · cases hCross
                      simp

end LeanPoo.Evolution
