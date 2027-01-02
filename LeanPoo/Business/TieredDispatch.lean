/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Prioritized Tiered Dispatch, Anti-Shadowing & Track Cost Monotonicity
  (`LeanPoo.Business.TieredDispatch`).

  Formalizes prioritized multi-tier dispatch tables (e.g. specialized compiler
  backends, cached execution tiers, or hardware-accelerated schedulers) where:
  1. **Anti-Shadowing**: every invocation profile declaring an expected
     preferred specialization tier MUST resolve to an admitted preferred tier
     under Scheme-MOP priority dispatch rather than silently falling through to
     a degraded or fallback tier due to orthogonal feature/environment guards.
  2. **Track Cost Monotonicity**: for every declared `(targetProfile,
     baselineProfile)` cost ordering constraint, the resolved tier cost of
     `targetProfile` MUST NOT strictly exceed that of `baselineProfile`.

  Provides:
  - Scheme-MOP CLOS short-form generic dispatch (`SimpleGeneric.effective` with
    short-circuiting `firstSomeTierPolicy`) over prioritized `DispatchTier`s.
  - Kernel-proved refinement (`evalMop_eq_find?`), anti-shadowing completeness
    (`shadowedProfiles_nil_iff`), and cost-monotonicity completeness
    (`costViolations_nil_iff`) with constructive refutation witnesses.
  - MOP `Proto` mixins, runnable Quint compiler (`toQntSpec`), and automatic
    red-team mutants (`deriveRedTeamMutants`) for Zero-CLI Rust FFI testing.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Business.LockFreeSlot

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Object.MethodCombination
open LeanPoo.Quint

set_option genSizeOf false
set_option genInjectivity false

/-! ## 1. Prioritized Multi-Tier Dispatch Policy Model -/

/-- One prioritized execution tier in a multi-tier dispatch table. -/
structure DispatchTier where
  name : String
  preferred : Bool
  cost : Nat
  requiredAttrs : List (String × String) := []
  forbiddenAttrs : List (String × String) := []
  deriving BEq, Repr

/-- One target invocation profile with declared `(key, value)` attributes. -/
structure DispatchProfile where
  name : String
  track : String := "default"
  attrs : List (String × String) := []
  expectPreferred : Bool := true
  deriving BEq, Repr

/-- Constructive witness that a profile expecting a preferred tier was silently
shadowed onto a non-preferred tier or the fallback tier. -/
structure ShadowedProfileWitness where
  profileName : String
  selectedTier : String
  selectedCost : Nat
  deriving BEq, Repr

/-- Constructive witness that a declared ordered track comparison violated cost
monotonicity (`targetCost > baselineCost`). -/
structure CostMonotonicityWitness where
  targetProfile : String
  targetTier : String
  targetCost : Nat
  baselineProfile : String
  baselineTier : String
  baselineCost : Nat
  deriving BEq, Repr

/-- Prioritized tiered dispatch policy with fallback tier and track cost
monotonicity constraints `(targetProfileName, baselineProfileName)`. -/
structure TieredDispatchPolicy where
  name : String
  tiers : List DispatchTier
  fallbackTier : String := "fallback"
  fallbackCost : Nat := 100
  profiles : List DispatchProfile
  costOrderConstraints : List (String × String) := []
  deriving BEq, Repr

def DispatchProfile.hasAttr (p : DispatchProfile) (k v : String) : Bool :=
  p.attrs.any fun kv => kv.1 == k && kv.2 == v

def DispatchTier.admits (t : DispatchTier) (p : DispatchProfile) : Bool :=
  t.requiredAttrs.all (fun kv => p.hasAttr kv.1 kv.2) &&
  t.forbiddenAttrs.all (fun kv => !p.hasAttr kv.1 kv.2)

/-! ## 2. Scheme-MOP CLOS Short-Circuiting First-Match Dispatch -/

/-- Short-circuiting CLOS `SimplePolicy` selecting the first admitted tier. -/
def firstSomeTierPolicy :
    SimplePolicy (Option DispatchTier) (Option DispatchTier) (Option DispatchTier) where
  empty := none
  first := id
  step item acc := match acc with | some _ => acc | none => item
  stop := Option.isSome
  finish := id

/-- Compile `TieredDispatchPolicy.tiers` into Scheme-MOP `SimpleGeneric.Methods`
evaluated in priority order under `firstSomeTierPolicy`. -/
def TieredDispatchPolicy.toMopMethods (pol : TieredDispatchPolicy) :
    SimpleGeneric.Methods DispatchProfile (Option DispatchTier) (Option DispatchTier) :=
  { around := []
    items := pol.tiers.map fun t => fun p => if t.admits p then some t else none }

/-- Evaluate prioritized tier selection through Scheme-MOP `SimpleGeneric`. -/
def TieredDispatchPolicy.evalMop (pol : TieredDispatchPolicy) (p : DispatchProfile) :
    Option DispatchTier :=
  SimpleGeneric.effective firstSomeTierPolicy pol.toMopMethods p

private theorem evalItemsTail_firstSome_some
    (p : DispatchProfile) (t : DispatchTier)
    (items : List (DispatchProfile → Option DispatchTier)) :
    SimpleGeneric.evalItemsTail firstSomeTierPolicy p (some t) items = some t := by
  cases items with
  | nil => rfl
  | cons _ _ => simp [SimpleGeneric.evalItemsTail, firstSomeTierPolicy]

private theorem evalItemsTail_firstSome_none
    (p : DispatchProfile) (tiers : List DispatchTier) :
    SimpleGeneric.evalItemsTail firstSomeTierPolicy p none
      (tiers.map fun t => fun q => if t.admits q then some t else none) =
      tiers.find? (·.admits p) := by
  induction tiers with
  | nil => rfl
  | cons t rest ih =>
      simp only [List.map_cons, SimpleGeneric.evalItemsTail, firstSomeTierPolicy,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.find?]
      cases hAdm : t.admits p with
      | true =>
          simp only [↓reduceIte]
          exact evalItemsTail_firstSome_some p t _
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih

/-- **Scheme-MOP Dispatch Refinement Theorem**: evaluating `pol.toMopMethods`
through `SimpleGeneric.effective firstSomeTierPolicy` agrees identically with
first-match priority lookup `pol.tiers.find? (·.admits p)` for every policy and
every invocation profile. -/
theorem TieredDispatchPolicy.evalMop_eq_find? (pol : TieredDispatchPolicy)
    (p : DispatchProfile) :
    pol.evalMop p = pol.tiers.find? (·.admits p) := by
  unfold TieredDispatchPolicy.evalMop TieredDispatchPolicy.toMopMethods
  unfold SimpleGeneric.effective Generic.callChain SimpleGeneric.evalItems
  simp only [List.foldr_nil]
  cases hT : pol.tiers with
  | nil => rfl
  | cons t rest =>
      simp only [List.map_cons, List.find?]
      cases hAdm : t.admits p with
      | true =>
          change SimpleGeneric.evalItemsTail firstSomeTierPolicy p (some t) _ = some t
          exact evalItemsTail_firstSome_some p t _
      | false =>
          change SimpleGeneric.evalItemsTail firstSomeTierPolicy p none
              (rest.map fun t q => if t.admits q then some t else none) =
            rest.find? (·.admits p)
          exact evalItemsTail_firstSome_none p rest

def TieredDispatchPolicy.selectedTierName (pol : TieredDispatchPolicy)
    (p : DispatchProfile) : String :=
  match pol.evalMop p with
  | some t => t.name
  | none => pol.fallbackTier

def TieredDispatchPolicy.selectedIsPreferred (pol : TieredDispatchPolicy)
    (p : DispatchProfile) : Bool :=
  match pol.evalMop p with
  | some t => t.preferred
  | none => false

def TieredDispatchPolicy.effectiveCost (pol : TieredDispatchPolicy)
    (p : DispatchProfile) : Nat :=
  match pol.evalMop p with
  | some t => t.cost
  | none => pol.fallbackCost

def TieredDispatchPolicy.findProfile (pol : TieredDispatchPolicy) (name : String) :
    Option DispatchProfile :=
  pol.profiles.find? fun p => p.name == name

/-! ## 3. Anti-Shadowing & Track Cost Monotonicity Kernel Theorems -/

/-- Enumerate every profile marked `expectPreferred = true` whose Scheme-MOP
selected tier is NOT preferred (shadowed onto a degraded or fallback tier). -/
def TieredDispatchPolicy.shadowedProfiles (pol : TieredDispatchPolicy) :
    List ShadowedProfileWitness :=
  pol.profiles.filterMap fun p =>
    if p.expectPreferred && !pol.selectedIsPreferred p then
      some { profileName := p.name
             selectedTier := pol.selectedTierName p
             selectedCost := pol.effectiveCost p }
    else
      none

/-- **Anti-Shadowing Completeness Theorem**: `pol.shadowedProfiles = []` iff
every profile expecting a preferred specialization tier resolves to an admitted
tier `t` with `t.preferred = true` under Scheme-MOP dispatch. -/
theorem TieredDispatchPolicy.shadowedProfiles_nil_iff (pol : TieredDispatchPolicy) :
    pol.shadowedProfiles = [] ↔
      (∀ p ∈ pol.profiles, p.expectPreferred = true →
        ∃ t, pol.evalMop p = some t ∧ t.preferred = true) := by
  unfold TieredDispatchPolicy.shadowedProfiles
  constructor
  · intro hNil p hMem hExp
    cases hSel : pol.evalMop p with
    | none =>
        have hBad : ({ profileName := p.name, selectedTier := pol.selectedTierName p,
                       selectedCost := pol.effectiveCost p } : ShadowedProfileWitness) ∈
            pol.profiles.filterMap (fun p =>
              if p.expectPreferred && !pol.selectedIsPreferred p then
                some { profileName := p.name, selectedTier := pol.selectedTierName p,
                       selectedCost := pol.effectiveCost p }
              else none) := by
          rw [List.mem_filterMap]; refine ⟨p, hMem, ?_⟩
          simp [TieredDispatchPolicy.selectedIsPreferred, hSel, hExp]
        rw [hNil] at hBad; cases hBad
    | some t =>
        cases hPref : t.preferred with
        | true => exact ⟨t, rfl, hPref⟩
        | false =>
            have hBad : ({ profileName := p.name, selectedTier := pol.selectedTierName p,
                           selectedCost := pol.effectiveCost p } : ShadowedProfileWitness) ∈
                pol.profiles.filterMap (fun p =>
                  if p.expectPreferred && !pol.selectedIsPreferred p then
                    some { profileName := p.name, selectedTier := pol.selectedTierName p,
                           selectedCost := pol.effectiveCost p }
                  else none) := by
              rw [List.mem_filterMap]; refine ⟨p, hMem, ?_⟩
              simp [TieredDispatchPolicy.selectedIsPreferred, hSel, hExp, hPref]
            rw [hNil] at hBad; cases hBad
  · intro hAll
    rw [List.eq_nil_iff_forall_not_mem]
    intro w hMem
    rw [List.mem_filterMap] at hMem
    rcases hMem with ⟨p, hP, hSome⟩
    split at hSome
    · rename_i hCond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      rcases hAll p hP hCond.1 with ⟨t, hEval, hPref⟩
      simp only [TieredDispatchPolicy.selectedIsPreferred, hEval, hPref] at hCond
      cases hCond.2
    · cases hSome

/-- Enumerate every `(targetProfile, baselineProfile)` cost-order constraint
whose resolved target cost strictly exceeds its baseline cost. -/
def TieredDispatchPolicy.costViolations (pol : TieredDispatchPolicy) :
    List CostMonotonicityWitness :=
  pol.costOrderConstraints.filterMap fun pair =>
    match pol.findProfile pair.1, pol.findProfile pair.2 with
    | some pt, some pb =>
        let ct := pol.effectiveCost pt
        let cb := pol.effectiveCost pb
        if ct > cb then
          some { targetProfile := pt.name
                 targetTier := pol.selectedTierName pt
                 targetCost := ct
                 baselineProfile := pb.name
                 baselineTier := pol.selectedTierName pb
                 baselineCost := cb }
        else
          none
    | _, _ => none

/-- **Cost-Monotonicity Completeness Theorem**: `pol.costViolations = []` iff
for every declared `(targetName, baselineName)` constraint, the resolved target
cost is at most the baseline cost. -/
theorem TieredDispatchPolicy.costViolations_nil_iff (pol : TieredDispatchPolicy) :
    pol.costViolations = [] ↔
      (∀ pair ∈ pol.costOrderConstraints, ∀ pt pb,
        pol.findProfile pair.1 = some pt →
        pol.findProfile pair.2 = some pb →
        pol.effectiveCost pt ≤ pol.effectiveCost pb) := by
  unfold TieredDispatchPolicy.costViolations
  constructor
  · intro hNil pair hPair pt pb hPt hPb
    by_cases hLe : pol.effectiveCost pt ≤ pol.effectiveCost pb
    · exact hLe
    · have hGt : pol.effectiveCost pt > pol.effectiveCost pb := by omega
      have hBad : ({ targetProfile := pt.name, targetTier := pol.selectedTierName pt,
                     targetCost := pol.effectiveCost pt, baselineProfile := pb.name,
                     baselineTier := pol.selectedTierName pb,
                     baselineCost := pol.effectiveCost pb } : CostMonotonicityWitness) ∈
          pol.costOrderConstraints.filterMap (fun pair =>
            match pol.findProfile pair.1, pol.findProfile pair.2 with
            | some pt, some pb =>
                if pol.effectiveCost pt > pol.effectiveCost pb then
                  some { targetProfile := pt.name, targetTier := pol.selectedTierName pt,
                         targetCost := pol.effectiveCost pt, baselineProfile := pb.name,
                         baselineTier := pol.selectedTierName pb,
                         baselineCost := pol.effectiveCost pb }
                else none
            | _, _ => none) := by
        rw [List.mem_filterMap]; refine ⟨pair, hPair, ?_⟩
        simp [hPt, hPb, hGt]
      rw [hNil] at hBad; cases hBad
  · intro hAll
    rw [List.eq_nil_iff_forall_not_mem]
    intro w hMem
    rw [List.mem_filterMap] at hMem
    rcases hMem with ⟨pair, hPair, hSome⟩
    cases hPt : pol.findProfile pair.1 <;> rw [hPt] at hSome
    · cases hSome
    · rename_i pt
      cases hPb : pol.findProfile pair.2 <;> rw [hPb] at hSome
      · cases hSome
      · rename_i pb
        dsimp only at hSome
        split at hSome
        · rename_i hGt
          have hLe := hAll pair hPair pt pb hPt hPb
          omega
        · cases hSome

/-! ## 4. Scheme-MOP Proto Mixins & Quint Red-Team Compiler -/

namespace TieredDispatchPolicy

abbrev Mixin := Proto TieredDispatchPolicy TieredDispatchPolicy TieredDispatchPolicy

@[instance_reducible] def stack (mixins : List Mixin) (base : TieredDispatchPolicy) :
    TieredDispatchPolicy :=
  MOP.stackProto mixins base

@[instance_reducible] def dropTier (tierName : String) : Mixin :=
  fun _ inh => { inh with tiers := inh.tiers.filter fun t => t.name != tierName }

@[instance_reducible] def addForbiddenAttr (tierName k v : String) : Mixin :=
  fun _ inh =>
    { inh with
        tiers := inh.tiers.map fun t =>
          if t.name == tierName then
            { t with forbiddenAttrs := t.forbiddenAttrs ++ [(k, v)] }
          else t }

@[instance_reducible] def inflateTierCost (tierName : String) (extraCost : Nat) : Mixin :=
  fun _ inh =>
    { inh with
        tiers := inh.tiers.map fun t =>
          if t.name == tierName then { t with cost := t.cost + extraCost } else t }

end TieredDispatchPolicy

/-- Compile a `TieredDispatchPolicy` into a runnable Quint state machine
(`QntSpec`) via `QntSpec.stack` for Zero-CLI Rust `quint_evaluator` FFI. -/
def TieredDispatchPolicy.toQntSpec (pol : TieredDispatchPolicy)
    (moduleNameOverride : Option String := none) : QntSpec :=
  let modName := sanitizeQntIdent (moduleNameOverride.getD pol.name)
  let vars : List QntVar :=
    [ { name := "checkedCount", ty := .int, init := QntExpr.int 0 },
      { name := "shadowedDetected", ty := .bool, init := QntExpr.bool false },
      { name := "costViolationDetected", ty := .bool, init := QntExpr.bool false } ]
  let profileActs : List QntAction :=
    pol.profiles.map fun p =>
      let isShadowed := p.expectPreferred && !pol.selectedIsPreferred p
      { name := s!"dispatch_{sanitizeQntIdent p.name}"
        updates :=
          [ ("checkedCount", QntExpr.add (.var "checkedCount") (QntExpr.int 1)),
            ("shadowedDetected", QntExpr.or (.var "shadowedDetected") (QntExpr.bool isShadowed)),
            ("costViolationDetected", .var "costViolationDetected") ] }
  let compareActs : List QntAction :=
    pol.costOrderConstraints.filterMap fun pair =>
      match pol.findProfile pair.1, pol.findProfile pair.2 with
      | some pt, some pb =>
          let violated := decide (pol.effectiveCost pt > pol.effectiveCost pb)
          some
            { name := s!"compare_{sanitizeQntIdent pt.name}_vs_{sanitizeQntIdent pb.name}"
              updates :=
                [ ("checkedCount", QntExpr.add (.var "checkedCount") (QntExpr.int 1)),
                  ("shadowedDetected", .var "shadowedDetected"),
                  ("costViolationDetected",
                    QntExpr.or (.var "costViolationDetected") (QntExpr.bool violated)) ] }
      | _, _ => none
  let invs : List QntInv :=
    [ { name := "no_tier_shadowing", expr := QntExpr.not (.var "shadowedDetected") },
      { name := "no_cost_monotonicity_violation", expr := QntExpr.not (.var "costViolationDetected") },
      { name := "checked_count_nonneg", expr := QntExpr.ge (.var "checkedCount") (QntExpr.int 0) } ]
  QntSpec.stack
    [ QntSpec.addVars vars,
      QntSpec.addActions (profileActs ++ compareActs),
      QntSpec.addInvariants invs ]
    (QntSpec.empty modName)

/-- Automatically derive red-team mutants via MOP `Proto` mixins:
1. Drop each active preferred tier currently handling an `expectPreferred`
   profile (simulating an orthogonal mode/env guard silently shadowing a tier);
2. Inflate the cost of the target tier in each `costOrderConstraints` pair
   above its baseline (simulating a track cost-monotonicity violation). -/
def TieredDispatchPolicy.deriveRedTeamMutants (pol : TieredDispatchPolicy) :
    List QntSpec :=
  let usedPreferredTiers :=
    pol.profiles.filterMap fun p =>
      if p.expectPreferred then
        match pol.evalMop p with
        | some t => if t.preferred then some t.name else none
        | none => none
      else none
  let uniqTiers :=
    usedPreferredTiers.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
  let dropMutants :=
    uniqTiers.filterMap fun tn =>
      let mutP := TieredDispatchPolicy.stack [TieredDispatchPolicy.dropTier tn] pol
      if mutP.shadowedProfiles.isEmpty then none
      else some (mutP.toQntSpec (some s!"{sanitizeQntIdent pol.name}_mutant_drop_{sanitizeQntIdent tn}"))
  let costMutants :=
    pol.costOrderConstraints.filterMap fun pair =>
      match pol.findProfile pair.1, pol.findProfile pair.2 with
      | some pt, some pb =>
          match pol.evalMop pt with
          | some tt =>
              let delta := (pol.effectiveCost pb + 1) - tt.cost
              let mutP := TieredDispatchPolicy.stack [TieredDispatchPolicy.inflateTierCost tt.name (max delta 1)] pol
              if mutP.costViolations.isEmpty then none
              else some (mutP.toQntSpec
                (some s!"{sanitizeQntIdent pol.name}_mutant_cost_{sanitizeQntIdent pt.name}"))
          | none => none
      | _, _ => none
  dropMutants ++ costMutants

end LeanPoo.Business
