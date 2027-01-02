/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Join-Semilattice Branch Recombination & Certified Multi-Axis Pareto Frontier
  (`LeanPoo.Evolution.Frontier`).

  Pure declarative algebraic layer over `LeanPoo.Evolution.Graph` (no loop
  controller, no selection heuristic, no stopping policy):

  1. **Join-Semilattice on `GenerationFloor`**:
     - `GenerationFloor.join`: componentwise `Nat.max` + deduplicated union of
       `requiredPrototypes`.
     - Constructive Lean 4 kernel theorems: `join_ge_left`, `join_ge_right`,
       `join_least_upper_bound`, `monotoneLe_strictlyStronger_trans`.
  2. **Shadow-Free Certified Archive Union (`archiveUnion`)**:
     - Deduplicates only exact `ArchiveRecord` equality so a passing record
       from one parent can NEVER mask a regressed record sharing the same
       `defectId` in the other parent (`allPriorPreserved_archiveUnion_iff`).
  3. **Certified Diamond-DAG Crossover (`EvolutionGraph.admitCrossoverEdge`)**:
     - Recombines two certified parents `(parentA, parentB)` into a child
       provably dominating BOTH parents' floors and preserving BOTH parents'
       defect archives (`admitCrossoverEdge_rejects_kernel_mismatch`,
       `admitCrossoverEdge_dominates_both_parents`).
  4. **Certified Multi-Axis Pareto Frontier**:
     - `GenerationMetrics`, strict partial order `paretoDominates`
       (`paretoDominates_irrefl`, `paretoDominates_trans`,
       `paretoDominates_asymm`), and fail-closed `certifiedParetoFrontier`
       (`certifiedParetoFrontier_empty_when_uncertified`,
       `certifiedParetoFrontier_undominated`).

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Evolution.Graph

namespace LeanPoo.Evolution

open Lean (Json)

/-! ## 1. Join-Semilattice on `GenerationFloor` -/

/-- Order-preserving deduplicated append of two string lists. -/
def dedupAppend (xs ys : List String) : List String :=
  xs ++ ys.filter fun p => !xs.contains p

private theorem mem_dedupAppend_left {xs ys : List String} {p : String}
    (h : p ∈ xs) : p ∈ dedupAppend xs ys :=
  List.mem_append_left _ h

private theorem mem_dedupAppend_right {xs ys : List String} {p : String}
    (h : p ∈ ys) : p ∈ dedupAppend xs ys := by
  unfold dedupAppend
  by_cases hX : p ∈ xs
  · exact List.mem_append_left _ hX
  · apply List.mem_append_right
    exact List.mem_filter.mpr ⟨h, by simp [hX]⟩

private theorem mem_dedupAppend_iff {xs ys : List String} {p : String} :
    p ∈ dedupAppend xs ys ↔ p ∈ xs ∨ p ∈ ys := by
  constructor
  · intro h
    unfold dedupAppend at h
    rcases List.mem_append.mp h with hX | hF
    · exact Or.inl hX
    · exact Or.inr (List.mem_filter.mp hF).1
  · intro h
    rcases h with hX | hY
    · exact mem_dedupAppend_left hX
    · exact mem_dedupAppend_right hY

/-- Least upper bound (join) of two JSON-POO `GenerationFloor`s: componentwise
`max` over numeric bounds and deduplicated union over `requiredPrototypes`. -/
def GenerationFloor.join (a b : GenerationFloor) : GenerationFloor :=
  { minDepth := Nat.max a.minDepth b.minDepth
    minExpanded := Nat.max a.minExpanded b.minExpanded
    minHeldOut := Nat.max a.minHeldOut b.minHeldOut
    requiredPrototypes := dedupAppend a.requiredPrototypes b.requiredPrototypes }

/-- **Left Upper-Bound Theorem**: `a ≤ a.join b`. -/
theorem GenerationFloor.join_ge_left (a b : GenerationFloor) :
    a.monotoneLe (a.join b) = true := by
  unfold monotoneLe join
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩, Nat.le_max_left _ _⟩, ?_⟩
  intro p hMem
  exact List.contains_iff_mem.mpr (mem_dedupAppend_left hMem)

/-- **Right Upper-Bound Theorem**: `b ≤ a.join b`. -/
theorem GenerationFloor.join_ge_right (a b : GenerationFloor) :
    b.monotoneLe (a.join b) = true := by
  unfold monotoneLe join
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩, Nat.le_max_right _ _⟩, ?_⟩
  intro p hMem
  exact List.contains_iff_mem.mpr (mem_dedupAppend_right hMem)

/-- **Least Upper-Bound Theorem**: if `c` dominates both `a` and `b`, then `c`
dominates `a.join b`. -/
theorem GenerationFloor.join_least_upper_bound {a b c : GenerationFloor}
    (hac : a.monotoneLe c = true) (hbc : b.monotoneLe c = true) :
    (a.join b).monotoneLe c = true := by
  unfold monotoneLe at hac hbc ⊢
  unfold join
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hac hbc ⊢
  rcases hac with ⟨⟨⟨hd1, he1⟩, hh1⟩, hp1⟩
  rcases hbc with ⟨⟨⟨hd2, he2⟩, hh2⟩, hp2⟩
  refine ⟨⟨⟨Nat.max_le.mpr ⟨hd1, hd2⟩, Nat.max_le.mpr ⟨he1, he2⟩⟩,
           Nat.max_le.mpr ⟨hh1, hh2⟩⟩, ?_⟩
  intro p hMem
  rcases mem_dedupAppend_iff.mp hMem with hA | hB
  · exact hp1 p hA
  · exact hp2 p hB

/-- Monotonicity composes with strict strengthening: if `a ≤ b` and `b < c`,
then `a < c`. -/
theorem GenerationFloor.monotoneLe_strictlyStronger_trans {a b c : GenerationFloor}
    (hab : a.monotoneLe b = true) (hbc : b.strictlyStronger c = true) :
    a.strictlyStronger c = true := by
  unfold strictlyStronger at hbc ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hbc ⊢
  rcases hbc with ⟨hMonoBC, hStrict⟩
  refine ⟨GenerationFloor.monotoneLe_trans hab hMonoBC, ?_⟩
  unfold monotoneLe at hab
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hab
  rcases hab with ⟨⟨⟨hdAB, heAB⟩, hhAB⟩, hpAB⟩
  rcases hStrict with ((hd | he) | hh) | ⟨p, hMemC, hNotB⟩
  · exact Or.inl (Or.inl (Or.inl (Nat.lt_of_le_of_lt hdAB hd)))
  · exact Or.inl (Or.inl (Or.inr (Nat.lt_of_le_of_lt heAB he)))
  · exact Or.inl (Or.inr (Nat.lt_of_le_of_lt hhAB hh))
  · refine Or.inr ⟨p, hMemC, ?_⟩
    by_cases hInA : a.requiredPrototypes.contains p = true
    · have hMemA : p ∈ a.requiredPrototypes := List.contains_iff_mem.mp hInA
      have hInB := hpAB p hMemA
      rw [hInB] at hNotB
      cases hNotB
    · cases hC : a.requiredPrototypes.contains p with
      | false => rfl
      | true => exact False.elim (hInA hC)

/-! ## 2. Shadow-Free Certified Archive Union -/

/-- Exact-equality deduplicated union of two defect archives. Never deduplicates
by `defectId` alone so a passing record from one parent cannot mask a regressed
record from the other parent. -/
def archiveUnion (xs ys : List ArchiveRecord) : List ArchiveRecord :=
  xs ++ ys.filter fun r => !xs.contains r

/-- **Shadow-Free Archive Preservation Theorem**: the recombined archive is
preserved iff BOTH parents' archives are independently preserved. -/
theorem allPriorPreserved_archiveUnion_iff (xs ys : List ArchiveRecord) :
    allPriorPreserved (archiveUnion xs ys) = true ↔
    allPriorPreserved xs = true ∧ allPriorPreserved ys = true := by
  unfold allPriorPreserved archiveUnion
  simp only [List.all_eq_true]
  constructor
  · intro hAll
    refine ⟨?_, ?_⟩
    · intro r hX
      exact hAll r (List.mem_append_left _ hX)
    · intro r hY
      by_cases hX : r ∈ xs
      · exact hAll r (List.mem_append_left _ hX)
      · apply hAll r
        apply List.mem_append_right
        exact List.mem_filter.mpr ⟨hY, by simp [hX]⟩
  · rintro ⟨hXs, hYs⟩ r hMem
    rcases List.mem_append.mp hMem with hX | hF
    · exact hXs r hX
    · exact hYs r (List.mem_filter.mp hF).1

/-! ## 3. Certified Dual-Parent Branch Recombination (Crossover) -/

/-- Attempt to admit a certified diamond-DAG branch recombination (crossover)
combining two parent lineage nodes `(parentAId, parentBId)` into `childId`.
Enforces identical kernel digests, floor domination over `parentA.floor.join
parentB.floor`, and shadow-free preservation of both parents' defect archives. -/
def EvolutionGraph.admitCrossoverEdge
    (g : EvolutionGraph)
    (parentAId parentBId childId reasoningTraceId rationale : String)
    (floorAfter : GenerationFloor)
    (overlayPatch : Json := Json.mkObj [])
    (newlyDiscovered : List ArchiveRecord := [])
    (newlyRepairedCount : Nat := 0) : AdmissionResult :=
  match g.findNode? parentAId, g.findNode? parentBId with
  | none, _ => .rejected .regressed s!"missing crossover parent A '{parentAId}'"
  | _, none => .rejected .regressed s!"missing crossover parent B '{parentBId}'"
  | some parentA, some parentB =>
      if (g.findNode? childId).isSome then
        .rejected .unchanged s!"duplicate lineage node '{childId}'"
      else if parentA.kernelDigest != parentB.kernelDigest then
        .rejected .kernelTampered
          s!"crossover kernel digest mismatch between '{parentAId}' and '{parentBId}'"
      else
        let joinedFloor := parentA.floor.join parentB.floor
        let joinedArchive := archiveUnion parentA.archive parentB.archive
        let childGen := Nat.max parentA.generation parentB.generation + 1
        let step : EvolutionStep :=
          { generation := childGen
            boundary :=
              { kernelDigestBefore := parentA.kernelDigest
                kernelDigestAfter := parentA.kernelDigest
                sealedConstraintsPreserved := true }
            floorBefore := joinedFloor
            floorAfter := floorAfter
            priorArchive := joinedArchive
            newlyDiscovered := newlyDiscovered
            newlyRepairedCount := newlyRepairedCount }
        let v := adjudicateEvolution step
        if v != .improved then
          .rejected v s!"crossover ratchet rejected '{childId}' with verdict '{v.label}'"
        else
          let child : LineageNode :=
            { nodeId := childId
              parentId? := some parentA.nodeId
              secondaryParentId? := some parentB.nodeId
              generation := childGen
              reasoningTraceId := reasoningTraceId
              kernelDigest := parentA.kernelDigest
              floor := floorAfter
              overlayPatch := overlayPatch
              archive := archiveUnion joinedArchive newlyDiscovered }
          let edgeA : LineageEdge :=
            { fromId := parentA.nodeId
              toId := childId
              rationale := s!"[crossover:left] {rationale}"
              step := { step with floorBefore := parentA.floor } }
          let edgeB : LineageEdge :=
            { fromId := parentB.nodeId
              toId := childId
              rationale := s!"[crossover:right] {rationale}"
              step := { step with floorBefore := parentB.floor } }
          .admitted
            { g with
              nodes := g.nodes ++ [child]
              edges := g.edges ++ [edgeA, edgeB] }

/-- **Crossover Kernel-Mismatch Guard Theorem**: recombining two parents with
different immutable kernel digests is unconditionally rejected. -/
theorem admitCrossoverEdge_rejects_kernel_mismatch
    (g : EvolutionGraph)
    (parentAId parentBId childId reasoningTraceId rationale : String)
    (parentA parentB : LineageNode)
    (floorAfter : GenerationFloor) (overlayPatch : Json)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat)
    (hA : g.findNode? parentAId = some parentA)
    (hB : g.findNode? parentBId = some parentB)
    (hNe : parentA.kernelDigest ≠ parentB.kernelDigest) :
    ∀ g', g.admitCrossoverEdge parentAId parentBId childId reasoningTraceId
      rationale floorAfter overlayPatch newlyDiscovered newlyRepairedCount ≠ .admitted g' := by
  intro g' hAdm
  unfold EvolutionGraph.admitCrossoverEdge at hAdm
  rw [hA, hB] at hAdm
  dsimp only at hAdm
  split at hAdm
  · cases hAdm
  · have hBne : (parentA.kernelDigest != parentB.kernelDigest) = true := by
      simp [bne_iff_ne, hNe]
    simp [hBne] at hAdm

/-- **Crossover Dual-Parent Dominance Theorem**: whenever `admitCrossoverEdge`
admits a recombined child, BOTH parents share the exact immutable kernel digest,
`floorAfter` dominates BOTH `parentA.floor` and `parentB.floor`, and BOTH
parents' certified defect archives are preserved without regression. -/
theorem admitCrossoverEdge_dominates_both_parents
    (g g' : EvolutionGraph)
    (parentAId parentBId childId reasoningTraceId rationale : String)
    (parentA parentB : LineageNode)
    (floorAfter : GenerationFloor) (overlayPatch : Json)
    (newlyDiscovered : List ArchiveRecord) (newlyRepairedCount : Nat)
    (hA : g.findNode? parentAId = some parentA)
    (hB : g.findNode? parentBId = some parentB)
    (hAdm : g.admitCrossoverEdge parentAId parentBId childId reasoningTraceId
      rationale floorAfter overlayPatch newlyDiscovered newlyRepairedCount = .admitted g') :
    parentA.kernelDigest = parentB.kernelDigest ∧
    parentA.floor.monotoneLe floorAfter = true ∧
    parentB.floor.monotoneLe floorAfter = true ∧
    allPriorPreserved parentA.archive = true ∧
    allPriorPreserved parentB.archive = true := by
  unfold EvolutionGraph.admitCrossoverEdge at hAdm
  rw [hA, hB] at hAdm
  dsimp only at hAdm
  split at hAdm
  · cases hAdm
  · split at hAdm
    · cases hAdm
    · rename_i _ hDigNotBne
      have hDigEq : parentA.kernelDigest = parentB.kernelDigest := by
        simpa [bne_iff_ne] using hDigNotBne
      split at hAdm
      · cases hAdm
      · rename_i hVerNotBne
        have hImp : adjudicateEvolution
            { generation := Nat.max parentA.generation parentB.generation + 1
              boundary :=
                { kernelDigestBefore := parentA.kernelDigest
                  kernelDigestAfter := parentA.kernelDigest
                  sealedConstraintsPreserved := true }
              floorBefore := parentA.floor.join parentB.floor
              floorAfter := floorAfter
              priorArchive := archiveUnion parentA.archive parentB.archive
              newlyDiscovered := newlyDiscovered
              newlyRepairedCount := newlyRepairedCount } = .improved := by
          simpa [bne_iff_ne] using hVerNotBne
        have ⟨_, hMonoJoin, hPriorUnion, _, _⟩ :=
          adjudicateEvolution_improved_guarantees _ hImp
        have ⟨hPriorA, hPriorB⟩ :=
          (allPriorPreserved_archiveUnion_iff parentA.archive parentB.archive).mp hPriorUnion
        exact ⟨hDigEq,
          GenerationFloor.monotoneLe_trans (GenerationFloor.join_ge_left _ _) hMonoJoin,
          GenerationFloor.monotoneLe_trans (GenerationFloor.join_ge_right _ _) hMonoJoin,
          hPriorA, hPriorB⟩

/-! ## 4. Multi-Axis Verified Pareto Frontier Projection -/

/-- Orthogonal verification-strength metrics extracted from a `LineageNode`,
preventing single-scalar Goodharting across competing verification axes. -/
structure GenerationMetrics where
  minDepth : Nat
  minExpanded : Nat
  minHeldOut : Nat
  prototypeCount : Nat
  certifiedArchiveCount : Nat
  deriving DecidableEq, Repr

/-- Extract orthogonal verification-strength metrics from a `LineageNode`. -/
def LineageNode.metrics (n : LineageNode) : GenerationMetrics :=
  { minDepth := n.floor.minDepth
    minExpanded := n.floor.minExpanded
    minHeldOut := n.floor.minHeldOut
    prototypeCount := n.floor.requiredPrototypes.eraseDups.length
    certifiedArchiveCount :=
      (n.archive.filter fun r => r.kernelCertified && r.eliminatedAfter).length }

/-- Componentwise weak dominance (`a ≥ b` on all five verification axes). -/
def GenerationMetrics.weaklyDominates (a b : GenerationMetrics) : Bool :=
  decide (b.minDepth ≤ a.minDepth) &&
  decide (b.minExpanded ≤ a.minExpanded) &&
  decide (b.minHeldOut ≤ a.minHeldOut) &&
  decide (b.prototypeCount ≤ a.prototypeCount) &&
  decide (b.certifiedArchiveCount ≤ a.certifiedArchiveCount)

/-- Strict multi-axis Pareto dominance (`a ≥ b` everywhere and `a > b` on at
least one verification axis). -/
def GenerationMetrics.paretoDominates (a b : GenerationMetrics) : Bool :=
  a.weaklyDominates b &&
  (decide (b.minDepth < a.minDepth) ||
   decide (b.minExpanded < a.minExpanded) ||
   decide (b.minHeldOut < a.minHeldOut) ||
   decide (b.prototypeCount < a.prototypeCount) ||
   decide (b.certifiedArchiveCount < a.certifiedArchiveCount))

theorem GenerationMetrics.paretoDominates_irrefl (a : GenerationMetrics) :
    a.paretoDominates a = false := by
  unfold paretoDominates weaklyDominates
  simp

theorem GenerationMetrics.paretoDominates_trans {a b c : GenerationMetrics}
    (hab : a.paretoDominates b = true) (hbc : b.paretoDominates c = true) :
    a.paretoDominates c = true := by
  unfold paretoDominates weaklyDominates at hab hbc ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with ⟨⟨⟨⟨⟨hd1, he1⟩, hh1⟩, hp1⟩, ha1⟩, hStrict1⟩
  rcases hbc with ⟨⟨⟨⟨⟨hd2, he2⟩, hh2⟩, hp2⟩, ha2⟩, _⟩
  refine ⟨⟨⟨⟨⟨Nat.le_trans hd2 hd1, Nat.le_trans he2 he1⟩, Nat.le_trans hh2 hh1⟩,
            Nat.le_trans hp2 hp1⟩, Nat.le_trans ha2 ha1⟩, ?_⟩
  rcases hStrict1 with (((h | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Nat.lt_of_le_of_lt hd2 h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Nat.lt_of_le_of_lt he2 h))))
  · exact Or.inl (Or.inl (Or.inr (Nat.lt_of_le_of_lt hh2 h)))
  · exact Or.inl (Or.inr (Nat.lt_of_le_of_lt hp2 h))
  · exact Or.inr (Nat.lt_of_le_of_lt ha2 h)

theorem GenerationMetrics.paretoDominates_asymm {a b : GenerationMetrics}
    (hab : a.paretoDominates b = true) :
    b.paretoDominates a = false := by
  cases hba : b.paretoDominates a with
  | false => rfl
  | true =>
      have hSelf := paretoDominates_trans hab hba
      rw [paretoDominates_irrefl] at hSelf
      cases hSelf

/-- Fail-closed certified Pareto frontier projection over an `EvolutionGraph`.
Returns `[]` whenever any edge in `g` fails kernel certification; otherwise
returns every node that is not strictly Pareto-dominated by any other node in
`g`. External reasoning engines choose which frontier nodes to expand or
recombine next. -/
def EvolutionGraph.certifiedParetoFrontier (g : EvolutionGraph) : List LineageNode :=
  if !g.allEdgesCertified then
    []
  else
    g.nodes.filter fun n =>
      !(g.nodes.any fun m => m.metrics.paretoDominates n.metrics)

theorem certifiedParetoFrontier_empty_when_uncertified (g : EvolutionGraph)
    (hUncert : g.allEdgesCertified = false) :
    g.certifiedParetoFrontier = [] := by
  unfold EvolutionGraph.certifiedParetoFrontier
  simp [hUncert]

theorem certifiedParetoFrontier_undominated (g : EvolutionGraph)
    (n m : LineageNode)
    (hFront : n ∈ g.certifiedParetoFrontier)
    (hNode : m ∈ g.nodes) :
    m.metrics.paretoDominates n.metrics = false := by
  unfold EvolutionGraph.certifiedParetoFrontier at hFront
  cases hCert : g.allEdgesCertified with
  | false => simp [hCert] at hFront
  | true =>
      simp only [hCert, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.mem_filter, Bool.not_eq_true'] at hFront
      have hNotAny := hFront.2
      cases hDom : m.metrics.paretoDominates n.metrics with
      | false => rfl
      | true =>
          have hAny : (g.nodes.any fun x => x.metrics.paretoDominates n.metrics) = true :=
            List.any_eq_true.mpr ⟨m, hNode, hDom⟩
          rw [hAny] at hNotAny
          cases hNotAny

/-- Serialize a `GenerationMetrics` record to canonical JSON. -/
def GenerationMetrics.toJson (m : GenerationMetrics) : Json :=
  Json.mkObj
    [ ("minDepth", Lean.toJson m.minDepth),
      ("minExpanded", Lean.toJson m.minExpanded),
      ("minHeldOut", Lean.toJson m.minHeldOut),
      ("prototypeCount", Lean.toJson m.prototypeCount),
      ("certifiedArchiveCount", Lean.toJson m.certifiedArchiveCount) ]

end LeanPoo.Evolution
