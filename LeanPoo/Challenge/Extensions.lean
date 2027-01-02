/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open Adversarial Refutation Stage Extensions (`LeanPoo.Challenge.Extensions`).

  Provides a single, domain-scientific catalog of composable `prototypes+`
  refutation stages scheduled dynamically via JSON-POO overlays:

  1. Inductive & Liveness Refutation (`inductiveAndLivenessRegistry`):
     - `inductive-gap` (`category := "inductive-refutation"`): 1-step CTI hunt
     - `griefing-liveness` (`category := "liveness-refutation"`): progress traps
     - `assumption-stress` (`category := "assumption-refutation"`): dropped assumptions

  2. Relational, Hyperproperty, Replay & Adaptive Evolution Refutation (`relationalAndHyperpropertyRegistry`):
     - `interleaving-schedule` (`category := "concurrency-order-refutation"`)
     - `state-migration` (`category := "migration-refutation"`)
     - `isomorphic-perturbation` (`category := "equivariance-refutation"`)
     - `non-interference` (`category := "hyperproperty-refutation"`)
     - `witness-replay` (`category := "differential-replay-refutation"`)
     - `monotonic-evolution` (`category := "adaptive-rsi-ratchet"`)

  Every stage theorem is proved inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Audit

namespace LeanPoo.Challenge

open Lean (Json)

private theorem findSome?_some_of_mem_ext {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (x : α) (y : β), x ∈ xs → f x = some y →
      ∃ z, xs.findSome? f = some z
  | [], _, _, hMem, _ => by cases hMem
  | a :: xs, x, y, hMem, hFx => by
      simp only [List.findSome?]
      cases ha : f a with
      | some z => exact ⟨z, rfl⟩
      | none =>
          rcases List.mem_cons.mp hMem with rfl | hTail
          · rw [hFx] at ha; cases ha
          · exact findSome?_some_of_mem_ext f xs x y hTail hFx

/-! ## 1. Inductive, Liveness & Assumption Refutation Stages -/

/-- `inductive-gap` evaluator: hunts 1-step Counterexamples-to-Induction (CTIs)
exposing non-inductive invariants before unbounded proofs fail. -/
def evalInductiveGap (_b : Budget) (target : Target) : Verdict :=
  if target.ctiProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero CTI inductive-gap probes"
  else
    match target.ctiProbes.findSome? fun p =>
        p.search.map fun witness => (p.label, witness) with
    | some (lbl, witness) => .refuted s!"inductive-gap:{lbl}" witness
    | none =>
        .passed (Json.mkObj
          [ ("ctiProbesChecked", Lean.toJson target.ctiProbes.length),
            ("inductiveGapsFound", Lean.toJson (0 : Nat)) ])

def inductiveGapStage : Stage Target where
  name := "inductive-gap"
  category := "inductive-refutation"
  sealed := false
  run := evalInductiveGap

def inductiveGap : Mixin Target := addStage inductiveGapStage

theorem inductiveGapStage_rejects_cti
    (b : Budget) (target : Target) (p : Inductive.CtiProbe) (w : Json)
    (hMem : p ∈ target.ctiProbes) (hHit : p.search = some w) :
    (inductiveGapStage.run b target).isPassed = false := by
  unfold inductiveGapStage evalInductiveGap
  dsimp only
  cases hEmp : target.ctiProbes.isEmpty with
  | true =>
      have hNil : target.ctiProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : Inductive.CtiProbe => q.search.map fun j => (q.label, j))
        target.ctiProbes p (p.label, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- `griefing-liveness` evaluator: detects adversarial progress-blocking /
anti-starvation traps where honest actors can no longer reach mandatory goals. -/
def evalGriefingLiveness (b : Budget) (target : Target) : Verdict :=
  if target.griefingProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero adversarial griefing-liveness probes"
  else
    match target.griefingProbes.findSome? fun p =>
        (p.search b).map fun witness => (p.label, witness) with
    | some (lbl, witness) => .refuted s!"griefing-liveness:{lbl}" witness
    | none =>
        .passed (Json.mkObj
          [ ("griefingProbesChecked", Lean.toJson target.griefingProbes.length),
            ("griefingTrapsFound", Lean.toJson (0 : Nat)) ])

def griefingLivenessStage : Stage Target where
  name := "griefing-liveness"
  category := "liveness-refutation"
  sealed := false
  run := evalGriefingLiveness

def griefingLiveness : Mixin Target := addStage griefingLivenessStage

theorem griefingLivenessStage_rejects_trap
    (b : Budget) (target : Target) (p : Inductive.GriefingProbe) (w : Json)
    (hMem : p ∈ target.griefingProbes) (hHit : p.search b = some w) :
    (griefingLivenessStage.run b target).isPassed = false := by
  unfold griefingLivenessStage evalGriefingLiveness
  dsimp only
  cases hEmp : target.griefingProbes.isEmpty with
  | true =>
      have hNil : target.griefingProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : Inductive.GriefingProbe => (q.search b).map fun j => (q.label, j))
        target.griefingProbes p (p.label, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- `assumption-stress` evaluator: detects fragile designs that collapse into a
kernel-certified exploit when a declared environmental assumption is dropped. -/
def evalAssumptionStress (_b : Budget) (target : Target) : Verdict :=
  if target.assumptionStressProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero assumption-stress probes"
  else
    match target.assumptionStressProbes.findSome? fun p =>
        p.collapsedWitness?.map fun witness => (p.label, p.assumption, witness) with
    | some (lbl, asm, witness) => .refuted s!"assumption-stress:{lbl}:{asm}" witness
    | none =>
        .passed (Json.mkObj
          [ ("assumptionProbesChecked", Lean.toJson target.assumptionStressProbes.length),
            ("collapsedAssumptions", Lean.toJson (0 : Nat)) ])

def assumptionStressStage : Stage Target where
  name := "assumption-stress"
  category := "assumption-refutation"
  sealed := false
  run := evalAssumptionStress

def assumptionStress : Mixin Target := addStage assumptionStressStage

theorem assumptionStressStage_rejects_collapse
    (b : Budget) (target : Target) (p : Inductive.AssumptionStressProbe) (w : Json)
    (hMem : p ∈ target.assumptionStressProbes) (hHit : p.collapsedWitness? = some w) :
    (assumptionStressStage.run b target).isPassed = false := by
  unfold assumptionStressStage evalAssumptionStress
  dsimp only
  cases hEmp : target.assumptionStressProbes.isEmpty with
  | true =>
      have hNil : target.assumptionStressProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, asm, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : Inductive.AssumptionStressProbe => q.collapsedWitness?.map fun j => (q.label, q.assumption, j))
        target.assumptionStressProbes p (p.label, p.assumption, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-! ## 2. Relational, Equivariance & 2-Safety Hyperproperty Refutation Stages -/

/-- `interleaving-schedule` evaluator: detects adversarial action-reordering /
concurrency order-dependence divergences. -/
def evalInterleavingSchedule (_b : Budget) (target : Target) : Verdict :=
  if target.interleavingProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero interleaving-schedule probes"
  else
    match target.interleavingProbes.findSome? fun p =>
        p.search.map fun witness => (p.label, witness) with
    | some (lbl, witness) => .refuted s!"interleaving-schedule:{lbl}" witness
    | none =>
        .passed (Json.mkObj
          [ ("interleavingProbesChecked", Lean.toJson target.interleavingProbes.length),
            ("orderDivergencesFound", Lean.toJson (0 : Nat)) ])

def interleavingScheduleStage : Stage Target where
  name := "interleaving-schedule"
  category := "concurrency-order-refutation"
  sealed := false
  run := evalInterleavingSchedule

def interleavingSchedule : Mixin Target := addStage interleavingScheduleStage

theorem interleavingScheduleStage_rejects_divergence
    (b : Budget) (target : Target) (p : Relational.InterleavingProbe) (w : Json)
    (hMem : p ∈ target.interleavingProbes) (hHit : p.search = some w) :
    (interleavingScheduleStage.run b target).isPassed = false := by
  unfold interleavingScheduleStage evalInterleavingSchedule
  dsimp only
  cases hEmp : target.interleavingProbes.isEmpty with
  | true =>
      have hNil : target.interleavingProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : Relational.InterleavingProbe => q.search.map fun j => (q.label, j))
        target.interleavingProbes p (p.label, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- `state-migration` evaluator: detects cross-version state migration breakages
where valid prior-schema states violate new-schema invariants after migration. -/
def evalStateMigration (_b : Budget) (target : Target) : Verdict :=
  if target.migrationProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero state-migration probes"
  else
    match target.migrationProbes.findSome? fun p =>
        p.search.map fun witness => (p.label, witness) with
    | some (lbl, witness) => .refuted s!"state-migration:{lbl}" witness
    | none =>
        .passed (Json.mkObj
          [ ("migrationProbesChecked", Lean.toJson target.migrationProbes.length),
            ("migrationBreakagesFound", Lean.toJson (0 : Nat)) ])

def stateMigrationStage : Stage Target where
  name := "state-migration"
  category := "migration-refutation"
  sealed := false
  run := evalStateMigration

def stateMigration : Mixin Target := addStage stateMigrationStage

theorem stateMigrationStage_rejects_breakage
    (b : Budget) (target : Target) (p : Relational.StateMigrationProbe) (w : Json)
    (hMem : p ∈ target.migrationProbes) (hHit : p.search = some w) :
    (stateMigrationStage.run b target).isPassed = false := by
  unfold stateMigrationStage evalStateMigration
  dsimp only
  cases hEmp : target.migrationProbes.isEmpty with
  | true =>
      have hNil : target.migrationProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : Relational.StateMigrationProbe => q.search.map fun j => (q.label, j))
        target.migrationProbes p (p.label, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- `isomorphic-perturbation` evaluator: detects hardcoding, representation-dependent
drift, and silent-fork defensive fallbacks via semantic equivariance refutation. -/
def evalIsomorphicPerturbation (_b : Budget) (target : Target) : Verdict :=
  if target.isomorphicProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero isomorphic-perturbation probes"
  else
    match target.isomorphicProbes.findSome? fun p =>
        p.search.map fun witness => (p.label, witness) with
    | some (lbl, witness) => .refuted s!"isomorphic-perturbation:{lbl}" witness
    | none =>
        .passed (Json.mkObj
          [ ("isomorphicProbesChecked", Lean.toJson target.isomorphicProbes.length),
            ("equivarianceBreakagesFound", Lean.toJson (0 : Nat)) ])

def isomorphicPerturbationStage : Stage Target where
  name := "isomorphic-perturbation"
  category := "equivariance-refutation"
  sealed := false
  run := evalIsomorphicPerturbation

def isomorphicPerturbation : Mixin Target := addStage isomorphicPerturbationStage

theorem isomorphicPerturbationStage_rejects_breakage
    (b : Budget) (target : Target) (p : Relational.IsomorphicProbe) (w : Json)
    (hMem : p ∈ target.isomorphicProbes) (hHit : p.search = some w) :
    (isomorphicPerturbationStage.run b target).isPassed = false := by
  unfold isomorphicPerturbationStage evalIsomorphicPerturbation
  dsimp only
  cases hEmp : target.isomorphicProbes.isEmpty with
  | true =>
      have hNil : target.isomorphicProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : Relational.IsomorphicProbe => q.search.map fun j => (q.label, j))
        target.isomorphicProbes p (p.label, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- `non-interference` evaluator: detects 2-safety information-flow leaks,
temporal look-ahead violations, and compositional taint/authority escalation. -/
def evalNonInterference (_b : Budget) (target : Target) : Verdict :=
  if target.nonInterferenceProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero non-interference probes"
  else
    match target.nonInterferenceProbes.findSome? fun p =>
        p.search.map fun witness => (p.label, witness) with
    | some (lbl, witness) => .refuted s!"non-interference:{lbl}" witness
    | none =>
        .passed (Json.mkObj
          [ ("nonInterferenceProbesChecked", Lean.toJson target.nonInterferenceProbes.length),
            ("hyperpropertyLeaksFound", Lean.toJson (0 : Nat)) ])

def nonInterferenceStage : Stage Target where
  name := "non-interference"
  category := "hyperproperty-refutation"
  sealed := false
  run := evalNonInterference

def nonInterference : Mixin Target := addStage nonInterferenceStage

theorem nonInterferenceStage_rejects_leak
    (b : Budget) (target : Target) (p : Hyperproperty.NonInterferenceProbe) (w : Json)
    (hMem : p ∈ target.nonInterferenceProbes) (hHit : p.search = some w) :
    (nonInterferenceStage.run b target).isPassed = false := by
  unfold nonInterferenceStage evalNonInterference
  dsimp only
  cases hEmp : target.nonInterferenceProbes.isEmpty with
  | true =>
      have hNil : target.nonInterferenceProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : Hyperproperty.NonInterferenceProbe => q.search.map fun j => (q.label, j))
        target.nonInterferenceProbes p (p.label, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- `witness-replay` evaluator: enforces differential host-to-spec witness replay
with 3-valued selective adjudication (`refuted`, `abstain`, `evidenceSupported`).
Both concrete host divergences (`.refuted`) and insufficient held-out coverage
(`.abstain`) fail closed so vacuous replay checks never masquerade as passing. -/
def evalWitnessReplay (_b : Budget) (target : Target) : Verdict :=
  if target.replayProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero differential witness-replay probes"
  else
    match target.replayProbes.findSome? fun p =>
        match p.verdict with
        | .refuted => some (p.label, true, p.witness?.getD (Json.mkObj []))
        | .abstain =>
            some (p.label, false, Json.mkObj
              [ ("schema", .str "leanpoo.witness-replay-abstain.v1"),
                ("heldOutCount", Lean.toJson p.heldOutCount),
                ("minHeldOut", Lean.toJson p.minHeldOut) ])
        | .evidenceSupported => none with
    | some (lbl, true, witness) => .refuted s!"witness-replay:{lbl}" witness
    | some (lbl, false, _) =>
        .vacuous s!"witness-replay:{lbl} abstained (insufficient held-out host coverage)"
    | none =>
        .passed (Json.mkObj
          [ ("replayProbesChecked", Lean.toJson target.replayProbes.length),
            ("hostDivergencesFound", Lean.toJson (0 : Nat)) ])

def witnessReplayStage : Stage Target where
  name := "witness-replay"
  category := "differential-replay-refutation"
  sealed := false
  run := evalWitnessReplay

def witnessReplay : Mixin Target := addStage witnessReplayStage

theorem witnessReplayStage_rejects_divergence
    (b : Budget) (target : Target) (p : Replay.ReplayProbe)
    (hMem : p ∈ target.replayProbes) (hRef : p.verdict = .refuted) :
    (witnessReplayStage.run b target).isPassed = false := by
  unfold witnessReplayStage evalWitnessReplay
  dsimp only
  cases hEmp : target.replayProbes.isEmpty with
  | true =>
      have hNil : target.replayProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, isRef, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : Replay.ReplayProbe =>
          match q.verdict with
          | .refuted => some (q.label, true, q.witness?.getD (Json.mkObj []))
          | .abstain =>
              some (q.label, false, Json.mkObj
                [ ("schema", .str "leanpoo.witness-replay-abstain.v1"),
                  ("heldOutCount", Lean.toJson q.heldOutCount),
                  ("minHeldOut", Lean.toJson q.minHeldOut) ])
          | .evidenceSupported => none)
        target.replayProbes p (p.label, true, p.witness?.getD (Json.mkObj [])) hMem
        (by simp [hRef])
      rw [hF]
      cases isRef <;> rfl

theorem witnessReplayStage_rejects_abstain
    (b : Budget) (target : Target) (p : Replay.ReplayProbe)
    (hMem : p ∈ target.replayProbes) (hAbs : p.verdict = .abstain) :
    (witnessReplayStage.run b target).isPassed = false := by
  unfold witnessReplayStage evalWitnessReplay
  dsimp only
  cases hEmp : target.replayProbes.isEmpty with
  | true =>
      have hNil : target.replayProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, isRef, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : Replay.ReplayProbe =>
          match q.verdict with
          | .refuted => some (q.label, true, q.witness?.getD (Json.mkObj []))
          | .abstain =>
              some (q.label, false, Json.mkObj
                [ ("schema", .str "leanpoo.witness-replay-abstain.v1"),
                  ("heldOutCount", Lean.toJson q.heldOutCount),
                  ("minHeldOut", Lean.toJson q.minHeldOut) ])
          | .evidenceSupported => none)
        target.replayProbes p
        (p.label, false, Json.mkObj
          [ ("schema", .str "leanpoo.witness-replay-abstain.v1"),
            ("heldOutCount", Lean.toJson p.heldOutCount),
            ("minHeldOut", Lean.toJson p.minHeldOut) ])
        hMem (by simp [hAbs])
      rw [hF]
      cases isRef <;> rfl

/-- `monotonic-evolution` evaluator: enforces kernel-guarded monotonic RSI
across adaptive JSON-POO prototype generations. Rejects kernel tampering,
floor weakening, archive regression, uncertified witnesses, and vacuous
no-progress churn (`unchanged`). -/
def evalMonotonicEvolution (_b : Budget) (target : Target) : Verdict :=
  if target.evolutionProbes.isEmpty then
    .vacuous s!"target '{target.name}' has zero monotonic-evolution probes"
  else
    match target.evolutionProbes.findSome? fun p =>
        match p.verdict with
        | .improved => none
        | .unchanged => some (p.label, false, p.verdict.label, p.payload)
        | .regressed => some (p.label, true, p.verdict.label, p.payload)
        | .weakened => some (p.label, true, p.verdict.label, p.payload)
        | .kernelTampered => some (p.label, true, p.verdict.label, p.payload) with
    | some (lbl, true, tag, payload) =>
        .refuted s!"monotonic-evolution:{lbl}:{tag}" payload
    | some (lbl, false, _, _) =>
        .vacuous s!"monotonic-evolution:{lbl} produced zero strict progress (unchanged)"
    | none =>
        .passed (Json.mkObj
          [ ("evolutionProbesChecked", Lean.toJson target.evolutionProbes.length),
            ("monotonicImprovementsAccepted", Lean.toJson target.evolutionProbes.length) ])

def monotonicEvolutionStage : Stage Target where
  name := "monotonic-evolution"
  category := "adaptive-rsi-ratchet"
  sealed := false
  run := evalMonotonicEvolution

def monotonicEvolution : Mixin Target := addStage monotonicEvolutionStage

theorem monotonicEvolutionStage_rejects_non_improved
    (b : Budget) (target : Target) (p : LeanPoo.Evolution.EvolutionProbe)
    (hMem : p ∈ target.evolutionProbes) (hNotImp : p.verdict ≠ .improved) :
    (monotonicEvolutionStage.run b target).isPassed = false := by
  unfold monotonicEvolutionStage evalMonotonicEvolution
  dsimp only
  cases hEmp : target.evolutionProbes.isEmpty with
  | true =>
      have hNil : target.evolutionProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      have hSome : ∃ y,
          (match p.verdict with
           | .improved => none
           | .unchanged => some (p.label, false, p.verdict.label, p.payload)
           | .regressed => some (p.label, true, p.verdict.label, p.payload)
           | .weakened => some (p.label, true, p.verdict.label, p.payload)
           | .kernelTampered => some (p.label, true, p.verdict.label, p.payload)) = some y := by
        cases hV : p.verdict with
        | improved => exact absurd hV hNotImp
        | unchanged => exact ⟨_, rfl⟩
        | regressed => exact ⟨_, rfl⟩
        | weakened => exact ⟨_, rfl⟩
        | kernelTampered => exact ⟨_, rfl⟩
      obtain ⟨y, hy⟩ := hSome
      obtain ⟨⟨lbl, isRef, tag, j⟩, hF⟩ := findSome?_some_of_mem_ext
        (fun q : LeanPoo.Evolution.EvolutionProbe =>
          match q.verdict with
          | .improved => none
          | .unchanged => some (q.label, false, q.verdict.label, q.payload)
          | .regressed => some (q.label, true, q.verdict.label, q.payload)
          | .weakened => some (q.label, true, q.verdict.label, q.payload)
          | .kernelTampered => some (q.label, true, q.verdict.label, q.payload))
        target.evolutionProbes p y hMem hy
      rw [hF]
      cases isRef <;> rfl

/-! ## 3. Scientific Open Prototype Registries -/

/-- Open registry for inductive, liveness, and assumption refutation stages. -/
def inductiveAndLivenessRegistry : PrototypeRegistry Target :=
  [ ("inductive-gap", inductiveGap),
    ("griefing-liveness", griefingLiveness),
    ("assumption-stress", assumptionStress) ]

/-- Open registry for relational, equivariance, hyperproperty, host-replay, and
monotonic-evolution stages. -/
def relationalAndHyperpropertyRegistry : PrototypeRegistry Target :=
  [ ("interleaving-schedule", interleavingSchedule),
    ("state-migration", stateMigration),
    ("isomorphic-perturbation", isomorphicPerturbation),
    ("non-interference", nonInterference),
    ("witness-replay", witnessReplay),
    ("monotonic-evolution", monotonicEvolution) ]

/-- Unified open `prototypes+` refutation extension registry composed into
`defaultScheduleRegistry` for dynamic JSON-POO self-scheduling. -/
def refutationExtensionRegistry : PrototypeRegistry Target :=
  inductiveAndLivenessRegistry ++ relationalAndHyperpropertyRegistry

end LeanPoo.Challenge
