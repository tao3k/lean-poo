/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open Proved Release Gate & Policy Attestation (`LeanPoo.Evolution.ReleaseGate`).

  Pure, stateless, domain-agnostic release-gate interface for certifying whether
  an independently verified `EvolutionCheckpoint` (or freshly reconciled
  multi-branch checkpoint pair) satisfies a declarative `ReleasePolicy` before
  promotion by an external runtime (AI agentic laboratories, KONT, AMRR, or
  downstream CI/CD controllers). External runtimes own deployment scheduling,
  key custody, and stopping policies; this module owns strictly the
  kernel-proved decision policy and attestation algebra:

  1. **Declarative Release Policy (`"leanpoo.release-policy.v1"`)**:
     Specifies optional pinned `expectedKernelDigest?`, minimum lineage graph
     evidence (`minNodeCount`, `minEdgeCount`), `requiredSealedPrototypes`,
     optional `requiredFloor?`, and `requireNonRegression` against a baseline
     checkpoint, with lossless JSON codec (`toJson`, `decodeReleasePolicyE`).
  2. **Proved Release Verdict (`"leanpoo.release-verdict.v1"`)**:
     `evaluateReleaseGateE` independently verifies the candidate checkpoint via
     `verifyCheckpointE`, optionally diffs against a verified baseline via
     `diffCheckpointsE`, collects all policy violations deterministically, and
     emits `ReleaseVerdict` with `admitted = violations.isEmpty`.
  3. **Atomic Multi-Branch Reconcile-and-Gate (`reconcileAndGateE`)**:
     Reconciles two independently verified parallel checkpoints via
     `reconcileCheckpointsE` and immediately evaluates the merged successor
     against `policy` (and optional `baseline?`) in one fail-closed step.
  4. **Constructive Lean 4 Kernel Theorems** (`0 sorryAx`, `0 native_decide`,
     `0 Lean.ofReduceBool`):
     - `evaluateReleaseGateE_rejects_unverified_checkpoint`
     - `evaluateReleaseGateE_admitted_iff_no_violations`
     - `evaluateReleaseGateE_admitted_implies_verified_and_certified`
     - `evaluateReleaseGateE_admitted_implies_kernel_match`
     - `evaluateReleaseGateE_admitted_implies_required_sealed`
     - `evaluateReleaseGateE_admitted_with_baseline_implies_refines`
     - `reconcileAndGateE_admitted_refines_both`
-/

import LeanPoo.Evolution.Reconciliation

namespace LeanPoo.Evolution

open Lean (Json)

/-! ## 1. Declarative Release Policy (`"leanpoo.release-policy.v1"`) -/

def releasePolicySchema : String := "leanpoo.release-policy.v1"

def releaseVerdictSchema : String := "leanpoo.release-verdict.v1"

/-- Declarative, model-agnostic admission policy evaluated by the Lean 4
kernel-proved release gate over a verified `EvolutionCheckpoint`. -/
structure ReleasePolicy where
  schema : String := releasePolicySchema
  expectedKernelDigest? : Option String := none
  minNodeCount : Nat := 1
  minEdgeCount : Nat := 0
  requiredSealedPrototypes : List String := []
  requiredFloor? : Option GenerationFloor := none
  requireNonRegression : Bool := true
  deriving DecidableEq, Repr

private def floorToJson (f : GenerationFloor) : Json :=
  Json.mkObj
    [ ("minDepth", .num f.minDepth),
      ("minExpanded", .num f.minExpanded),
      ("minHeldOut", .num f.minHeldOut),
      ("requiredPrototypes", .arr (f.requiredPrototypes.map Json.str).toArray) ]

namespace ReleasePolicy

def toJson (p : ReleasePolicy) : Json :=
  Json.mkObj
    [ ("schema", .str p.schema),
      ("expectedKernelDigest", match p.expectedKernelDigest? with
        | none => .null
        | some s => .str s),
      ("minNodeCount", .num p.minNodeCount),
      ("minEdgeCount", .num p.minEdgeCount),
      ("requiredSealedPrototypes", .arr (p.requiredSealedPrototypes.map Json.str).toArray),
      ("requiredFloor", match p.requiredFloor? with
        | none => .null
        | some f => floorToJson f),
      ("requireNonRegression", .bool p.requireNonRegression) ]

end ReleasePolicy

private def rgOptStrE (j : Json) (field ctx : String) : Except String (Option String) :=
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v =>
      match v.getStr? with
      | .ok s => .ok (some s)
      | .error _ => .error s!"{ctx}: field '{field}' must be a string or null"

private def rgOptNatE (j : Json) (field ctx : String) (fallback : Nat) : Except String Nat :=
  match j.getObjVal? field with
  | .error _ => .ok fallback
  | .ok .null => .ok fallback
  | .ok v =>
      match v.getNat? with
      | .ok n => .ok n
      | .error _ => .error s!"{ctx}: field '{field}' must be a natural number"

private def rgOptBoolE (j : Json) (field ctx : String) (fallback : Bool) : Except String Bool :=
  match j.getObjVal? field with
  | .error _ => .ok fallback
  | .ok .null => .ok fallback
  | .ok v =>
      match v.getBool? with
      | .ok b => .ok b
      | .error _ => .error s!"{ctx}: field '{field}' must be a boolean"

private def rgOptStrListE (j : Json) (field ctx : String) : Except String (List String) :=
  match j.getObjVal? field with
  | .error _ => .ok []
  | .ok .null => .ok []
  | .ok (.arr xs) =>
      xs.toList.mapM fun x =>
        match x.getStr? with
        | .ok s => .ok s
        | .error _ => .error s!"{ctx}: '{field}' elements must be strings"
  | .ok _ => .error s!"{ctx}: field '{field}' must be an array of strings"

/-- Decode a `"leanpoo.release-policy.v1"` JSON payload fail-closed. -/
def decodeReleasePolicyE (j : Json) (ctx : String := "release-policy") :
    Except String ReleasePolicy := do
  let schema ←
    match j.getObjVal? "schema" with
    | .error _ => .ok releasePolicySchema
    | .ok .null => .ok releasePolicySchema
    | .ok v =>
        match v.getStr? with
        | .ok s =>
            if s == releasePolicySchema then .ok s
            else .error s!"{ctx}: unsupported release policy schema '{s}'"
        | .error _ => .error s!"{ctx}: field 'schema' must be a string"
  let expectedKernelDigest? ← rgOptStrE j "expectedKernelDigest" ctx
  let minNodeCount ← rgOptNatE j "minNodeCount" ctx 1
  let minEdgeCount ← rgOptNatE j "minEdgeCount" ctx 0
  let requiredSealedPrototypes ← rgOptStrListE j "requiredSealedPrototypes" ctx
  let requiredFloor? ←
    match j.getObjVal? "requiredFloor" with
    | .error _ => .ok none
    | .ok .null => .ok none
    | .ok fj => do
        let f ← decodeGenerationFloorE fj s!"{ctx}.requiredFloor"
        .ok (some f)
  let requireNonRegression ← rgOptBoolE j "requireNonRegression" ctx true
  .ok
    { schema
      expectedKernelDigest?
      minNodeCount
      minEdgeCount
      requiredSealedPrototypes
      requiredFloor?
      requireNonRegression }

/-! ## 2. Kernel-Certified Release Verdict (`"leanpoo.release-verdict.v1"`) -/

/-- Structured, kernel-attested gate outcome produced by
`evaluateReleaseGateE`. -/
structure ReleaseVerdict where
  schema : String := releaseVerdictSchema
  admitted : Bool
  checkpointId : String
  checkpointDigest : String
  kernelDigest : String
  nodeCount : Nat
  edgeCount : Nat
  violations : List String
  certificate : LineageCertificate
  baselineDiff? : Option CheckpointDiff

namespace ReleaseVerdict

def toJson (v : ReleaseVerdict) : Json :=
  Json.mkObj
    [ ("schema", .str v.schema),
      ("admitted", .bool v.admitted),
      ("checkpointId", .str v.checkpointId),
      ("checkpointDigest", .str v.checkpointDigest),
      ("kernelDigest", .str v.kernelDigest),
      ("nodeCount", .num v.nodeCount),
      ("edgeCount", .num v.edgeCount),
      ("violations", .arr (v.violations.map Json.str).toArray),
      ("certificate", v.certificate.toJson),
      ("baselineDiff", match v.baselineDiff? with
        | none => .null
        | some d => d.toJson) ]

end ReleaseVerdict

/-! ## 3. Pure Policy Violation Evaluators & Gate Decision Functions -/

def kernelDigestViolations (policy : ReleasePolicy) (cp : EvolutionCheckpoint) : List String :=
  match policy.expectedKernelDigest? with
  | none => []
  | some expected =>
      if cp.kernelDigest == expected then []
      else [s!"kernelDigest mismatch: expected '{expected}', got '{cp.kernelDigest}'"]

def graphThresholdViolations (policy : ReleasePolicy) (cp : EvolutionCheckpoint) : List String :=
  (if cp.graph.nodes.length < policy.minNodeCount then
     [s!"nodeCount {cp.graph.nodes.length} < minNodeCount {policy.minNodeCount}"]
   else []) ++
  (if cp.graph.edges.length < policy.minEdgeCount then
     [s!"edgeCount {cp.graph.edges.length} < minEdgeCount {policy.minEdgeCount}"]
   else [])

def sealedPrototypeViolations (policy : ReleasePolicy) (cp : EvolutionCheckpoint) : List String :=
  policy.requiredSealedPrototypes.filterMap fun p =>
    if cp.registry.isSealed p && (cp.registry.lookup? p).isSome then none
    else some s!"required sealed prototype missing or unsealed: '{p}'"

def floorThresholdViolations (policy : ReleasePolicy) (cp : EvolutionCheckpoint) : List String :=
  match policy.requiredFloor? with
  | none => []
  | some reqFloor =>
      let frontier := cp.graph.frontierNodes
      if !frontier.isEmpty && frontier.any fun n => reqFloor.monotoneLe n.floor then []
      else [s!"no frontier node satisfies requiredFloor (minDepth={reqFloor.minDepth}, minExpanded={reqFloor.minExpanded}, minHeldOut={reqFloor.minHeldOut})"]

def baselineViolations (policy : ReleasePolicy) (diff? : Option CheckpointDiff) : List String :=
  match diff? with
  | none => []
  | some d =>
      if policy.requireNonRegression && !d.refines then
        [s!"baseline non-regression violated: brokenSeals={d.brokenSeals}"]
      else []

def collectReleaseViolations (policy : ReleasePolicy) (cp : EvolutionCheckpoint)
    (diff? : Option CheckpointDiff) : List String :=
  kernelDigestViolations policy cp ++
  graphThresholdViolations policy cp ++
  sealedPrototypeViolations policy cp ++
  floorThresholdViolations policy cp ++
  baselineViolations policy diff?

/-- Independently verify `cp` (and optional `baseline?`), evaluate all
declarative `policy` obligations, and emit a kernel-attested `ReleaseVerdict`.
Fails closed (`.error`) if `cp` or `baseline?` is unverified, tampered, or
suffers kernel-digest drift. -/
def evaluateReleaseGateE (policy : ReleasePolicy) (cp : EvolutionCheckpoint)
    (baseline? : Option EvolutionCheckpoint := none)
    (ctx : String := "evolution-release-gate") : Except String ReleaseVerdict :=
  match verifyCheckpointE cp s!"{ctx}.candidate" with
  | .error e => .error e
  | .ok cert =>
      match baseline? with
      | none =>
          let violations := collectReleaseViolations policy cp none
          .ok
            { schema := releaseVerdictSchema
              admitted := violations.isEmpty
              checkpointId := cp.checkpointId
              checkpointDigest := cp.checkpointDigest
              kernelDigest := cp.kernelDigest
              nodeCount := cp.graph.nodes.length
              edgeCount := cp.graph.edges.length
              violations := violations
              certificate := cert
              baselineDiff? := none }
      | some cpBase =>
          match diffCheckpointsE cpBase cp s!"{ctx}.baseline" with
          | .error e => .error e
          | .ok diff =>
              let violations := collectReleaseViolations policy cp (some diff)
              .ok
                { schema := releaseVerdictSchema
                  admitted := violations.isEmpty
                  checkpointId := cp.checkpointId
                  checkpointDigest := cp.checkpointDigest
                  kernelDigest := cp.kernelDigest
                  nodeCount := cp.graph.nodes.length
                  edgeCount := cp.graph.edges.length
                  violations := violations
                  certificate := cert
                  baselineDiff? := some diff }

/-- Atomically reconcile two independently verified checkpoints `cpA` and `cpB`
into a newly certified successor `cpMerged` and evaluate `policy` (against
optional `baseline?`) in one stateless, fail-closed step. -/
def reconcileAndGateE (policy : ReleasePolicy)
    (cpA cpB : EvolutionCheckpoint)
    (mergedCheckpointId mergedSessionId : String)
    (baseline? : Option EvolutionCheckpoint := none)
    (ctx : String := "evolution-reconcile-and-gate") :
    Except String (EvolutionCheckpoint × ReleaseVerdict) :=
  match reconcileCheckpointsE cpA cpB mergedCheckpointId mergedSessionId s!"{ctx}.reconcile" with
  | .error e => .error e
  | .ok cpMerged =>
      match evaluateReleaseGateE policy cpMerged baseline? s!"{ctx}.gate" with
      | .error e => .error e
      | .ok verdict => .ok (cpMerged, verdict)

/-! ## 4. Constructive Lean 4 Kernel Soundness Theorems -/

private theorem filterMap_eq_nil_implies_none {α β : Type} (f : α → Option β)
    (xs : List α) (hNil : xs.filterMap f = []) :
    ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil =>
      intro _ hMem
      cases hMem
  | cons hd tl ih =>
      intro x hMem
      cases hFx : f hd with
      | some y =>
          simp [List.filterMap, hFx] at hNil
      | none =>
          simp [List.filterMap, hFx] at hNil
          cases hMem with
          | head => exact hFx
          | tail _ hTl => exact hNil x hTl

private theorem collectReleaseViolations_nil_split
    (policy : ReleasePolicy) (cp : EvolutionCheckpoint) (diff? : Option CheckpointDiff)
    (hNil : collectReleaseViolations policy cp diff? = []) :
    kernelDigestViolations policy cp = [] ∧
    graphThresholdViolations policy cp = [] ∧
    sealedPrototypeViolations policy cp = [] ∧
    floorThresholdViolations policy cp = [] ∧
    baselineViolations policy diff? = [] := by
  unfold collectReleaseViolations at hNil
  simp only [List.append_eq_nil_iff] at hNil
  exact ⟨hNil.1.1.1.1, hNil.1.1.1.2, hNil.1.1.2, hNil.1.2, hNil.2⟩

/-- **Fail-Closed Unverified Checkpoint Rejection**: any checkpoint failing
`verifyCheckpointE` is rejected with `.error` before policy evaluation. -/
theorem evaluateReleaseGateE_rejects_unverified_checkpoint
    (policy : ReleasePolicy) (cp : EvolutionCheckpoint)
    (baseline? : Option EvolutionCheckpoint) (ctx err : String)
    (hErr : verifyCheckpointE cp s!"{ctx}.candidate" = .error err) :
    evaluateReleaseGateE policy cp baseline? ctx = .error err := by
  unfold evaluateReleaseGateE
  rw [hErr]

/-- **Exact Admission Characterisation**: a verdict returned by
`evaluateReleaseGateE` is admitted if and only if its violation list is empty. -/
theorem evaluateReleaseGateE_admitted_iff_no_violations
    (policy : ReleasePolicy) (cp : EvolutionCheckpoint)
    (baseline? : Option EvolutionCheckpoint) (ctx : String)
    (v : ReleaseVerdict)
    (hOk : evaluateReleaseGateE policy cp baseline? ctx = .ok v) :
    v.admitted = true ↔ v.violations = [] := by
  unfold evaluateReleaseGateE at hOk
  cases hV : verifyCheckpointE cp s!"{ctx}.candidate" with
  | error _ => rw [hV] at hOk; cases hOk
  | ok cert =>
      rw [hV] at hOk
      cases baseline? with
      | none =>
          dsimp only at hOk
          cases hOk
          exact List.isEmpty_iff
      | some cpBase =>
          dsimp only at hOk
          cases hD : diffCheckpointsE cpBase cp s!"{ctx}.baseline" with
          | error _ => rw [hD] at hOk; cases hOk
          | ok diff =>
              rw [hD] at hOk
              dsimp only at hOk
              cases hOk
              exact List.isEmpty_iff

/-- **Verified & Certified Verdict Soundness**: every verdict emitted by
`evaluateReleaseGateE` is backed by a successful `verifyCheckpointE` returning
`v.certificate` with matching `kernelDigest`. -/
theorem evaluateReleaseGateE_admitted_implies_verified_and_certified
    (policy : ReleasePolicy) (cp : EvolutionCheckpoint)
    (baseline? : Option EvolutionCheckpoint) (ctx : String)
    (v : ReleaseVerdict)
    (hOk : evaluateReleaseGateE policy cp baseline? ctx = .ok v) :
    verifyCheckpointE cp s!"{ctx}.candidate" = .ok v.certificate ∧
    v.kernelDigest = cp.kernelDigest ∧
    v.checkpointDigest = cp.checkpointDigest := by
  unfold evaluateReleaseGateE at hOk
  cases hV : verifyCheckpointE cp s!"{ctx}.candidate" with
  | error _ => rw [hV] at hOk; cases hOk
  | ok cert =>
      rw [hV] at hOk
      cases baseline? with
      | none =>
          dsimp only at hOk
          cases hOk
          exact ⟨rfl, rfl, rfl⟩
      | some cpBase =>
          dsimp only at hOk
          cases hD : diffCheckpointsE cpBase cp s!"{ctx}.baseline" with
          | error _ => rw [hD] at hOk; cases hOk
          | ok diff =>
              rw [hD] at hOk
              dsimp only at hOk
              cases hOk
              exact ⟨rfl, rfl, rfl⟩

/-- **Pinned Kernel-Digest Enforcement Theorem**: whenever `policy` pins
`expectedKernelDigest? = some k`, any admitted verdict proves
`cp.kernelDigest = k`. -/
theorem evaluateReleaseGateE_admitted_implies_kernel_match
    (policy : ReleasePolicy) (cp : EvolutionCheckpoint)
    (baseline? : Option EvolutionCheckpoint) (ctx k : String)
    (v : ReleaseVerdict)
    (hOk : evaluateReleaseGateE policy cp baseline? ctx = .ok v)
    (hAdm : v.admitted = true)
    (hPin : policy.expectedKernelDigest? = some k) :
    cp.kernelDigest = k := by
  have hNil : v.violations = [] :=
    (evaluateReleaseGateE_admitted_iff_no_violations policy cp baseline? ctx v hOk).mp hAdm
  unfold evaluateReleaseGateE at hOk
  cases hV : verifyCheckpointE cp s!"{ctx}.candidate" with
  | error _ => rw [hV] at hOk; cases hOk
  | ok cert =>
      rw [hV] at hOk
      cases baseline? with
      | none =>
          dsimp only at hOk
          cases hOk
          have hK := (collectReleaseViolations_nil_split policy cp none hNil).1
          unfold kernelDigestViolations at hK
          rw [hPin] at hK
          cases hEq : (cp.kernelDigest == k) with
          | true => exact eq_of_beq hEq
          | false => simp [hEq] at hK
      | some cpBase =>
          dsimp only at hOk
          cases hD : diffCheckpointsE cpBase cp s!"{ctx}.baseline" with
          | error _ => rw [hD] at hOk; cases hOk
          | ok diff =>
              rw [hD] at hOk
              dsimp only at hOk
              cases hOk
              have hK := (collectReleaseViolations_nil_split policy cp (some diff) hNil).1
              unfold kernelDigestViolations at hK
              rw [hPin] at hK
              cases hEq : (cp.kernelDigest == k) with
              | true => exact eq_of_beq hEq
              | false => simp [hEq] at hK

/-- **Required Sealed Prototypes Theorem**: any admitted verdict proves that
every prototype named in `policy.requiredSealedPrototypes` is BOTH sealed and
defined in `cp.registry`. -/
theorem evaluateReleaseGateE_admitted_implies_required_sealed
    (policy : ReleasePolicy) (cp : EvolutionCheckpoint)
    (baseline? : Option EvolutionCheckpoint) (ctx : String)
    (v : ReleaseVerdict)
    (hOk : evaluateReleaseGateE policy cp baseline? ctx = .ok v)
    (hAdm : v.admitted = true) :
    ∀ p ∈ policy.requiredSealedPrototypes,
      cp.registry.isSealed p = true ∧ (cp.registry.lookup? p).isSome = true := by
  have hNil : v.violations = [] :=
    (evaluateReleaseGateE_admitted_iff_no_violations policy cp baseline? ctx v hOk).mp hAdm
  have hSealedNil : sealedPrototypeViolations policy cp = [] := by
    unfold evaluateReleaseGateE at hOk
    cases hV : verifyCheckpointE cp s!"{ctx}.candidate" with
    | error _ => rw [hV] at hOk; cases hOk
    | ok cert =>
        rw [hV] at hOk
        cases baseline? with
        | none =>
            dsimp only at hOk; cases hOk
            exact (collectReleaseViolations_nil_split policy cp none hNil).2.2.1
        | some cpBase =>
            dsimp only at hOk
            cases hD : diffCheckpointsE cpBase cp s!"{ctx}.baseline" with
            | error _ => rw [hD] at hOk; cases hOk
            | ok diff =>
                rw [hD] at hOk; dsimp only at hOk; cases hOk
                exact (collectReleaseViolations_nil_split policy cp (some diff) hNil).2.2.1
  intro p hMem
  have hNone := filterMap_eq_nil_implies_none
    (fun q =>
      if cp.registry.isSealed q && (cp.registry.lookup? q).isSome then none
      else some s!"required sealed prototype missing or unsealed: '{q}'")
    policy.requiredSealedPrototypes hSealedNil p hMem
  cases hCond : (cp.registry.isSealed p && (cp.registry.lookup? p).isSome) with
  | false => simp [hCond] at hNone
  | true => exact Bool.and_eq_true_iff.mp hCond

/-- **Baseline Non-Regression Theorem**: whenever a baseline checkpoint is
supplied and `policy.requireNonRegression = true`, admission proves the
certified diff has `refines = true` and `brokenSeals = []`. -/
theorem evaluateReleaseGateE_admitted_with_baseline_implies_refines
    (policy : ReleasePolicy) (cp cpBase : EvolutionCheckpoint)
    (ctx : String) (v : ReleaseVerdict)
    (hOk : evaluateReleaseGateE policy cp (some cpBase) ctx = .ok v)
    (hAdm : v.admitted = true)
    (hReq : policy.requireNonRegression = true) :
    ∃ diff,
      v.baselineDiff? = some diff ∧
      diff.refines = true ∧
      diff.brokenSeals = [] := by
  have hNil : v.violations = [] :=
    (evaluateReleaseGateE_admitted_iff_no_violations policy cp (some cpBase) ctx v hOk).mp hAdm
  unfold evaluateReleaseGateE at hOk
  cases hV : verifyCheckpointE cp s!"{ctx}.candidate" with
  | error _ => rw [hV] at hOk; cases hOk
  | ok cert =>
      rw [hV] at hOk
      dsimp only at hOk
      cases hD : diffCheckpointsE cpBase cp s!"{ctx}.baseline" with
      | error _ => rw [hD] at hOk; cases hOk
      | ok diff =>
          rw [hD] at hOk
          dsimp only at hOk
          cases hOk
          have hBase := (collectReleaseViolations_nil_split policy cp (some diff) hNil).2.2.2.2
          unfold baselineViolations at hBase
          rw [hReq] at hBase
          cases hRef : diff.refines with
          | false => simp [hRef] at hBase
          | true =>
              have hEmpty : diff.brokenSeals.isEmpty = true :=
                (diffCheckpointsE_refines_iff_no_broken_seals cpBase cp s!"{ctx}.baseline" diff hD).2.2.trans hRef
              have hBroken : diff.brokenSeals = [] := List.isEmpty_iff.mp hEmpty
              exact ⟨diff, rfl, hRef, hBroken⟩

/-- **Atomic Reconcile-and-Gate Joint Refinement Theorem**: whenever
`reconcileAndGateE` emits an admitted verdict, the merged checkpoint
simultaneously refines BOTH parent branches, preserves their shared
`kernelDigest`, self-verifies cleanly under `verifyCheckpointE`, and carries
zero policy violations. -/
theorem reconcileAndGateE_admitted_refines_both
    (policy : ReleasePolicy) (cpA cpB : EvolutionCheckpoint)
    (mergedCheckpointId mergedSessionId ctx ctx' : String)
    (baseline? : Option EvolutionCheckpoint)
    (cpM : EvolutionCheckpoint) (v : ReleaseVerdict)
    (hOk : reconcileAndGateE policy cpA cpB mergedCheckpointId mergedSessionId baseline? ctx = .ok (cpM, v))
    (hAdm : v.admitted = true) :
    registryRefines cpA.registry cpM.registry = true ∧
    registryRefines cpB.registry cpM.registry = true ∧
    cpM.kernelDigest = cpA.kernelDigest ∧
    cpM.kernelDigest = cpB.kernelDigest ∧
    verifyCheckpointE cpM ctx' = .ok cpM.certificate ∧
    v.violations = [] := by
  unfold reconcileAndGateE at hOk
  cases hR : reconcileCheckpointsE cpA cpB mergedCheckpointId mergedSessionId s!"{ctx}.reconcile" with
  | error _ => rw [hR] at hOk; cases hOk
  | ok cp1 =>
      rw [hR] at hOk
      dsimp only at hOk
      cases hG : evaluateReleaseGateE policy cp1 baseline? s!"{ctx}.gate" with
      | error _ => rw [hG] at hOk; cases hOk
      | ok v1 =>
          rw [hG] at hOk
          dsimp only at hOk
          cases hOk
          have hRef := reconcileCheckpointsE_refines_both
            cpA cpB mergedCheckpointId mergedSessionId s!"{ctx}.reconcile" cpM hR
          have hVer := reconcileCheckpointsE_verifies
            cpA cpB mergedCheckpointId mergedSessionId s!"{ctx}.reconcile" ctx' cpM hR
          have hNil :=
            (evaluateReleaseGateE_admitted_iff_no_violations policy cpM baseline? s!"{ctx}.gate" v hG).mp hAdm
          exact ⟨hRef.1, hRef.2.1, hRef.2.2.1, hRef.2.2.2.1, hVer, hNil⟩

end LeanPoo.Evolution
