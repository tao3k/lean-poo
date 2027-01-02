/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open JSON Prototypes, Live Host-Source Probes & Zero-CLI Quint FFI Runners
  for Tiered Dispatch Anti-Shadowing and Deferred-Safepoint Spinlock Safety
  (`LeanPoo.Challenge.DispatchAndSafepoint`).

  Modular companion to `LeanPoo.Challenge.ProtocolConcurrency` providing:
  1. `tiered-dispatch`: decodes arbitrary JSON `tieredDispatchPolicies` from
     `target.metadata` and audits Scheme-MOP specialization anti-shadowing plus
     track cost monotonicity (`leanpoo.dispatch-shadow.v1`,
     `leanpoo.cost-monotonicity.v1`).
  2. `spinlock-safepoint`: decodes arbitrary JSON `spinlockSafepointBlocks`
     and live host-source `safepointSourceProbes` (`$file`), verifying both
     compiler-lowered deferred safepoints and live host basic-block token
     ordering (`leanpoo.safepoint-deadlock.v1`).
  3. `dispatchAndSafepointRegistry`: open `PrototypeRegistry Target` for
     dynamic AI `prototypes+` composition without modifying `JsonSchedule`.
  4. Zero-CLI Rust `quint_evaluator` FFI live verification bridges for
     `TieredDispatchPolicy` and `DeferredSafepointBlock`.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Challenge.ProtocolConcurrency
import LeanPoo.Business.TieredDispatch
import LeanPoo.Business.SpinlockSafepoint

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint
open LeanPoo.Quint.Bridge

set_option genSizeOf false
set_option genInjectivity false

private def dsHasSub (hay needle : String) : Bool :=
  if needle.isEmpty then true
  else (hay.splitOn needle).length > 1

private def dsReqStr (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then .error s!"empty '{k}'" else .ok s
  | _ => .error s!"missing string '{k}'"

private def dsOptStr (j : Json) (k d : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def dsOptNat (j : Json) (k : String) (d : Nat) : Nat :=
  match j.getObjVal? k with
  | .ok v => (jNatOfJson? v).getD d
  | _ => d

private def dsOptBool (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def dsDecodePairs (j : Json) (k : String) : List (String × String) :=
  match j.getObjVal? k with
  | .ok (.obj o) =>
      o.toList.filterMap fun (ak, av) =>
        match av with
        | .str s => some (ak, s)
        | .bool b => some (ak, if b then "true" else "false")
        | .num n => some (ak, toString n)
        | _ => none
  | .ok (.arr xs) =>
      xs.toList.filterMap fun item =>
        match item with
        | .arr #[.str a, .str b] => some (a, b)
        | _ => none
  | _ => []

/-! ## 1. Tiered Dispatch Anti-Shadowing & Cost-Monotonicity Evaluation -/

/-- Pure kernel evaluator checking both tier shadowing and cost-monotonicity
violations on a list of `TieredDispatchPolicy` specifications. -/
def evalTieredDispatchPolicies (targetName : String)
    (policies : List TieredDispatchPolicy) : Verdict :=
  if policies.isEmpty then
    .vacuous s!"target '{targetName}' provided zero tieredDispatchPolicies"
  else
    let shadowed := policies.flatMap fun pol =>
      pol.shadowedProfiles.map fun w => (pol.name, w)
    if !shadowed.isEmpty then
      .refuted s!"tiered-dispatch-shadowed:{shadowed.length}"
        (Json.mkObj
          [ ("schema", .str "leanpoo.dispatch-shadow.v1"),
            ("shadowedCount", Lean.toJson shadowed.length),
            ("witnesses", .arr (shadowed.toArray.map fun (polName, w) =>
              Json.mkObj
                [ ("policy", .str polName),
                  ("profile", .str w.profileName),
                  ("selectedTier", .str w.selectedTier),
                  ("selectedCost", Lean.toJson w.selectedCost) ])) ])
    else
      let violations := policies.flatMap fun pol =>
        pol.costViolations.map fun w => (pol.name, w)
      if !violations.isEmpty then
        .refuted s!"tiered-dispatch-cost-monotonicity:{violations.length}"
          (Json.mkObj
            [ ("schema", .str "leanpoo.cost-monotonicity.v1"),
              ("violationCount", Lean.toJson violations.length),
              ("witnesses", .arr (violations.toArray.map fun (polName, w) =>
                Json.mkObj
                  [ ("policy", .str polName),
                    ("targetProfile", .str w.targetProfile),
                    ("targetTier", .str w.targetTier),
                    ("targetCost", Lean.toJson w.targetCost),
                    ("baselineProfile", .str w.baselineProfile),
                    ("baselineTier", .str w.baselineTier),
                    ("baselineCost", Lean.toJson w.baselineCost) ])) ])
      else
        .passed (Json.mkObj
          [ ("policiesChecked", Lean.toJson policies.length),
            ("shadowedCount", Lean.toJson (0 : Nat)),
            ("costViolationCount", Lean.toJson (0 : Nat)) ])

/-- **Soundness of Shadowing Rejection**: any policy with a shadowed preferred
profile causes `evalTieredDispatchPolicies` to reject (`.isPassed = false`). -/
theorem evalTieredDispatchPolicies_rejects_shadowed
    (targetName : String) (policies : List TieredDispatchPolicy)
    (pol : TieredDispatchPolicy) (w : ShadowedProfileWitness)
    (hMem : pol ∈ policies) (hSh : w ∈ pol.shadowedProfiles) :
    (evalTieredDispatchPolicies targetName policies).isPassed = false := by
  unfold evalTieredDispatchPolicies
  have hNonEmp : policies.isEmpty = false := by
    cases policies with
    | nil => cases hMem
    | cons _ _ => rfl
  rw [hNonEmp]; dsimp only
  have hMemFlat : (pol.name, w) ∈ policies.flatMap (fun p => p.shadowedProfiles.map fun x => (p.name, x)) := by
    rw [List.mem_flatMap]; refine ⟨pol, hMem, ?_⟩
    rw [List.mem_map]; exact ⟨w, hSh, rfl⟩
  have hNotEmp : (policies.flatMap fun p => p.shadowedProfiles.map fun x => (p.name, x)).isEmpty = false := by
    cases hF : policies.flatMap (fun p => p.shadowedProfiles.map fun x => (p.name, x)) with
    | nil => rw [hF] at hMemFlat; cases hMemFlat
    | cons _ _ => rfl
  simp [hNotEmp, Verdict.isPassed]

/-- **Soundness of Cost-Monotonicity Rejection**: any policy with a cost-order
violation causes `evalTieredDispatchPolicies` to reject (`.isPassed = false`). -/
theorem evalTieredDispatchPolicies_rejects_cost_violation
    (targetName : String) (policies : List TieredDispatchPolicy)
    (pol : TieredDispatchPolicy) (w : CostMonotonicityWitness)
    (hMem : pol ∈ policies) (hViol : w ∈ pol.costViolations) :
    (evalTieredDispatchPolicies targetName policies).isPassed = false := by
  unfold evalTieredDispatchPolicies
  have hNonEmp : policies.isEmpty = false := by
    cases policies with
    | nil => cases hMem
    | cons _ _ => rfl
  rw [hNonEmp]; dsimp only
  cases hSh : (policies.flatMap fun p => p.shadowedProfiles.map fun x => (p.name, x)).isEmpty with
  | false => simp [Verdict.isPassed]
  | true =>
      have hMemViol : (pol.name, w) ∈ policies.flatMap (fun p => p.costViolations.map fun x => (p.name, x)) := by
        rw [List.mem_flatMap]; refine ⟨pol, hMem, ?_⟩
        rw [List.mem_map]; exact ⟨w, hViol, rfl⟩
      have hNotEmp : (policies.flatMap fun p => p.costViolations.map fun x => (p.name, x)).isEmpty = false := by
        cases hF : policies.flatMap (fun p => p.costViolations.map fun x => (p.name, x)) with
        | nil => rw [hF] at hMemViol; cases hMemViol
        | cons _ _ => rfl
      simp [hNotEmp, Verdict.isPassed]

def decodeDispatchTierJ (j : Json) : Except String DispatchTier := do
  let name ← dsReqStr j "name"
  pure
    { name := name
      preferred := dsOptBool j "preferred" true
      cost := dsOptNat j "cost" 1
      requiredAttrs := dsDecodePairs j "requiredAttrs"
      forbiddenAttrs := dsDecodePairs j "forbiddenAttrs" }

def decodeDispatchProfileJ (j : Json) : Except String DispatchProfile := do
  let name ← dsReqStr j "name"
  pure
    { name := name
      track := dsOptStr j "track" "default"
      attrs := dsDecodePairs j "attrs"
      expectPreferred := dsOptBool j "expectPreferred" true }

def decodeTieredDispatchPolicyJ (j : Json) : Except String TieredDispatchPolicy := do
  let name ← dsReqStr j "name"
  let tiers ← match j.getObjVal? "tiers" with
    | .ok (.arr xs) => xs.toList.mapM decodeDispatchTierJ
    | _ => .error s!"tieredDispatchPolicy '{name}' missing 'tiers' array"
  let profiles ← match j.getObjVal? "profiles" with
    | .ok (.arr xs) => xs.toList.mapM decodeDispatchProfileJ
    | _ => .error s!"tieredDispatchPolicy '{name}' missing 'profiles' array"
  let constraints := dsDecodePairs j "costOrderConstraints"
  pure
    { name := name
      tiers := tiers
      fallbackTier := dsOptStr j "fallbackTier" "fallback"
      fallbackCost := dsOptNat j "fallbackCost" 100
      profiles := profiles
      costOrderConstraints := constraints }

def tieredDispatchFromMetadata : Mixin Target :=
  addStage
    { name := "tiered-dispatch"
      category := "dispatch-anti-shadowing"
      sealed := false
      run := fun _ target =>
        match target.metadata.getObjVal? "tieredDispatchPolicies" with
        | .ok (.arr xs) =>
            match xs.toList.mapM decodeTieredDispatchPolicyJ with
            | .error err => .rejected "tiered-dispatch-json-invalid" err target.metadata
            | .ok policies => evalTieredDispatchPolicies target.name policies
        | _ => .vacuous s!"target '{target.name}' metadata has no 'tieredDispatchPolicies' array" }

/-! ## 2. Deferred-Safepoint Spinlock Audit & Live Host-Source Scanner -/

/-- Live host-source probe extracting a `DeferredSafepointBlock` directly from
an anchored source function window by mapping ordered token markers to
`SafepointOp`s (zero hardcoded source snippets in Lean). -/
structure SafepointSourceProbe where
  label : String
  filePath : String := "<host>"
  sourceText : String
  functionAnchor : String
  windowLines : Nat := 80
  entryLockDepth : Nat := 0
  acquireToken : String := ""
  releaseToken : String := ""
  allocToken : String := ""
  callBoundaryToken : String := ""
  immediateSafepointToken : String := ""
  tailJumpToken : String := ""
  requireAnchorMatch : Bool := true
  stripLineComments : Bool := true
  deriving BEq, Repr

/-- Strip trailing Scheme (`;`) and C/C++ (`//`) line comments so prose
comments can neither spoof lock-release tokens nor cause false-positive matches. -/
private def stripCodeLineComment (line : String) : String :=
  let noSemi := (line.splitOn ";").headD line
  (noSemi.splitOn "//").headD noSemi

/-- Extract the ordered list of `SafepointOp`s observed inside one source window. -/
def extractSafepointOpsFromLines (p : SafepointSourceProbe) (lines : List String) :
    List SafepointOp :=
  lines.flatMap fun rawLine =>
    let line := if p.stripLineComments then stripCodeLineComment rawLine else rawLine
    let tok (t : String) (op : SafepointOp) : List SafepointOp :=
      if !t.isEmpty && dsHasSub line t then [op] else []
    tok p.releaseToken .releaseSpinlock ++
    tok p.allocToken .heapAlloc ++
    tok p.callBoundaryToken .callBoundary ++
    tok p.immediateSafepointToken .immediateSafepoint ++
    tok p.acquireToken .acquireSpinlock ++
    tok p.tailJumpToken .tailJump

/-- Extract one `DeferredSafepointBlock` per occurrence of `p.functionAnchor`. -/
def extractSafepointBlocksFromSource (p : SafepointSourceProbe) :
    Nat × List DeferredSafepointBlock :=
  let lines := p.sourceText.splitOn "\n"
  let indexed := (List.range lines.length).zip lines
  let anchors :=
    if p.functionAnchor.isEmpty then
      if lines.isEmpty then [] else [0]
    else
      indexed.filterMap fun (idx, l) =>
        if dsHasSub l p.functionAnchor then some idx else none
  let blocks := anchors.map fun startIdx =>
    let window := (lines.drop startIdx).take (p.windowLines + 1)
    { name := s!"{p.label}_L{startIdx + 1}"
      entryLockDepth := p.entryLockDepth
      ops := extractSafepointOpsFromLines p window }
  (anchors.length, blocks)

/-- Pure kernel evaluator checking both explicit `DeferredSafepointBlock`s and
live host-extracted `SafepointSourceProbe`s. -/
def evalSpinlockSafepointAudit (targetName : String)
    (blocks : List DeferredSafepointBlock)
    (srcProbes : List SafepointSourceProbe := []) : Verdict :=
  if blocks.isEmpty && srcProbes.isEmpty then
    .vacuous s!"target '{targetName}' provided zero spinlock-safepoint blocks or source probes"
  else
    let missingAnchors := srcProbes.filterMap fun p =>
      let (cnt, _) := extractSafepointBlocksFromSource p
      if p.requireAnchorMatch && cnt == 0 then some (p.label, p.filePath, p.functionAnchor)
      else none
    if !missingAnchors.isEmpty then
      .rejected "safepoint-source-anchor-missing"
        s!"{missingAnchors.length} safepoint source anchor(s) matched zero lines"
        (Json.mkObj
          [ ("missingAnchors", .arr (missingAnchors.toArray.map fun (lbl, fp, anc) =>
              Json.mkObj [("label", .str lbl), ("file", .str fp), ("anchor", .str anc)])) ])
    else
      let extracted := srcProbes.flatMap fun p => (extractSafepointBlocksFromSource p).2
      let allBlocks := blocks ++ extracted
      let violations := allBlocks.filterMap fun b =>
        let st := runDeferred b
        if st.safepointUnderLock then
          some (b.name, st.firstViolationStep.getD st.stepIndex, st.lockDepth)
        else
          none
      if !violations.isEmpty then
        .refuted s!"spinlock-safepoint-deadlock:{violations.length}"
          (Json.mkObj
            [ ("schema", .str "leanpoo.safepoint-deadlock.v1"),
              ("violationCount", Lean.toJson violations.length),
              ("witnesses", .arr (violations.toArray.map fun (nm, stepIdx, depth) =>
                Json.mkObj
                  [ ("block", .str nm),
                    ("violationStep", Lean.toJson stepIdx),
                    ("finalLockDepth", Lean.toJson depth),
                    ("hint", .str "release spinlock AND establish a call boundary before re-acquiring so deferred safepoints flush while lockDepth == 0") ])) ])
      else
        .passed (Json.mkObj
          [ ("blocksChecked", Lean.toJson allBlocks.length),
            ("sourceProbesChecked", Lean.toJson srcProbes.length),
            ("deadlockViolations", Lean.toJson (0 : Nat)) ])

/-- **Soundness of Spinlock-Safepoint Rejection**: any explicit block whose
compiler-lowered execution fires a safepoint under lock causes
`evalSpinlockSafepointAudit` to reject (`.isPassed = false`). -/
theorem evalSpinlockSafepointAudit_rejects_unsafe_block
    (targetName : String) (blocks : List DeferredSafepointBlock)
    (b : DeferredSafepointBlock)
    (hMem : b ∈ blocks) (hUnsafe : b.isSafepointSafe = false) :
    (evalSpinlockSafepointAudit targetName blocks []).isPassed = false := by
  unfold evalSpinlockSafepointAudit
  unfold DeferredSafepointBlock.isSafepointSafe at hUnsafe
  have hFlag : (runDeferred b).safepointUnderLock = true := by
    cases h : (runDeferred b).safepointUnderLock with
    | true => rfl
    | false => rw [h] at hUnsafe; cases hUnsafe
  have hNonEmp : blocks.isEmpty = false := by
    cases blocks with
    | nil => cases hMem
    | cons _ _ => rfl
  simp only [hNonEmp, List.isEmpty_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.filterMap_nil, List.flatMap_nil, List.append_nil]
  have hViolMem : (b.name, (runDeferred b).firstViolationStep.getD (runDeferred b).stepIndex,
      (runDeferred b).lockDepth) ∈
      blocks.filterMap (fun blk =>
        let st := runDeferred blk
        if st.safepointUnderLock then
          some (blk.name, st.firstViolationStep.getD st.stepIndex, st.lockDepth)
        else none) := by
    rw [List.mem_filterMap]; refine ⟨b, hMem, ?_⟩
    simp [hFlag]
  have hViolNotEmp : (blocks.filterMap fun blk =>
      let st := runDeferred blk
      if st.safepointUnderLock then
        some (blk.name, st.firstViolationStep.getD st.stepIndex, st.lockDepth)
      else none).isEmpty = false := by
    cases hV : blocks.filterMap (fun blk =>
        let st := runDeferred blk
        if st.safepointUnderLock then
          some (blk.name, st.firstViolationStep.getD st.stepIndex, st.lockDepth)
        else none) with
    | nil => rw [hV] at hViolMem; cases hViolMem
    | cons _ _ => rfl
  simp [hViolNotEmp, Verdict.isPassed]

def decodeSafepointOpJ : Json → Except String SafepointOp
  | .str "acquireSpinlock" => .ok .acquireSpinlock
  | .str "releaseSpinlock" => .ok .releaseSpinlock
  | .str "heapAlloc" => .ok .heapAlloc
  | .str "callBoundary" => .ok .callBoundary
  | .str "immediateSafepoint" => .ok .immediateSafepoint
  | .str "tailJump" => .ok .tailJump
  | .str "nonAllocWork" => .ok .nonAllocWork
  | other => .error s!"unknown SafepointOp: {other.compress}"

def decodeDeferredSafepointBlockJ (j : Json) : Except String DeferredSafepointBlock := do
  let name ← dsReqStr j "name"
  let ops ← match j.getObjVal? "ops" with
    | .ok (.arr xs) => xs.toList.mapM decodeSafepointOpJ
    | _ => .error s!"spinlockSafepointBlock '{name}' missing 'ops' array"
  pure
    { name := name
      entryLockDepth := dsOptNat j "entryLockDepth" 0
      ops := ops
      peerSpinsNonPreemptable := dsOptBool j "peerSpinsNonPreemptable" true }

def decodeSafepointSourceProbeJ (j : Json) : Except String SafepointSourceProbe := do
  let label ← dsReqStr j "label"
  let src ← dsReqStr j "sourceText"
  pure
    { label := label
      filePath := dsOptStr j "filePath" "<host>"
      sourceText := src
      functionAnchor := dsOptStr j "functionAnchor" ""
      windowLines := dsOptNat j "windowLines" 80
      entryLockDepth := dsOptNat j "entryLockDepth" 0
      acquireToken := dsOptStr j "acquireToken" ""
      releaseToken := dsOptStr j "releaseToken" ""
      allocToken := dsOptStr j "allocToken" ""
      callBoundaryToken := dsOptStr j "callBoundaryToken" ""
      immediateSafepointToken := dsOptStr j "immediateSafepointToken" ""
      tailJumpToken := dsOptStr j "tailJumpToken" ""
      requireAnchorMatch := dsOptBool j "requireAnchorMatch" true
      stripLineComments := dsOptBool j "stripLineComments" true }

def spinlockSafepointFromMetadata : Mixin Target :=
  addStage
    { name := "spinlock-safepoint"
      category := "deferred-safepoint-deadlock"
      sealed := false
      run := fun _ target =>
        let blocksE : Except String (List DeferredSafepointBlock) :=
          match target.metadata.getObjVal? "spinlockSafepointBlocks" with
          | .ok (.arr xs) => xs.toList.mapM decodeDeferredSafepointBlockJ
          | _ => .ok []
        let srcE : Except String (List SafepointSourceProbe) :=
          match target.metadata.getObjVal? "safepointSourceProbes" with
          | .ok (.arr xs) => xs.toList.mapM decodeSafepointSourceProbeJ
          | _ => .ok []
        match blocksE, srcE with
        | .error err, _ => .rejected "spinlock-safepoint-json-invalid" err target.metadata
        | _, .error err => .rejected "safepoint-source-json-invalid" err target.metadata
        | .ok blocks, .ok srcProbes =>
            evalSpinlockSafepointAudit target.name blocks srcProbes }

/-- Open `PrototypeRegistry` extension exposing `tiered-dispatch` and
`spinlock-safepoint` for dynamic JSON `prototypes+` composition. -/
def dispatchAndSafepointRegistry : PrototypeRegistry Target :=
  [ ("tiered-dispatch", tieredDispatchFromMetadata),
    ("spinlock-safepoint", spinlockSafepointFromMetadata) ]

/-! ## 3. Live Zero-CLI Quint Rust FFI Verification Bridges -/

/-- Compile a `TieredDispatchPolicy` plus its automatically derived MOP red-team
mutants and verify live via Zero-CLI Rust `quint_evaluator` FFI. -/
def verifyTieredDispatchQuintIO (sess : QuintBridgeSession)
    (pol : TieredDispatchPolicy)
    (maxSamples : Nat := 1000) (maxSteps : Nat := 16)
    (backend : BridgeSimBackend := .rust) :
    IO (Except String (QntSpec × QuintExecutionReceipt)) := do
  let posSpec := pol.toQntSpec
  let mutants := pol.deriveRedTeamMutants
  match ← verifyQntSuiteZeroCliIO sess posSpec mutants "invAll"
      maxSamples maxSteps (min maxSamples 400) (min maxSteps 12)
      backend backend with
  | .error e => pure (.error e)
  | .ok rec => pure (.ok (posSpec, rec))

/-- Compile a `DeferredSafepointBlock` plus its automatically derived MOP
deadlock mutants (deferred-past-relock + missing-unlock) and verify live via
Zero-CLI Rust `quint_evaluator` FFI. -/
def verifySpinlockSafepointQuintIO (sess : QuintBridgeSession)
    (b : DeferredSafepointBlock)
    (maxSamples : Nat := 1000) (maxSteps : Nat := 16)
    (backend : BridgeSimBackend := .rust) :
    IO (Except String (QntSpec × QuintExecutionReceipt)) := do
  let posSpec := b.toQntSpec
  let mutants := b.deriveDeadlockMutants
  match ← verifyQntSuiteZeroCliIO sess posSpec mutants "invAll"
      maxSamples maxSteps (min maxSamples 400) (min maxSteps 12)
      backend backend with
  | .error e => pure (.error e)
  | .ok rec => pure (.ok (posSpec, rec))

end LeanPoo.Challenge
