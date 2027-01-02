/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Executable Control & Kernel Axiom Audit for the Language-Agnostic Core
  Challenge Engine Upgrades:
  - `LeanPoo.Object.MOP.Generic` (`eval_mop_generic` & `MethodIndex.*_node_*`)
  - `LeanPoo.Challenge.StateMachine` (`FiniteMachine`)
  - `LeanPoo.Challenge.StructuralProbe` (`StructuredSurfaceProbe`, `DispatchTableProbe`)
  - `LeanPoo.Challenge.Generators` (`ChallengeGenerator`, `TableDivergenceSpec`,
    `BitmaskGuardSpec`, `FieldMaskParitySpec`, `checkStructuredConstraints`)
  - `LeanPoo.Challenge.ExecBridge` (`DifferentialExecProbe`)

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

import LeanPoo.Object.MOP
import LeanPoo.Challenge.StateMachine
import LeanPoo.Challenge.Audit

namespace Tests.ChallengeStructuralAndExec

open Lean (Json)
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Challenge
open LeanPoo.Challenge.Structural
open LeanPoo.Challenge.Generators
open LeanPoo.Challenge.ExecBridge

/-! ## 1. `eval_mop_generic` Central Tactic Verification -/

private inductive TargetAxis where
  | hostA
  deriving DecidableEq, Repr

private inductive OpAxis where
  | allowed
  | unknown
  deriving DecidableEq, Repr

private instance : C4Dispatch TargetAxis where
  precedence | .hostA => ["HostA", "Host"]

private instance : C4Dispatch OpAxis where
  precedence
    | .allowed => ["Allowed", "Op"]
    | .unknown => ["Unknown", "Op"]

private def demoMopPolicy : Generic (TargetAxis × OpAxis) Bool :=
  (Generic.binary (fun _ => false)).extend
    [ primary2 "Host" "Op" (fun _ _ => false),
      primary2 "HostA" "Allowed" (fun _ _ => true) ]

theorem mop_central_tactic_accepts :
    demoMopPolicy.eval (.hostA, .allowed) = true := by
  eval_mop_generic [demoMopPolicy]

theorem mop_central_tactic_rejects :
    demoMopPolicy.eval (.hostA, .unknown) = false := by
  eval_mop_generic [demoMopPolicy]

/-! ## 2. `FiniteMachine` Compact Builder Verification -/

private structure LockState where
  locked : Bool
  leaked : Bool
  deriving DecidableEq, Repr

private inductive LockAct where
  | acquire
  | release
  | bugLeak
  deriving DecidableEq, Repr

private def lockMachine : FiniteMachine LockState LockAct where
  name := "mini-lock"
  isInit := fun s => !s.locked && !s.leaked
  inv := fun s => !s.leaked
  states :=
    [ { locked := false, leaked := false },
      { locked := true,  leaked := false },
      { locked := true,  leaked := true  } ]
  stepFn := fun s =>
    if !s.locked then [(.acquire, { s with locked := true })]
    else [(.release, { s with locked := false })]
  threats := [{ name := "lock-leak", isAttack := fun s => s.leaked }]
  encodeState := fun s => Json.mkObj [("locked", .bool s.locked), ("leaked", .bool s.leaked)]
  encodeAction := fun a => .str (reprStr a)

private def lockSpec :=
  lockMachine.toBusinessSpec (by
    intro s a s' hInv hStep
    unfold lockMachine at hStep ⊢
    dsimp only at hInv hStep ⊢
    split at hStep <;> simp only [List.mem_singleton, Prod.mk.injEq] at hStep
    · rcases hStep with ⟨_, rfl⟩; exact hInv
    · rcases hStep with ⟨_, rfl⟩; exact hInv)

theorem finite_machine_positive_witness_passes :
    (lockMachine.positiveWitness lockSpec "acq-ok"
      { initial := { locked := false, leaked := false }
        steps := [(.acquire, { locked := true, leaked := false })] }).2 = true := by
  decide

private def buggyLockStep (s : LockState) : List (LockAct × LockState) :=
  [(.bugLeak, { s with locked := true, leaked := true })]

theorem finite_machine_mutant_killed_in_kernel :
    (lockMachine.mutantProbe lockSpec "mut-leak" buggyLockStep 4 32).killed = true := by
  decide

/-! ## 3. Language-Agnostic `StructuredSurfaceProbe` & `DispatchTableProbe` -/

private def sampleNodes : List StructuredNode :=
  [ { filePath := "mod.ir", line := 10, scope := "fn_a", head := "div_op", args := ["r16", "r16", "r17"] },
    { filePath := "mod.ir", line := 11, scope := "fn_a", head := "add_op", args := ["r16", "r0", "r1"] } ]

private def surfaceProbeOk : StructuredSurfaceProbe :=
  { label := "reg-surface"
    nodes := sampleNodes
    headOps := ["div_op", "add_op"]
    argPositions := [0, 1, 2]
    argFilter := fun s => s.toList.head? == some 'r'
    modeledSites := ["r16", "r17", "r0", "r1"] }

theorem structured_surface_discovers_exact_args :
    discoverStructuredSites surfaceProbeOk = ["r16", "r17", "r0", "r1"] := by
  decide

theorem structured_surface_passes_complete :
    (evalStructuredSurfaceProbes "demo" [surfaceProbeOk]).isPassed = true := by
  decide

private def leakyDispatchTable : DispatchTableProbe :=
  { label := "cmd-dispatch"
    handlerName := "translate_cmd"
    handledCases := ["3", "4"]
    requiredCases := ["3", "4", "1030"]
    hasDefault := true
    defaultFailsClosed := false
    rawPassthroughDetected := true }

theorem dispatch_table_catches_missing_open_and_passthrough :
    (auditDispatchTableProbe leakyDispatchTable).length = 3 := by
  decide

/-! ## 4. Generic Generator Algebra (Divergence, Bitmask, Parity, Structured Constraints) -/

private def sampleDivergence : TableDivergenceSpec :=
  { family := "cmd-table"
    handlerName := "translate_cmd"
    mappings :=
      [ { constName := "CMD_A", sourceVal := 3, targetVal := 3 },
        { constName := "CMD_B", sourceVal := 5, targetVal := 7 },
        { constName := "CMD_C", sourceVal := 9, targetVal := 5 } ]
    handledSourceVals := [3]
    rawPassthrough := true
    failClosedDefault := false }

theorem table_divergence_catches_passthrough_and_alias :
    (checkTableDivergence sampleDivergence).length = 2 := by
  decide

private def sampleConstraintsBad : List StructuredNode :=
  [ { filePath := "m.ir", line := 1, scope := "f", head := "mov", args := ["reserved_reg", "r0"] },
    { filePath := "m.ir", line := 2, scope := "f", head := "add", args := ["r0", "r0", "5000"] },
    { filePath := "m.ir", line := 3, scope := "f", head := "sub", args := ["sp", "sp", "8"] },
    { filePath := "m.ir", line := 4, scope := "f", head := "lbl", args := ["9"] },
    { filePath := "m.ir", line := 5, scope := "f", head := "lbl", args := ["9"] } ]

theorem structured_constraints_catches_all_four :
    (checkStructuredConstraints
      sampleConstraintsBad
      (forbiddenSymbols := ["reserved_reg"])
      (rangeRules := [{ ruleName := "imm12", heads := ["add"], argIndex := 2, minVal := 0, maxVal := 4095 }])
      (alignRules := [{ ruleName := "sp16", heads := ["sub"], matchArgsPrefix := ["sp", "sp"], argIndex := 2, modulus := 16 }])
      (uniqueDefHeads := ["lbl"])).length = 4 := by
  decide

/-! ## 5. Live `DifferentialExecProbe` Fail-Closed Verification -/

private def passingExecProbe : DifferentialExecProbe :=
  { label := "driver-ok"
    minCases := 10
    receipt :=
      { probeName := "driver-ok"
        command := "./driver"
        exitCode := 0
        casesTotal := 24
        casesPassed := 24
        firstMismatch? := none } }

private def failingExecProbe : DifferentialExecProbe :=
  { label := "driver-bug"
    minCases := 10
    receipt :=
      { probeName := "driver-bug"
        command := "./driver"
        exitCode := 0
        casesTotal := 24
        casesPassed := 23
        firstMismatch? := some
          { caseId := "case-1"
            input := "x"
            expected := "a"
            actual := "b"
            matched := false } } }

theorem diff_exec_passes_clean_receipt :
    (evalDifferentialExecProbes "demo" [passingExecProbe]).isPassed = true := by
  decide

theorem diff_exec_refutes_mismatch_receipt :
    (evalDifferentialExecProbes "demo" [failingExecProbe]).isPassed = false := by
  decide

/-! ## 6. Zero `sorryAx` / Zero `Lean.ofReduceBool` Axiom Audit -/

#print axioms mop_central_tactic_accepts
#print axioms finite_machine_mutant_killed_in_kernel
#print axioms structured_surface_passes_complete
#print axioms dispatch_table_catches_missing_open_and_passthrough
#print axioms table_divergence_catches_passthrough_and_alias
#print axioms structured_constraints_catches_all_four
#print axioms diff_exec_refutes_mismatch_receipt
#print axioms LeanPoo.Challenge.FiniteMachine.mutantProbe_killed_disproves_safety
#print axioms LeanPoo.Challenge.Structural.evalStructuredSurfaceProbes_rejects_violation
#print axioms LeanPoo.Challenge.Structural.evalDispatchTableProbes_rejects_finding
#print axioms LeanPoo.Challenge.Generators.evalChallengeGenerators_rejects_finding
#print axioms LeanPoo.Challenge.Generators.checkTableDivergence_catches_collision
#print axioms LeanPoo.Challenge.Generators.checkTableDivergence_catches_unhandled_divergent
#print axioms LeanPoo.Challenge.Generators.checkFallbackPassthrough_catches_raw_return
#print axioms LeanPoo.Challenge.Generators.checkBitmaskGuard_catches_unchecked
#print axioms LeanPoo.Challenge.Generators.checkNarrowingGuard_catches_unbounded_narrowing
#print axioms LeanPoo.Challenge.Generators.checkSymbolParity_catches_missing_symbol
#print axioms LeanPoo.Challenge.Generators.checkBackendCoverage_catches_missing_handler
#print axioms LeanPoo.Challenge.Generators.checkRegisterBalance_catches_unsaved_callee
#print axioms LeanPoo.Challenge.Generators.checkRegisterBalance_catches_unrestored_reg
#print axioms LeanPoo.Challenge.Generators.checkRegisterBalance_catches_forbidden_reg
#print axioms LeanPoo.Challenge.ExecBridge.evalDifferentialExec_passed_implies_all_ok

end Tests.ChallengeStructuralAndExec
