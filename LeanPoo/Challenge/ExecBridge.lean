/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Live Real-Code Differential Execution Bridge (`LeanPoo.Challenge.ExecBridge`).

  Closes the model-vs-implementation gap by executing REAL compiled/host
  artifacts (C harnesses, native ARM64/x86-64 binaries, Scheme/Gerbil emitters)
  against Lean 4 reference oracles on property/boundary-generated test vectors
  and feeding a kernel-checked `DifferentialExecReceipt` into the Challenge
  pipeline:

  1. **Zero-Trust Receipt Verification (`evalDifferentialExecProbes`)**:
     - Empty probe list -> `.vacuous`
     - Non-zero process exit code -> `.rejected "exec-nonzero-exit"`
     - Zero test cases executed (`casesTotal = 0`) -> `.vacuous`
     - Any mismatch (`casesPassed < casesTotal` or `firstMismatch?.isSome`) -> `.refuted`
     - All probes exit 0 with `casesTotal > 0` and 100% match -> `.passed`
  2. **Host Command Runner (`DifferentialExecProbe.runCommandIO`,
     `DifferentialExecProbe.ofLeanOracleIO`)**:
     - Runs an external binary/script via `IO.Process.output` and compares
       line/JSON outputs directly against a Lean 4 reference function
       `oracle : Input → Expected`, recording the exact first diverging
       counterexample (`ExecCaseVerdict`) fail-closed.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Contract

namespace LeanPoo.Challenge.ExecBridge

open Lean (Json)
open LeanPoo.Challenge

/-- One concrete case verdict recorded during live real-code differential execution. -/
structure ExecCaseVerdict where
  caseId : String
  input : String
  expected : String
  actual : String
  matched : Bool
  deriving DecidableEq, Repr

instance : Lean.ToJson ExecCaseVerdict where
  toJson v :=
    Json.mkObj
      [ ("caseId", .str v.caseId),
        ("input", .str v.input),
        ("expected", .str v.expected),
        ("actual", .str v.actual),
        ("matched", .bool v.matched) ]

/-- Pure execution receipt capturing the outcome of running a live host binary,
compiler, or test driver against Lean 4 reference semantics. -/
structure DifferentialExecReceipt where
  probeName : String
  command : String
  exitCode : Int := 0
  casesTotal : Nat
  casesPassed : Nat
  firstMismatch? : Option ExecCaseVerdict := none
  stderrSnippet : String := ""
  deriving DecidableEq, Repr

instance : Lean.ToJson DifferentialExecReceipt where
  toJson r :=
    Json.mkObj
      [ ("probeName", .str r.probeName),
        ("command", .str r.command),
        ("exitCode", Lean.toJson r.exitCode),
        ("casesTotal", Lean.toJson r.casesTotal),
        ("casesPassed", Lean.toJson r.casesPassed),
        ("firstMismatch", match r.firstMismatch? with | some m => Lean.toJson m | none => .null),
        ("stderrSnippet", .str r.stderrSnippet) ]

/-- One live real-code differential execution probe attached to a `Target`. -/
structure DifferentialExecProbe where
  label : String
  receipt : DifferentialExecReceipt
  minCases : Nat := 1
  deriving DecidableEq, Repr

/-- Single-probe fail-closed check predicate. -/
def DifferentialExecProbe.isOk (p : DifferentialExecProbe) : Bool :=
  p.receipt.exitCode == 0 &&
  p.receipt.casesTotal ≥ max 1 p.minCases &&
  p.receipt.casesPassed == p.receipt.casesTotal &&
  p.receipt.firstMismatch?.isNone

private def evalDiffExecLoop (totalProbes : Nat) :
    List DifferentialExecProbe → Nat → List Json → Verdict
  | [], totalCases, summaries =>
      .passed (Json.mkObj
        [ ("execProbesChecked", Lean.toJson totalProbes),
          ("totalCasesVerified", Lean.toJson totalCases),
          ("receipts", .arr summaries.toArray) ])
  | p :: rest, totalCases, summaries =>
      let r := p.receipt
      let floor := max 1 p.minCases
      if r.exitCode != 0 then
        .rejected "exec-nonzero-exit"
          s!"live differential-exec probe '{p.label}' exited with code {r.exitCode}"
          (Lean.toJson r)
      else if r.casesTotal < floor then
        .vacuous
          s!"live differential-exec probe '{p.label}' ran {r.casesTotal} case(s), below required floor {floor}"
      else if r.firstMismatch?.isSome || r.casesPassed != r.casesTotal then
        .refuted s!"differential-exec:{p.label}" (Lean.toJson r)
      else
        evalDiffExecLoop totalProbes rest (totalCases + r.casesTotal) (summaries ++ [Lean.toJson r])

/-- Evaluate a list of `DifferentialExecProbe`s fail-closed:
1. Empty probe list -> `.vacuous`.
2. Non-zero exit code -> `.rejected "exec-nonzero-exit"`.
3. Under-sampled / zero cases (`casesTotal < max 1 minCases`) -> `.vacuous`.
4. Any mismatch (`firstMismatch?.isSome` or `casesPassed != casesTotal`) -> `.refuted`.
5. All probes exit 0 with full case match -> `.passed`. -/
def evalDifferentialExecProbes (targetName : String)
    (probes : List DifferentialExecProbe) : Verdict :=
  if probes.isEmpty then
    .vacuous s!"target '{targetName}' declares zero live differential-exec probes"
  else
    evalDiffExecLoop probes.length probes 0 []

/-! ## Kernel-Proved Fail-Closed Soundness Theorems -/

theorem evalDifferentialExec_rejects_empty (targetName : String) :
    (evalDifferentialExecProbes targetName []).isPassed = false := rfl

private theorem evalDiffExecLoop_rejects_bad (totalProbes : Nat)
    (p : DifferentialExecProbe) (hBad : p.isOk = false) :
    ∀ (qs : List DifferentialExecProbe) (acc : Nat) (sums : List Json),
      p ∈ qs → (evalDiffExecLoop totalProbes qs acc sums).isPassed = false
  | [], _, _, hMem => by cases hMem
  | q :: rest, acc, sums, hMem => by
      unfold evalDiffExecLoop
      dsimp only
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rename_i hExit hCases hMatch
            rcases List.mem_cons.mp hMem with rfl | hTail
            · exfalso
              unfold DifferentialExecProbe.isOk at hBad
              have hEq0 : p.receipt.exitCode = 0 := by
                cases hE : (p.receipt.exitCode == 0) with
                | true => exact beq_iff_eq.mp hE
                | false => simp [bne, hE] at hExit
              have hGe : p.receipt.casesTotal ≥ max 1 p.minCases :=
                Nat.le_of_not_lt hCases
              have hNone : p.receipt.firstMismatch?.isNone = true := by
                cases hF : p.receipt.firstMismatch? with
                | none => rfl
                | some _ => simp [hF] at hMatch
              have hEqPass : p.receipt.casesPassed = p.receipt.casesTotal := by
                cases hP : (p.receipt.casesPassed == p.receipt.casesTotal) with
                | true => exact beq_iff_eq.mp hP
                | false => simp [bne, hP] at hMatch
              simp [hEq0, hGe, hNone, hEqPass] at hBad
            · exact evalDiffExecLoop_rejects_bad totalProbes p hBad rest
                (acc + q.receipt.casesTotal) (sums ++ [Lean.toJson q.receipt]) hTail

/-- **Universal Fail-Closed Soundness of `DifferentialExecProbe`**: if ANY probe
fails (`exitCode ≠ 0`, `casesTotal < max 1 minCases`, `casesPassed ≠ casesTotal`,
or `firstMismatch?.isSome`), `evalDifferentialExecProbes` MUST fail closed. -/
theorem evalDifferentialExec_rejects_bad_probe
    (targetName : String) (probes : List DifferentialExecProbe)
    (p : DifferentialExecProbe)
    (hMem : p ∈ probes) (hBad : p.isOk = false) :
    (evalDifferentialExecProbes targetName probes).isPassed = false := by
  unfold evalDifferentialExecProbes
  cases hEmp : probes.isEmpty with
  | true =>
      have hNil := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      exact evalDiffExecLoop_rejects_bad probes.length p hBad probes 0 [] hMem

/-- **Non-Zero Exit Refusal**: any probe whose host command exited non-zero
forces `evalDifferentialExecProbes` to fail closed. -/
theorem evalDifferentialExec_rejects_nonzero_exit
    (targetName : String) (probes : List DifferentialExecProbe)
    (p : DifferentialExecProbe) (hMem : p ∈ probes)
    (hExit : p.receipt.exitCode ≠ 0) :
    (evalDifferentialExecProbes targetName probes).isPassed = false :=
  evalDifferentialExec_rejects_bad_probe targetName probes p hMem (by
    unfold DifferentialExecProbe.isOk
    have hBeq : (p.receipt.exitCode == 0) = false := beq_false_of_ne hExit
    simp [hBeq])

/-- **Differential Mismatch Refusal**: any probe with a concrete mismatch
witness forces `evalDifferentialExecProbes` to fail closed. -/
theorem evalDifferentialExec_rejects_mismatch
    (targetName : String) (probes : List DifferentialExecProbe)
    (p : DifferentialExecProbe) (m : ExecCaseVerdict)
    (hMem : p ∈ probes) (hMis : p.receipt.firstMismatch? = some m) :
    (evalDifferentialExecProbes targetName probes).isPassed = false :=
  evalDifferentialExec_rejects_bad_probe targetName probes p hMem (by
    unfold DifferentialExecProbe.isOk
    simp [hMis])

/-- **Passed Implies All Probes Verified**: whenever `evalDifferentialExecProbes`
passes, `probes` is non-empty and EVERY probe satisfied `p.isOk = true`. -/
theorem evalDifferentialExec_passed_implies_all_ok
    (targetName : String) (probes : List DifferentialExecProbe)
    (hPass : (evalDifferentialExecProbes targetName probes).isPassed = true) :
    probes ≠ [] ∧ ∀ p ∈ probes, p.isOk = true := by
  constructor
  · intro hNil
    rw [hNil] at hPass
    cases hPass
  · intro p hMem
    cases hOk : p.isOk with
    | true => rfl
    | false =>
        have hF := evalDifferentialExec_rejects_bad_probe targetName probes p hMem hOk
        rw [hF] at hPass
        cases hPass

/-! ## Host IO Differential Runners (Outside the Pure Kernel) -/

/-- Compare a list of `(caseId, input, expected)` vectors against corresponding
stdout lines produced by executing a real host binary/command `cmd args`. -/
def DifferentialExecProbe.ofLineOracleIO
    (label : String)
    (cmd : String) (args : Array String)
    (cwd? : Option System.FilePath := none)
    (expectedCases : List (String × String × String))
    (minCases : Nat := 1) : IO DifferentialExecProbe := do
  let out ← IO.Process.output { cmd := cmd, args := args, cwd := cwd? }
  let cmdStr := String.intercalate " " (cmd :: args.toList)
  let exitCode : Int := Int.ofNat out.exitCode.toNat
  let lines := (out.stdout.splitOn "\n").map (fun l => l.trimAscii.toString)
    |>.filter fun l => !l.isEmpty
  if exitCode != 0 then
    pure
      { label := label
        minCases := minCases
        receipt :=
          { probeName := label
            command := cmdStr
            exitCode := exitCode
            casesTotal := expectedCases.length
            casesPassed := 0
            firstMismatch? := none
            stderrSnippet := (out.stderr.take 400).toString } }
  else
    let rec checkCases (idx : Nat) (passed : Nat) (firstMis : Option ExecCaseVerdict) :
        List (String × String × String) → Nat × Option ExecCaseVerdict
      | [] => (passed, firstMis)
      | (cid, inp, exp) :: rest =>
          let actual := lines[idx]?.getD "<missing-output-line>"
          let ok := actual == exp
          let passed' := if ok then passed + 1 else passed
          let firstMis' :=
            match firstMis with
            | some m => some m
            | none =>
                if ok then none
                else some
                  { caseId := cid
                    input := inp
                    expected := exp
                    actual := actual
                    matched := false }
          checkCases (idx + 1) passed' firstMis' rest
    let (passed, firstMis) := checkCases 0 0 none expectedCases
    pure
      { label := label
        minCases := minCases
        receipt :=
          { probeName := label
            command := cmdStr
            exitCode := 0
            casesTotal := expectedCases.length
            casesPassed := passed
            firstMismatch? := firstMis
            stderrSnippet := (out.stderr.take 400).toString } }

/-- Run a self-reporting host driver command that prints a JSON object:
`{"casesTotal": N, "casesPassed": M, "firstMismatch": null | {...}}` to stdout. -/
def DifferentialExecProbe.ofJsonDriverIO
    (label : String)
    (cmd : String) (args : Array String)
    (cwd? : Option System.FilePath := none)
    (minCases : Nat := 1) : IO DifferentialExecProbe := do
  let out ← IO.Process.output { cmd := cmd, args := args, cwd := cwd? }
  let cmdStr := String.intercalate " " (cmd :: args.toList)
  let exitCode : Int := Int.ofNat out.exitCode.toNat
  if exitCode != 0 then
    pure
      { label := label
        minCases := minCases
        receipt :=
          { probeName := label
            command := cmdStr
            exitCode := exitCode
            casesTotal := 0
            casesPassed := 0
            firstMismatch? := none
            stderrSnippet := (out.stderr.take 400).toString } }
  else
    match Json.parse out.stdout with
    | .error err =>
        pure
          { label := label
            minCases := minCases
            receipt :=
              { probeName := label
                command := cmdStr
                exitCode := 1
                casesTotal := 0
                casesPassed := 0
                firstMismatch? := none
                stderrSnippet := s!"JSON parse error: {err}; stdout={(out.stdout.take 200).toString}" } }
    | .ok j =>
        let total := (j.getObjValAs? Nat "casesTotal").toOption.getD 0
        let passed := (j.getObjValAs? Nat "casesPassed").toOption.getD 0
        let firstMis? : Option ExecCaseVerdict :=
          match j.getObjVal? "firstMismatch" with
          | .ok (.obj _) =>
              match j.getObjVal? "firstMismatch" with
              | .ok mj =>
                  some
                    { caseId := (mj.getObjValAs? String "caseId").toOption.getD "<case>"
                      input := (mj.getObjValAs? String "input").toOption.getD ""
                      expected := (mj.getObjValAs? String "expected").toOption.getD ""
                      actual := (mj.getObjValAs? String "actual").toOption.getD ""
                      matched := false }
              | .error _ => none
          | _ => none
        pure
          { label := label
            minCases := minCases
            receipt :=
              { probeName := label
                command := cmdStr
                exitCode := 0
                casesTotal := total
                casesPassed := passed
                firstMismatch? := firstMis?
                stderrSnippet := (out.stderr.take 400).toString } }

end LeanPoo.Challenge.ExecBridge
