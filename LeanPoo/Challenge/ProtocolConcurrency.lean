/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Host Phase-Order, Mode-Capability Inheritance, Positional Callsite Arg-Order &
  Preemptive Protocol Zero-CLI Quint FFI Challenges (`LeanPoo.Challenge.ProtocolConcurrency`).

  Modular companion to `LeanPoo.Challenge.Concurrency` providing:
  1. `PhaseOrderSourceProbe` (`phase-order-audit`): verifies strict token
     ordering inside anchored host function windows (catching in-place buffer
     compaction clobbers and flush-before-decrement violations).
  2. `ModeCapabilityMatrixBundle` (`mode-capability-matrix`): audits Scheme-MOP
     mode-inheritance capability completeness paired with host guards.
  3. `CallsiteArgOrderProbe` (`callsite-arg-order`): balanced S-expression and
     C-callsite positional-argument arity/order/pattern verifier catching
     swapped arguments and unguarded raw store escapes.
  4. Zero-CLI Rust `quint_evaluator` FFI live verification runners for
     `LockFreeSlotConfig`, `InPlaceCompactionProtocol`, and `ModeCapabilityMatrix`.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Challenge.Concurrency
import LeanPoo.Business.ProtocolConcurrency

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint
open LeanPoo.Quint.Bridge

set_option genSizeOf false
set_option genInjectivity false

private def strHasSub (hay needle : String) : Bool :=
  if needle.isEmpty then true
  else (hay.splitOn needle).length > 1

private def jReqStrP (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then .error s!"empty '{k}'" else .ok s
  | _ => .error s!"missing string '{k}'"

private def jOptStrP (j : Json) (k d : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def jOptNatP (j : Json) (k : String) (d : Nat) : Nat :=
  match j.getObjVal? k with
  | .ok v => (jNatOfJson? v).getD d
  | _ => d

private def jOptBoolP (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def jStrArrP (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr xs) => xs.toList.filterMap fun | .str s => some s | _ => none
  | _ => []

/-! ## 1. Live Host Phase-Order Audit (`PhaseOrderSourceProbe`) -/

/-- Live host-source phase-order probe verifying that inside every occurrence
of `functionAnchor` (within `[anchor, anchor + windowLines]`), `firstToken`
appears strictly BEFORE `secondToken`. -/
structure PhaseOrderSourceProbe where
  label : String
  filePath : String := "<host>"
  sourceText : String
  functionAnchor : String
  windowLines : Nat := 120
  firstToken : String
  secondToken : String
  requireAnchorMatch : Bool := true
  deriving BEq, Repr

/-- Scan `p.sourceText` for every `functionAnchor` window and verify
`firstToken` appears strictly before `secondToken`. -/
def scanPhaseOrderProbe (p : PhaseOrderSourceProbe) : Nat × List (Nat × String) :=
  let lines := p.sourceText.splitOn "\n"
  let indexed := (List.range lines.length).zip lines
  let anchors :=
    if p.functionAnchor.isEmpty then
      if lines.isEmpty then [] else [0]
    else
      indexed.filterMap fun (idx, line) =>
        if strHasSub line p.functionAnchor then some idx else none
  let failures := anchors.filterMap fun startIdx =>
    let window :=
      if p.functionAnchor.isEmpty then indexed
      else (indexed.drop startIdx).take (p.windowLines + 1)
    let firstIdx? := (window.find? fun (_, l) => strHasSub l p.firstToken).map Prod.fst
    let secondIdx? := (window.find? fun (_, l) => strHasSub l p.secondToken).map Prod.fst
    match firstIdx?, secondIdx? with
    | none, _ => some (startIdx + 1, s!"missing firstToken '{p.firstToken}'")
    | _, none => some (startIdx + 1, s!"missing secondToken '{p.secondToken}'")
    | some i1, some i2 =>
        if i1 < i2 then none
        else if i1 == i2 then
          let lineText := (window.find? fun (i, _) => i == i1).map Prod.snd |>.getD ""
          let parts := lineText.splitOn p.firstToken
          match parts with
          | _ :: rest =>
              if rest.any (fun r => strHasSub r p.secondToken) then none
              else some (i1 + 1, s!"'{p.secondToken}' precedes '{p.firstToken}' on same line")
          | [] => some (i1 + 1, s!"'{p.firstToken}' not before '{p.secondToken}'")
        else
          some (i2 + 1, s!"'{p.secondToken}' (line {i2 + 1}) precedes '{p.firstToken}' (line {i1 + 1})")
  (anchors.length, failures)

/-- Fail-closed evaluator for live host phase-order probes. -/
def evalPhaseOrderProbes (suiteName : String) (probes : List PhaseOrderSourceProbe) : Verdict :=
  if probes.isEmpty then
    .vacuous s!"phase-order suite '{suiteName}' has zero probes"
  else
    let scanned := probes.map fun p => (p, scanPhaseOrderProbe p)
    match scanned.find? fun (p, anchors, _) => p.requireAnchorMatch && anchors == 0 with
    | some (vac, _, _) =>
        .vacuous s!"phase-order probe '{vac.label}' found 0 occurrences of anchor '{vac.functionAnchor}' in '{vac.filePath}'"
    | none =>
        match scanned.find? fun (_, _, fails) => !fails.isEmpty with
        | some (badP, _, (ln, detail) :: _) =>
            .refuted s!"phase-order:{suiteName}:{badP.label}"
              (Json.mkObj
                [ ("probe", .str badP.label),
                  ("filePath", .str badP.filePath),
                  ("functionAnchor", .str badP.functionAnchor),
                  ("line", Lean.toJson ln),
                  ("detail", .str detail) ])
        | _ =>
            .passed (Json.mkObj
              [ ("suite", .str suiteName),
                ("probesChecked", Lean.toJson probes.length) ])

theorem evalPhaseOrderProbes_passed_implies_all_ok (suiteName : String)
    (probes : List PhaseOrderSourceProbe)
    (hPass : (evalPhaseOrderProbes suiteName probes).isPassed = true) :
    probes ≠ [] ∧ ∀ p ∈ probes, (scanPhaseOrderProbe p).2 = [] := by
  unfold evalPhaseOrderProbes at hPass
  split at hPass
  · simp [Verdict.isPassed] at hPass
  · rename_i hNonEmpty
    have hNe : probes ≠ [] := by
      intro hNil; subst hNil; simp at hNonEmpty
    refine ⟨hNe, ?_⟩
    dsimp only at hPass
    split at hPass
    · simp [Verdict.isPassed] at hPass
    · split at hPass
      · simp [Verdict.isPassed] at hPass
      · rename_i hNoFail
        intro p hp
        cases hFails : (scanPhaseOrderProbe p).2 with
        | nil => rfl
        | cons x xs =>
            exfalso
            cases hFind : (probes.map (fun p => (p, scanPhaseOrderProbe p))).find? (fun e => !e.2.2.isEmpty) with
            | none =>
                have hN := List.find?_eq_none.mp hFind (p, scanPhaseOrderProbe p) (List.mem_map_of_mem hp)
                simp [hFails] at hN
            | some hit =>
                rcases hit with ⟨hp1, hn1, hfl⟩
                cases hfl with
                | nil =>
                    have hS := List.find?_some hFind
                    simp at hS
                | cons y ys =>
                    rcases y with ⟨ln, det⟩
                    exact hNoFail hp1 hn1 ln det ys hFind

/-! ## 2. Mode-Capability Inheritance Challenge (`ModeCapabilityMatrixBundle`) -/

/-- Host-bound mode-capability inheritance audit bundle. -/
structure ModeCapabilityMatrixBundle where
  matrix : ModeCapabilityMatrix
  hostGuards : List HostGuardProbe := []

def collectModeCapabilityGaps (b : ModeCapabilityMatrixBundle) : List String :=
  let matGaps := b.matrix.missingInherited.map fun g =>
    s!"missing-inherited-cap:{b.matrix.name}:{g.parentMode}->{g.childMode}:{g.capability}"
  let hostGaps := b.hostGuards.flatMap fun g =>
    (evalCallsiteGuardOnText g.spec g.sourceText).map fun pair =>
      s!"host-mode-guard:{g.label}:{g.filePath}:{pair.1}:{pair.2}"
  matGaps ++ hostGaps

def evalModeCapabilityMatrix (b : ModeCapabilityMatrixBundle) : Verdict :=
  if b.matrix.inheritance.isEmpty || b.matrix.capabilities.isEmpty then
    .vacuous s!"mode-capability matrix '{b.matrix.name}' has empty inheritance or capabilities"
  else
    match collectModeCapabilityGaps b with
    | [] =>
        .passed (Json.mkObj
          [ ("matrix", .str b.matrix.name),
            ("modes", Lean.toJson b.matrix.modes.length),
            ("capabilities", Lean.toJson b.matrix.capabilities.length),
            ("inheritanceEdges", Lean.toJson b.matrix.inheritance.length),
            ("exemptions", Lean.toJson b.matrix.exemptions.length),
            ("hostGuards", Lean.toJson b.hostGuards.length) ])
    | g :: rest => .openGap (g :: rest)

theorem evalModeCapabilityMatrix_passed_implies_complete
    (b : ModeCapabilityMatrixBundle)
    (hPass : (evalModeCapabilityMatrix b).isPassed = true) :
    ∀ edge ∈ b.matrix.inheritance, ∀ cap ∈ b.matrix.capabilities,
      b.matrix.supports edge.parentMode cap = true →
      b.matrix.supports edge.childMode cap = true ∨ b.matrix.isExempt edge.childMode cap = true := by
  unfold evalModeCapabilityMatrix at hPass
  split at hPass
  · simp [Verdict.isPassed] at hPass
  · cases hGaps : collectModeCapabilityGaps b with
    | cons _ _ => simp [hGaps, Verdict.isPassed] at hPass
    | nil =>
        unfold collectModeCapabilityGaps at hGaps
        have hMapNil : (b.matrix.missingInherited.map fun g =>
            s!"missing-inherited-cap:{b.matrix.name}:{g.parentMode}->{g.childMode}:{g.capability}") = [] :=
          (List.append_eq_nil_iff.mp hGaps).1
        exact b.matrix.missingInherited_nil_iff.mp (List.map_eq_nil_iff.mp hMapNil)

/-! ## 3. Positional Callsite Argument-Order & Barrier Hygiene Probe -/

/-- Syntax flavor supported by `CallsiteArgOrderProbe`. -/
inductive CallSyntaxKind where
  | sexpr
  | cCall
  deriving DecidableEq, Repr

/-- Generic callsite positional-argument contract probe scanning live Scheme
S-expression `(callee a0 a1 ...)` or C-style `callee(a0, a1, ...)` calls for
arity, argument-order swaps, and forbidden target patterns. -/
structure CallsiteArgOrderProbe where
  label : String
  filePath : String := "<host>"
  sourceText : String
  syntaxKind : CallSyntaxKind := .sexpr
  callee : String
  minArity : Nat := 1
  argIndex : Nat := 0
  allowedArgExact : List String := []
  allowedArgPrefixes : List String := []
  forbiddenArgExact : List String := []
  forbiddenArgSubstrings : List String := []
  allowLineExceptions : List String := []
  requireNonEmptyMatches : Bool := true
  deriving BEq, Repr

private def splitBalancedSexprArgs (chars : List Char) : List String :=
  let rec go (cs : List Char) (depth : Nat) (inStr esc : Bool)
      (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
        let tok := String.ofList cur.reverse |>.trimAscii |>.toString
        if tok.isEmpty then acc.reverse else (tok :: acc).reverse
    | c :: rest =>
        if inStr then
          if esc then go rest depth true false (c :: cur) acc
          else if c == '\\' then go rest depth true true (c :: cur) acc
          else if c == '"' then go rest depth false false (c :: cur) acc
          else go rest depth true false (c :: cur) acc
        else if c == '"' then
          go rest depth true false (c :: cur) acc
        else if c == '(' || c == '[' then
          go rest (depth + 1) false false (c :: cur) acc
        else if c == ')' || c == ']' then
          if depth == 0 then
            let tok := String.ofList cur.reverse |>.trimAscii |>.toString
            if tok.isEmpty then acc.reverse else (tok :: acc).reverse
          else
            go rest (depth - 1) false false (c :: cur) acc
        else if depth == 0 && (c == ' ' || c == '\t' || c == '\n' || c == '\r') then
          let tok := String.ofList cur.reverse |>.trimAscii |>.toString
          if tok.isEmpty then go rest 0 false false [] acc
          else go rest 0 false false [] (tok :: acc)
        else
          go rest depth false false (c :: cur) acc
  go chars 0 false false [] []

private def splitBalancedCCallArgs (chars : List Char) : List String :=
  let rec go (cs : List Char) (depth : Nat) (inStr esc : Bool)
      (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
        let tok := String.ofList cur.reverse |>.trimAscii |>.toString
        if tok.isEmpty then acc.reverse else (tok :: acc).reverse
    | c :: rest =>
        if inStr then
          if esc then go rest depth true false (c :: cur) acc
          else if c == '\\' then go rest depth true true (c :: cur) acc
          else if c == '"' then go rest depth false false (c :: cur) acc
          else go rest depth true false (c :: cur) acc
        else if c == '"' then
          go rest depth true false (c :: cur) acc
        else if c == '(' || c == '[' || c == '{' then
          go rest (depth + 1) false false (c :: cur) acc
        else if c == ')' || c == ']' || c == '}' then
          if depth == 0 then
            let tok := String.ofList cur.reverse |>.trimAscii |>.toString
            if tok.isEmpty then acc.reverse else (tok :: acc).reverse
          else
            go rest (depth - 1) false false (c :: cur) acc
        else if depth == 0 && c == ',' then
          let tok := String.ofList cur.reverse |>.trimAscii |>.toString
          go rest 0 false false [] (tok :: acc)
        else
          go rest depth false false (c :: cur) acc
  go chars 0 false false [] []

private def stripLineComment (kind : CallSyntaxKind) (line : String) : String :=
  match kind with
  | .sexpr => (line.splitOn ";").headD line
  | .cCall =>
      let s1 := (line.splitOn "//").headD line
      (s1.splitOn "/*").headD s1

private def argSatisfiesProbe (p : CallsiteArgOrderProbe) (arg : String) : Bool :=
  let exactOk :=
    (p.allowedArgExact.isEmpty && p.allowedArgPrefixes.isEmpty) ||
    p.allowedArgExact.contains arg ||
    p.allowedArgPrefixes.any (fun pfx => !pfx.isEmpty && arg.startsWith pfx)
  let forbidExactBad := p.forbiddenArgExact.contains arg
  let forbidSubBad := p.forbiddenArgSubstrings.any (fun sub => !sub.isEmpty && strHasSub arg sub)
  exactOk && !forbidExactBad && !forbidSubBad

/-- Extract all calls matching `p.callee` in `p.sourceText` (skipping comments
and `allowLineExceptions`), returning `(matchCount, list of (1-indexed line, argText, detail) failures)`. -/
def scanCallsiteArgOrderProbe (p : CallsiteArgOrderProbe) :
    Nat × List (Nat × String × String) :=
  let rawLines := p.sourceText.splitOn "\n"
  let indexed := (List.range rawLines.length).zip rawLines
  let needle := match p.syntaxKind with
    | .sexpr => s!"({p.callee}"
    | .cCall => s!"{p.callee}"
  let rec go (rows : List (Nat × String)) (matchesAcc : Nat)
      (failsAcc : List (Nat × String × String)) : Nat × List (Nat × String × String) :=
    match rows with
    | [] => (matchesAcc, failsAcc.reverse)
    | (idx, line) :: rest =>
        if p.allowLineExceptions.any (fun ex => !ex.isEmpty && strHasSub line ex) then
          go rest matchesAcc failsAcc
        else
          let code := stripLineComment p.syntaxKind line
          let parts := code.splitOn needle
          match parts with
          | [] | [_] => go rest matchesAcc failsAcc
          | _ :: tails =>
              let nextLines := String.intercalate " " ((rest.take 4).map Prod.snd)
              let (mAdd, fAdd) :=
                tails.foldl (fun (mCnt, fs) tailPart =>
                  let fullTail := tailPart ++ " " ++ nextLines
                  let tailChars := fullTail.toList
                  let validDelim := match p.syntaxKind, tailChars with
                    | .sexpr, c :: _ => c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == ')'
                    | .cCall, cs =>
                        let trimmed := cs.dropWhile fun c => c == ' ' || c == '\t'
                        match trimmed with
                        | '(' :: _ => true
                        | _ => false
                    | _, [] => false
                  if !validDelim then
                    (mCnt, fs)
                  else
                    let args := match p.syntaxKind with
                      | .sexpr => splitBalancedSexprArgs tailChars
                      | .cCall =>
                          let afterLParen := (tailChars.dropWhile fun c => c != '(').drop 1
                          splitBalancedCCallArgs afterLParen
                    if args.length < p.minArity then
                      (mCnt + 1, (idx + 1, String.intercalate " " args, s!"arity {args.length} < minArity {p.minArity}") :: fs)
                    else
                      match args[p.argIndex]? with
                      | none =>
                          (mCnt + 1, (idx + 1, "", s!"missing positional arg[{p.argIndex}]") :: fs)
                      | some argVal =>
                          if argSatisfiesProbe p argVal then
                            (mCnt + 1, fs)
                          else
                            (mCnt + 1, (idx + 1, argVal, s!"arg[{p.argIndex}]='{argVal}' violates positional contract for '{p.callee}'") :: fs)
                ) (0, [])
              go rest (matchesAcc + mAdd) (fAdd ++ failsAcc)
  go indexed 0 []

/-- Fail-closed evaluator for `CallsiteArgOrderProbe`s. -/
def evalCallsiteArgOrderProbes (suiteName : String)
    (probes : List CallsiteArgOrderProbe) : Verdict :=
  if probes.isEmpty then
    .vacuous s!"callsite-arg-order suite '{suiteName}' has zero probes"
  else
    let scanned := probes.map fun p => (p, scanCallsiteArgOrderProbe p)
    match scanned.find? fun (p, cnt, _) => p.requireNonEmptyMatches && cnt == 0 with
    | some (vac, _, _) =>
        .vacuous s!"callsite-arg-order probe '{vac.label}' matched 0 calls to '{vac.callee}' in '{vac.filePath}'"
    | none =>
        match scanned.find? fun (_, _, fails) => !fails.isEmpty with
        | some (badP, _, (ln, argVal, detail) :: _) =>
            .refuted s!"callsite-arg-order:{suiteName}:{badP.label}"
              (Json.mkObj
                [ ("probe", .str badP.label),
                  ("filePath", .str badP.filePath),
                  ("callee", .str badP.callee),
                  ("argIndex", Lean.toJson badP.argIndex),
                  ("line", Lean.toJson ln),
                  ("argValue", .str argVal),
                  ("detail", .str detail) ])
        | _ =>
            let totalMatches := scanned.foldl (fun acc (_, c, _) => acc + c) 0
            .passed (Json.mkObj
              [ ("suite", .str suiteName),
                ("probesChecked", Lean.toJson probes.length),
                ("callsVerified", Lean.toJson totalMatches) ])

theorem evalCallsiteArgOrderProbes_passed_implies_all_ok (suiteName : String)
    (probes : List CallsiteArgOrderProbe)
    (hPass : (evalCallsiteArgOrderProbes suiteName probes).isPassed = true) :
    probes ≠ [] ∧ ∀ p ∈ probes, (scanCallsiteArgOrderProbe p).2 = [] := by
  unfold evalCallsiteArgOrderProbes at hPass
  split at hPass
  · simp [Verdict.isPassed] at hPass
  · rename_i hNonEmpty
    have hNe : probes ≠ [] := by
      intro hNil; subst hNil; simp at hNonEmpty
    refine ⟨hNe, ?_⟩
    dsimp only at hPass
    split at hPass
    · simp [Verdict.isPassed] at hPass
    · split at hPass
      · simp [Verdict.isPassed] at hPass
      · rename_i hNoFail
        intro p hp
        cases hFails : (scanCallsiteArgOrderProbe p).2 with
        | nil => rfl
        | cons x xs =>
            exfalso
            cases hFind : (probes.map (fun p => (p, scanCallsiteArgOrderProbe p))).find? (fun e => !e.2.2.isEmpty) with
            | none =>
                have hN := List.find?_eq_none.mp hFind (p, scanCallsiteArgOrderProbe p) (List.mem_map_of_mem hp)
                simp [hFails] at hN
            | some hit =>
                rcases hit with ⟨hp1, hn1, hfl⟩
                cases hfl with
                | nil =>
                    have hS := List.find?_some hFind
                    simp at hS
                | cons y ys =>
                    rcases y with ⟨ln, av, det⟩
                    exact hNoFail hp1 hn1 ln av det ys hFind

/-! ## 4. Open Zero-Hardcoding Metadata Prototypes (`protocolConcurrencyRegistry`) -/

private def decodePhaseOrderProbeJ (j : Json) : Except String PhaseOrderSourceProbe := do
  let label ← jReqStrP j "label"
  let sourceText ← jReqStrP j "sourceText"
  let firstToken ← jReqStrP j "firstToken"
  let secondToken ← jReqStrP j "secondToken"
  let anchor := jOptStrP j "functionAnchor" ""
  .ok
    { label := label
      filePath := jOptStrP j "filePath" "<json>"
      sourceText := sourceText
      functionAnchor := anchor
      windowLines := jOptNatP j "windowLines" 120
      firstToken := firstToken
      secondToken := secondToken
      requireAnchorMatch := jOptBoolP j "requireAnchorMatch" (!anchor.isEmpty) }

private def decodeModeInheritanceEdgeJ (j : Json) : Except String ModeInheritanceEdge := do
  let parentMode ← jReqStrP j "parentMode"
  let childMode ← jReqStrP j "childMode"
  .ok { parentMode := parentMode, childMode := childMode }

private def decodeModeExemptionJ (j : Json) : Except String ModeCapabilityExemption := do
  let childMode ← jReqStrP j "childMode"
  let capability ← jReqStrP j "capability"
  let reason ← jReqStrP j "reason"
  .ok { childMode := childMode, capability := capability, reason := reason }

private def decodeStrPairArrJ (j : Json) (k : String) : Except String (List (String × String)) :=
  match j.getObjVal? k with
  | .ok (.arr xs) =>
      xs.toList.mapM fun
        | .arr #[.str a, .str b] => .ok (a, b)
        | _ => .error s!"{k}: expected [string, string] entries"
  | _ => .error s!"missing array '{k}'"

private def decodeCallsiteArgOrderProbeJ (j : Json) : Except String CallsiteArgOrderProbe := do
  let label ← jReqStrP j "label"
  let sourceText ← jReqStrP j "sourceText"
  let callee ← jReqStrP j "callee"
  let syntaxKind :=
    match jOptStrP j "syntaxKind" "sexpr" with
    | "cCall" | "c" | "C" => CallSyntaxKind.cCall
    | _ => CallSyntaxKind.sexpr
  .ok
    { label := label
      filePath := jOptStrP j "filePath" "<json>"
      sourceText := sourceText
      syntaxKind := syntaxKind
      callee := callee
      minArity := jOptNatP j "minArity" 1
      argIndex := jOptNatP j "argIndex" 0
      allowedArgExact := jStrArrP j "allowedArgExact"
      allowedArgPrefixes := jStrArrP j "allowedArgPrefixes"
      forbiddenArgExact := jStrArrP j "forbiddenArgExact"
      forbiddenArgSubstrings := jStrArrP j "forbiddenArgSubstrings"
      allowLineExceptions := jStrArrP j "allowLineExceptions"
      requireNonEmptyMatches := jOptBoolP j "requireNonEmptyMatches" true }

/-- Metadata-driven `"phase-order-audit"` prototype reading `"phaseOrderProbes"`. -/
def phaseOrderAuditFromMetadata : Mixin Target :=
  addStage
    { name := "phase-order-audit"
      category := "phase-order"
      sealed := false
      run := fun _ target =>
        match target.metadata.getObjVal? "phaseOrderProbes" with
        | .ok (.arr xs) =>
            match xs.toList.mapM decodePhaseOrderProbeJ with
            | .error err => .rejected "phase-order-json-invalid" err target.metadata
            | .ok probes => evalPhaseOrderProbes target.name probes
        | _ => .vacuous s!"target '{target.name}' metadata has no 'phaseOrderProbes' array" }

/-- Metadata-driven `"mode-capability-matrix"` prototype reading `"modeCapabilityMatrix"`. -/
def modeCapabilityMatrixFromMetadata : Mixin Target :=
  addStage
    { name := "mode-capability-matrix"
      category := "mode-capability"
      sealed := false
      run := fun _ target =>
        match target.metadata.getObjVal? "modeCapabilityMatrix" with
        | .ok mj =>
            match (do
              let name := jOptStrP mj "name" target.name
              let inheritance ← match mj.getObjVal? "inheritance" with
                | .ok (.arr xs) => xs.toList.mapM decodeModeInheritanceEdgeJ
                | _ => .error "modeCapabilityMatrix: missing 'inheritance'"
              let supported ← decodeStrPairArrJ mj "supported"
              let exemptions ← match mj.getObjVal? "exemptions" with
                | .ok (.arr xs) => xs.toList.mapM decodeModeExemptionJ
                | .error _ => .ok []
                | _ => .error "modeCapabilityMatrix: 'exemptions' must be an array"
              .ok { matrix :=
                      { name := name
                        modes := jStrArrP mj "modes"
                        capabilities := jStrArrP mj "capabilities"
                        inheritance := inheritance
                        supported := supported
                        exemptions := exemptions } : ModeCapabilityMatrixBundle }) with
            | .error err => .rejected "mode-capability-json-invalid" err mj
            | .ok bundle => evalModeCapabilityMatrix bundle
        | _ => .vacuous s!"target '{target.name}' metadata has no 'modeCapabilityMatrix' object" }

/-- Metadata-driven `"callsite-arg-order"` prototype reading `"callsiteArgOrderProbes"`. -/
def callsiteArgOrderFromMetadata : Mixin Target :=
  addStage
    { name := "callsite-arg-order"
      category := "callsite-arg-order"
      sealed := false
      run := fun _ target =>
        match target.metadata.getObjVal? "callsiteArgOrderProbes" with
        | .ok (.arr xs) =>
            match xs.toList.mapM decodeCallsiteArgOrderProbeJ with
            | .error err => .rejected "callsite-arg-order-json-invalid" err target.metadata
            | .ok probes => evalCallsiteArgOrderProbes target.name probes
        | _ => .vacuous s!"target '{target.name}' metadata has no 'callsiteArgOrderProbes' array" }

/-- Open registry extension exposing phase-order, mode-capability inheritance,
and positional callsite-arg-order prototypes. -/
def protocolConcurrencyRegistry : PrototypeRegistry Target :=
  [ ("phase-order-audit", phaseOrderAuditFromMetadata),
    ("mode-capability-matrix", modeCapabilityMatrixFromMetadata),
    ("callsite-arg-order", callsiteArgOrderFromMetadata) ]

/-! ## 5. Live Zero-CLI Quint Rust FFI Execution Bridges -/

/-- Compile a `LockFreeSlotConfig` into a preemptive multi-actor `QntSpec` plus
all 3 automatically derived MOP red-team mutants and verify live via Zero-CLI FFI. -/
def verifyLockFreeSlotProtocolQuintIO (sess : QuintBridgeSession)
    (cfg : LockFreeSlotConfig)
    (maxSamples : Nat := 2000) (maxSteps : Nat := 24)
    (backend : BridgeSimBackend := .rust) :
    IO (Except String (QntSpec × QuintExecutionReceipt)) := do
  let posSpec := cfg.toQntSpec
  let mutants := cfg.deriveProtocolMutants
  match ← verifyQntSuiteZeroCliIO sess posSpec mutants "invAll"
      maxSamples maxSteps (min maxSamples 800) (min maxSteps 20)
      backend backend with
  | .error e => pure (.error e)
  | .ok rec => pure (.ok (posSpec, rec))

/-- Compile an `InPlaceCompactionProtocol` plus its reversed-phase red-team
mutant and verify live via Zero-CLI FFI. -/
def verifyInPlaceCompactionQuintIO (sess : QuintBridgeSession)
    (proto : InPlaceCompactionProtocol)
    (maxSamples : Nat := 1000) (maxSteps : Nat := 16)
    (backend : BridgeSimBackend := .rust) :
    IO (Except String (QntSpec × QuintExecutionReceipt)) := do
  let posSpec := proto.toQntSpec
  let mutants := proto.deriveSwapPhaseMutants
  match ← verifyQntSuiteZeroCliIO sess posSpec mutants "invAll"
      maxSamples maxSteps (min maxSamples 400) (min maxSteps 12)
      backend backend with
  | .error e => pure (.error e)
  | .ok rec => pure (.ok (posSpec, rec))

/-- Compile a `ModeCapabilityMatrix` plus its drop-capability red-team mutants
and verify live via Zero-CLI FFI. -/
def verifyModeCapabilityMatrixQuintIO (sess : QuintBridgeSession)
    (m : ModeCapabilityMatrix)
    (maxSamples : Nat := 1000) (maxSteps : Nat := 16)
    (backend : BridgeSimBackend := .rust) :
    IO (Except String (QntSpec × QuintExecutionReceipt)) := do
  let posSpec := m.toQntSpec
  let mutants := m.deriveDropCapabilityMutants
  match ← verifyQntSuiteZeroCliIO sess posSpec mutants "invAll"
      maxSamples maxSteps (min maxSamples 400) (min maxSteps 12)
      backend backend with
  | .error e => pure (.error e)
  | .ok rec => pure (.ok (posSpec, rec))

/-! ## 6. Higher-Dimension `prototypes+` Mechanisms (`inductive-gap`, `griefing-liveness`, `assumption-stress`) -/

private theorem findSome?_some_of_mem {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (x : α) (y : β), x ∈ xs → f x = some y → ∃ z, xs.findSome? f = some z
  | [], _, _, hMem, _ => by cases hMem
  | a :: xs, x, y, hMem, hFx => by
      simp only [List.findSome?]
      cases ha : f a with
      | some z => exact ⟨z, rfl⟩
      | none =>
          rcases List.mem_cons.mp hMem with rfl | hTail
          · rw [hFx] at ha; cases ha
          · exact findSome?_some_of_mem f xs x y hTail hFx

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
  category := "higher-dim-cti"
  sealed := false
  run := evalInductiveGap

def inductiveGap : Mixin Target := addStage inductiveGapStage

theorem inductiveGapStage_rejects_cti
    (b : Budget) (target : Target) (p : CtiProbe) (w : Json)
    (hMem : p ∈ target.ctiProbes) (hHit : p.search = some w) :
    (inductiveGapStage.run b target).isPassed = false := by
  unfold inductiveGapStage evalInductiveGap
  dsimp only
  cases hEmp : target.ctiProbes.isEmpty with
  | true =>
      have hNil : target.ctiProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem
        (fun q : CtiProbe => q.search.map fun j => (q.label, j))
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
  category := "higher-dim-liveness"
  sealed := false
  run := evalGriefingLiveness

def griefingLiveness : Mixin Target := addStage griefingLivenessStage

theorem griefingLivenessStage_rejects_trap
    (b : Budget) (target : Target) (p : GriefingProbe) (w : Json)
    (hMem : p ∈ target.griefingProbes) (hHit : p.search b = some w) :
    (griefingLivenessStage.run b target).isPassed = false := by
  unfold griefingLivenessStage evalGriefingLiveness
  dsimp only
  cases hEmp : target.griefingProbes.isEmpty with
  | true =>
      have hNil : target.griefingProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, j⟩, hF⟩ := findSome?_some_of_mem
        (fun q : GriefingProbe => (q.search b).map fun j => (q.label, j))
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
  category := "higher-dim-assumptions"
  sealed := false
  run := evalAssumptionStress

def assumptionStress : Mixin Target := addStage assumptionStressStage

theorem assumptionStressStage_rejects_collapse
    (b : Budget) (target : Target) (p : AssumptionStressProbe) (w : Json)
    (hMem : p ∈ target.assumptionStressProbes) (hHit : p.collapsedWitness? = some w) :
    (assumptionStressStage.run b target).isPassed = false := by
  unfold assumptionStressStage evalAssumptionStress
  dsimp only
  cases hEmp : target.assumptionStressProbes.isEmpty with
  | true =>
      have hNil : target.assumptionStressProbes = [] := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      obtain ⟨⟨lbl, asm, j⟩, hF⟩ := findSome?_some_of_mem
        (fun q : AssumptionStressProbe => q.collapsedWitness?.map fun j => (q.label, q.assumption, j))
        target.assumptionStressProbes p (p.label, p.assumption, w) hMem (by simp [hHit])
      rw [hF]; rfl

/-- Open registry extension exposing higher-dimension `prototypes+` mechanisms
(`inductive-gap`, `griefing-liveness`, `assumption-stress`) for dynamic AI scheduling. -/
def higherDimRegistry : PrototypeRegistry Target :=
  [ ("inductive-gap", inductiveGap),
    ("griefing-liveness", griefingLiveness),
    ("assumption-stress", assumptionStress) ]

end LeanPoo.Challenge
