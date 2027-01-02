import Lean.Data.Json

/-!
  Cross-Layer Assume-Guarantee Contract Closure & Exhaustive Call-Site Guard
  Verification Model (`LeanPoo.Verification.ContractClosureModel`).

  Pure, zero-IO, kernel-proved (`0 sorryAx`, `0 native_decide`) formal engine
  closing two structural verification gaps that allow bugs to slip past
  isolated single-domain models:
  1. `callsiteMustGuard`: Exhaustively enforces that EVERY call site of a
     nullable/fallible function (e.g. C borrow returning `NULL`, unchecked FFI
     handle lookup) checks a required guard token within a bounded local window.
  2. `assumeGuaranteeClosure`: Replaces unverified prose assumptions
     (`// ... is a source premise`) with an explicit, machine-checked
     Assume-Guarantee dependency DAG where:
       - Every `assumes` obligation of every layer/model MUST be discharged by
         either a PASSING blocking premise rule from the same run OR a strictly
         lower-rank provider node's `guarantees` (no dangling assumptions, no
         self-discharge, no circular justification — kernel-proved acyclic).
       - Formal spec files (`.qnt`, CBMC `.c`, etc.) are scanned fail-closed
         against forbidden prose-assumption patterns.
-/

namespace LeanPoo.Verification

/-! ## 1. Pure String Helpers -/

/-- Total substring containment check (`needle` must be non-empty). -/
def ccHasSubstr (haystack needle : String) : Bool :=
  if needle.isEmpty then false
  else (haystack.splitOn needle).length > 1

/-- Case-insensitive substring containment check (`needle` must be non-empty). -/
def ccHasSubstrCI (haystack needle : String) : Bool :=
  ccHasSubstr haystack.toLower needle.toLower

/-- C/C++ preprocessor directive keywords that start with `#` but represent
executable preprocessor syntax rather than `#`-prefixed shell/Python comments. -/
def ccCppDirectiveKeywords : List String :=
  [ "if", "ifdef", "ifndef", "elif", "else", "endif",
    "define", "undef", "include", "pragma", "line", "error", "warning" ]

/-- Check whether a line is a C/C++ preprocessor directive (allowing optional
whitespace between `#` and the directive keyword). -/
def ccIsCppDirective (line : String) : Bool :=
  match line.trimAsciiStart.toString.toList with
  | '#' :: rest =>
      let rest' := rest.dropWhile fun c => c == ' ' || c == '\t'
      let kw := String.ofList (rest'.takeWhile Char.isAlpha)
      ccCppDirectiveKeywords.contains kw
  | _ => false

/-- Check whether a trimmed line starts with any comment prefix. -/
def ccIsCommentLine (line : String) (prefixes : List String) : Bool :=
  let t := line.trimAsciiStart.toString
  prefixes.any fun p => !p.isEmpty && t.startsWith p

/-! ## 2. Exhaustive Call-Site Guard (`callsiteMustGuard`) -/

/-- Declarative spec for `callsiteMustGuard`: every non-excluded call matching
`calleeTokens` must be followed (within `windowLines` lines, stopping at any
`scopeResetTokens`) by at least one `guardTokens` check.
`minMatchedCallsites` defaults to `1` so renamed or absent callees fail closed
instead of passing vacuously; `allowCppDirectives` defaults to `true` so C
preprocessor directives (`#if`, `#ifdef`, `#else`, `#endif`, `#define`, etc.)
are never swallowed as `#`-prefixed comments. -/
structure CallsiteGuardSpec where
  calleeTokens : List String
  guardTokens : List String
  windowLines : Nat := 10
  excludeLineTokens : List String := []
  scopeResetTokens : List String := []
  commentPrefixes : List String := ["//", "/*", "*", ";", "--", "#"]
  minMatchedCallsites : Nat := 1
  allowCppDirectives : Bool := true
  deriving DecidableEq, Repr

/-- Check whether `line` should be ignored as a comment under `spec`.
When `spec.allowCppDirectives = true`, C preprocessor directives are never
treated as comments even when `"#"` is in `spec.commentPrefixes`. -/
def ccIsIgnoredLine (spec : CallsiteGuardSpec) (line : String) : Bool :=
  if spec.allowCppDirectives && ccIsCppDirective line then
    false
  else
    ccIsCommentLine line spec.commentPrefixes

/-- Check whether `line` contains any token from `toks`. -/
def ccLineHasAny (line : String) (toks : List String) : Bool :=
  toks.any (ccHasSubstr line)

/-- Check whether `line` is an active (non-ignored, non-excluded) call site
matching `spec.calleeTokens`. -/
def ccIsCallsiteLine (spec : CallsiteGuardSpec) (line : String) : Bool :=
  !ccIsIgnoredLine spec line &&
  ccLineHasAny line spec.calleeTokens &&
  !ccLineHasAny line spec.excludeLineTokens

/-- Count active call sites matched by `spec` across `lines`. -/
def countCallsiteGuardLines (spec : CallsiteGuardSpec) : List String → Nat
  | [] => 0
  | l :: ls =>
      (if ccIsCallsiteLine spec l then 1 else 0) + countCallsiteGuardLines spec ls

/-- Count active call sites matched by `spec` in full file text. -/
def countCallsiteGuardMatches (spec : CallsiteGuardSpec) (content : String) : Nat :=
  countCallsiteGuardLines spec (content.splitOn "\n")

/-- Search up to `rem` lines starting from `rest` for any guard token, stopping
early on a `scopeResetTokens` boundary (after the call line itself). -/
def ccWindowHasGuard (guardTokens scopeResetTokens : List String) :
    Nat → List String → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | k + 1, l :: ls =>
      if ccLineHasAny l scopeResetTokens then
        false
      else if ccLineHasAny l guardTokens then
        true
      else
        ccWindowHasGuard guardTokens scopeResetTokens k ls

/-- Evaluate `CallsiteGuardSpec` over a file's lines (`1`-indexed), returning
`(lineNumber, detail)` pairs for every unguarded call site. -/
def evalCallsiteGuardLines (spec : CallsiteGuardSpec) :
    Nat → List String → List (Nat × String)
  | _, [] => []
  | lineNo, l :: ls =>
      let rest := evalCallsiteGuardLines spec (lineNo + 1) ls
      if ccIsIgnoredLine spec l then
        rest
      else if ccLineHasAny l spec.calleeTokens && !ccLineHasAny l spec.excludeLineTokens then
        let guardedHere := ccLineHasAny l spec.guardTokens
        let guardedAfter := ccWindowHasGuard spec.guardTokens spec.scopeResetTokens spec.windowLines ls
        if guardedHere || guardedAfter then
          rest
        else
          (lineNo, s!"unguarded call site (expected one of {spec.guardTokens} within {spec.windowLines} lines): {l.trimAscii.toString}") :: rest
      else
        rest

/-- Evaluate `CallsiteGuardSpec` on full file text, failing closed both on
unguarded call sites and on vacuous scans matching fewer than
`spec.minMatchedCallsites` active call sites. -/
def evalCallsiteGuardOnText (spec : CallsiteGuardSpec) (content : String) :
    List (Nat × String) :=
  let lines := content.splitOn "\n"
  let matched := countCallsiteGuardLines spec lines
  let unguarded := evalCallsiteGuardLines spec 1 lines
  if matched < spec.minMatchedCallsites then
    (0, s!"vacuous callsite guard: matched {matched} callsite(s), required >= {spec.minMatchedCallsites} for {spec.calleeTokens}") :: unguarded
  else
    unguarded

/-! ## 3. Assume-Guarantee Cross-Layer Contract Closure -/

/-- One layer/domain node in a cross-layer Assume-Guarantee contract graph.
`rank` induces a strict topological order: a node at rank `r` may only depend on
discharged blocking premises OR guarantees from strictly lower-rank nodes
(`provider.rank < consumer.rank`), statically ruling out circular justification. -/
structure ContractNodeSpec where
  id : String
  rank : Nat
  assumes : List String := []
  guarantees : List String := []
  deriving DecidableEq, Repr

/-- Full declarative specification for `assumeGuaranteeClosure`. -/
structure AssumeGuaranteeGraphSpec where
  nodes : List ContractNodeSpec
  prosePatterns : List String := ["source premise", "assumed externally", "TODO: verify"]
  deriving DecidableEq, Repr

/-- Whether assumption `a` of node `consumer` is discharged by either:
- a verified blocking premise name in `dischargedPremises`, OR
- a distinct provider node `m ∈ nodes` with `m.rank < consumer.rank` and
  `a ∈ m.guarantees`. -/
def agAssumptionDischarged (nodes : List ContractNodeSpec) (dischargedPremises : List String)
    (consumer : ContractNodeSpec) (a : String) : Bool :=
  dischargedPremises.contains a ||
  nodes.any fun m =>
    m.id != consumer.id && m.rank < consumer.rank && m.guarantees.contains a

/-- Check all assumptions of a single node, returning `(nodeId, detail)` for
every undischarged, self-discharged, or rank-inverted assumption. -/
def checkNodeAssumptions (nodes : List ContractNodeSpec) (dischargedPremises : List String)
    (consumer : ContractNodeSpec) : List String → List (String × String)
  | [] => []
  | a :: rest =>
      let tail := checkNodeAssumptions nodes dischargedPremises consumer rest
      if agAssumptionDischarged nodes dischargedPremises consumer a then
        tail
      else
        let sameSelf := consumer.guarantees.contains a
        let rankInv := nodes.any fun m => m.id != consumer.id && m.guarantees.contains a && !(m.rank < consumer.rank)
        let reason :=
          if sameSelf then
            s!"node '{consumer.id}' attempts forbidden self-discharge of assumption '{a}'"
          else if rankInv then
            s!"node '{consumer.id}' (rank {consumer.rank}) assumes '{a}' from equal/higher-rank provider (cycle/rank inversion)"
          else
            s!"node '{consumer.id}' has undischarged dangling assumption '{a}' (not in passing blocking premises or lower-rank guarantees)"
        (consumer.id, reason) :: tail

/-- Check for duplicate node IDs in the contract graph. -/
def checkUniqueNodeIds : List String → List ContractNodeSpec → List (String × String)
  | _, [] => []
  | seen, n :: ns =>
      let tail := checkUniqueNodeIds (n.id :: seen) ns
      if seen.contains n.id then
        (n.id, s!"duplicate contractGraph node id '{n.id}'") :: tail
      else
        tail

/-- Pure Assume-Guarantee node closure checker across `nodes` and the set of
actually-passing blocking premise IDs `dischargedPremises`. -/
def checkAssumeGuaranteeNodes (nodes : List ContractNodeSpec)
    (dischargedPremises : List String) : List (String × String) :=
  checkUniqueNodeIds [] nodes ++
  nodes.flatMap fun n => checkNodeAssumptions nodes dischargedPremises n n.assumes

/-- Scan lines of a formal spec file (`.qnt`, CBMC `.c`, etc.) for forbidden
prose-assumption escape hatches (case-insensitive). -/
def scanProsePatternsLines (patterns : List String) :
    Nat → List String → List (Nat × String)
  | _, [] => []
  | lineNo, l :: ls =>
      let rest := scanProsePatternsLines patterns (lineNo + 1) ls
      match patterns.find? (fun p => !p.isEmpty && ccHasSubstrCI l p) with
      | some hit =>
          (lineNo, s!"forbidden unverified prose assumption '{hit}': {l.trimAscii.toString}") :: rest
      | none => rest

/-- Scan full spec file text for forbidden prose assumptions. -/
def scanProsePatternsOnText (patterns : List String) (content : String) :
    List (Nat × String) :=
  scanProsePatternsLines patterns 1 (content.splitOn "\n")

/-! ## 4. JSON Decoders -/

private def ccParseStrListE (j : Lean.Json) (ctx : String) : Except String (List String) :=
  match j with
  | .arr arr =>
      arr.toList.mapM fun item =>
        match item.getStr? with
        | .ok s => pure s
        | .error _ => throw s!"{ctx}: expected string array element"
  | _ => throw s!"{ctx}: expected JSON array of strings"

private def ccOptStrListE (j : Lean.Json) (field : String) (default : List String)
    (ctx : String) : Except String (List String) :=
  match j.getObjVal? field with
  | .error _ => pure default
  | .ok v => ccParseStrListE v s!"{ctx}.{field}"

/-- Decode a `CallsiteGuardSpec` from a premise rule JSON object. -/
def parseCallsiteGuardSpecE (j : Lean.Json) (ctx : String) : Except String CallsiteGuardSpec := do
  let callees ←
    match j.getObjVal? "calleeTokens" with
    | .ok v => ccParseStrListE v s!"{ctx}.calleeTokens"
    | .error _ => throw s!"{ctx}: callsiteMustGuard requires 'calleeTokens'"
  if callees.isEmpty then
    throw s!"{ctx}.calleeTokens: must be non-empty"
  let guards ←
    match j.getObjVal? "guardTokens" with
    | .ok v => ccParseStrListE v s!"{ctx}.guardTokens"
    | .error _ => throw s!"{ctx}: callsiteMustGuard requires 'guardTokens'"
  if guards.isEmpty then
    throw s!"{ctx}.guardTokens: must be non-empty"
  let windowLines ←
    match j.getObjVal? "windowLines" with
    | .error _ => pure 10
    | .ok v =>
        match v.getNat? with
        | .ok n => pure n
        | .error _ => throw s!"{ctx}.windowLines: expected non-negative integer"
  let excludes ← ccOptStrListE j "excludeLineTokens" [] ctx
  let resets ← ccOptStrListE j "scopeResetTokens" [] ctx
  let comments ← ccOptStrListE j "commentPrefixes" ["//", "/*", "*", ";", "--", "#"] ctx
  let minMatched ←
    match j.getObjVal? "minMatchedCallsites" with
    | .error _ => pure 1
    | .ok v =>
        match v.getNat? with
        | .ok n => pure n
        | .error _ => throw s!"{ctx}.minMatchedCallsites: expected non-negative integer"
  let allowCpp ←
    match j.getObjVal? "allowCppDirectives" with
    | .error _ => pure true
    | .ok v =>
        match v.getBool? with
        | .ok b => pure b
        | .error _ => throw s!"{ctx}.allowCppDirectives: expected boolean"
  pure
    { calleeTokens := callees
      guardTokens := guards
      windowLines := windowLines
      excludeLineTokens := excludes
      scopeResetTokens := resets
      commentPrefixes := comments
      minMatchedCallsites := minMatched
      allowCppDirectives := allowCpp }

/-- Decode one `ContractNodeSpec` from JSON. -/
def parseContractNodeSpecE (j : Lean.Json) (ctx : String) : Except String ContractNodeSpec := do
  let id ←
    match j.getObjVal? "id" with
    | .ok v =>
        match v.getStr? with
        | .ok s => if s.isEmpty then throw s!"{ctx}.id: must be non-empty" else pure s
        | .error _ => throw s!"{ctx}.id: expected string"
    | .error _ => throw s!"{ctx}: missing required field 'id'"
  let rank ←
    match j.getObjVal? "rank" with
    | .ok v =>
        match v.getNat? with
        | .ok n => pure n
        | .error _ => throw s!"{ctx}.rank: expected non-negative integer"
    | .error _ => throw s!"{ctx}: missing required field 'rank'"
  let assumes ← ccOptStrListE j "assumes" [] ctx
  let guarantees ← ccOptStrListE j "guarantees" [] ctx
  pure { id := id, rank := rank, assumes := assumes, guarantees := guarantees }

/-- Decode an `AssumeGuaranteeGraphSpec` from a premise rule JSON object. -/
def parseAssumeGuaranteeGraphSpecE (j : Lean.Json) (ctx : String) :
    Except String AssumeGuaranteeGraphSpec := do
  let nodes ←
    match j.getObjVal? "nodes" with
    | .ok (.arr arr) =>
        let mut out : List ContractNodeSpec := []
        let mut idx : Nat := 0
        for item in arr.toList do
          let n ← parseContractNodeSpecE item s!"{ctx}.nodes[{idx}]"
          out := out ++ [n]
          idx := idx + 1
        pure out
    | _ => throw s!"{ctx}: assumeGuaranteeClosure requires non-empty 'nodes' array"
  if nodes.isEmpty then
    throw s!"{ctx}.nodes: must be non-empty"
  let prose ← ccOptStrListE j "prosePatterns"
    ["source premise", "assumed externally", "TODO: verify"] ctx
  pure { nodes := nodes, prosePatterns := prose }

/-! ## 5. Kernel-Proved Soundness & Acyclicity Theorems (0 `sorryAx`, 0 `native_decide`) -/

/-- Helper: if `checkNodeAssumptions` returns `[]`, every assumption `a ∈ assumes`
satisfies `agAssumptionDischarged`. -/
theorem checkNodeAssumptions_empty_sound (nodes : List ContractNodeSpec)
    (discharged : List String) (consumer : ContractNodeSpec)
    (assumes : List String)
    (hEmpty : checkNodeAssumptions nodes discharged consumer assumes = []) :
    ∀ a ∈ assumes, agAssumptionDischarged nodes discharged consumer a = true := by
  induction assumes with
  | nil => intro a hMem; cases hMem
  | cons hd tl ih =>
      unfold checkNodeAssumptions at hEmpty
      cases hD : agAssumptionDischarged nodes discharged consumer hd with
      | false =>
          simp [hD] at hEmpty
      | true =>
          simp [hD] at hEmpty
          intro a hMem
          simp only [List.mem_cons] at hMem
          rcases hMem with rfl | hTail
          · exact hD
          · exact ih hEmpty a hTail

/-- **Theorem 1 (Assume-Guarantee Discharge Soundness)**:
Whenever `checkAssumeGuaranteeNodes nodes discharged = []`, EVERY assumption `a`
of EVERY node `n ∈ nodes` is discharged either by a passing blocking premise
`a ∈ discharged`, OR by a distinct strictly lower-rank provider node `m ∈ nodes`
(`m.id ≠ n.id ∧ m.rank < n.rank ∧ a ∈ m.guarantees`). -/
theorem agClosure_sound_every_assumption_discharged
    (nodes : List ContractNodeSpec) (discharged : List String)
    (hOk : checkAssumeGuaranteeNodes nodes discharged = [])
    (n : ContractNodeSpec) (hN : n ∈ nodes)
    (a : String) (hA : a ∈ n.assumes) :
    discharged.contains a = true ∨
    ∃ m ∈ nodes, m.id ≠ n.id ∧ m.rank < n.rank ∧ m.guarantees.contains a = true := by
  unfold checkAssumeGuaranteeNodes at hOk
  have hFlat : (nodes.flatMap fun x => checkNodeAssumptions nodes discharged x x.assumes) = [] :=
    (List.append_eq_nil_iff.mp hOk).2
  have hNodeEmpty : checkNodeAssumptions nodes discharged n n.assumes = [] := by
    cases hC : checkNodeAssumptions nodes discharged n n.assumes with
    | nil => rfl
    | cons v vs =>
        have hMemFlat : v ∈ nodes.flatMap (fun x => checkNodeAssumptions nodes discharged x x.assumes) := by
          rw [List.mem_flatMap]
          exact ⟨n, hN, by rw [hC]; simp⟩
        rw [hFlat] at hMemFlat
        cases hMemFlat
  have hDis := checkNodeAssumptions_empty_sound nodes discharged n n.assumes hNodeEmpty a hA
  unfold agAssumptionDischarged at hDis
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hDis
  rcases hDis with hPrem | ⟨m, hM, ⟨hNe, hLt⟩, hGuar⟩
  · exact Or.inl hPrem
  · exact Or.inr ⟨m, hM, hNe, hLt, hGuar⟩

/-- **Theorem 2 (Fail-Closed Dangling Assumption Rejection)**:
If any node `n ∈ nodes` assumes `a` that is neither in `discharged` nor
guaranteed by a distinct strictly lower-rank provider, `checkAssumeGuaranteeNodes`
MUST return a non-empty violation list. -/
theorem agClosure_rejects_dangling_assumption
    (nodes : List ContractNodeSpec) (discharged : List String)
    (n : ContractNodeSpec) (hN : n ∈ nodes)
    (a : String) (hA : a ∈ n.assumes)
    (hNotPrem : discharged.contains a = false)
    (hNoProv : ∀ m ∈ nodes, m.id ≠ n.id → m.rank < n.rank → m.guarantees.contains a = false) :
    checkAssumeGuaranteeNodes nodes discharged ≠ [] := by
  intro hOk
  rcases agClosure_sound_every_assumption_discharged nodes discharged hOk n hN a hA with hP | ⟨m, hM, hNe, hLt, hG⟩
  · rw [hNotPrem] at hP; cases hP
  · have hF := hNoProv m hM hNe hLt
    rw [hF] at hG; cases hG

/-- **Theorem 3 (Fail-Closed Self-Discharge Rejection)**:
A node can NEVER satisfy its own assumption (even if `a ∈ n.guarantees`): if
`a ∉ discharged` and no OTHER node guarantees `a`, closure MUST fail. -/
theorem agClosure_rejects_self_discharge
    (nodes : List ContractNodeSpec) (discharged : List String)
    (n : ContractNodeSpec) (hN : n ∈ nodes)
    (a : String) (hA : a ∈ n.assumes)
    (hNotPrem : discharged.contains a = false)
    (hOnlySelf : ∀ m ∈ nodes, m.guarantees.contains a = true → m.id = n.id) :
    checkAssumeGuaranteeNodes nodes discharged ≠ [] := by
  apply agClosure_rejects_dangling_assumption nodes discharged n hN a hA hNotPrem
  intro m hM hNe _
  cases hG : m.guarantees.contains a with
  | false => rfl
  | true => exact absurd (hOnlySelf m hM hG) hNe

/-- Strict rank descent along a dependency chain: if each step moves to a
strictly lower rank (`r_{i+1} < r_i`), the final rank is strictly less than the
starting rank. -/
theorem agRankChain_strict_decrease :
    ∀ (start : Nat) (rest : List Nat),
      rest ≠ [] →
      (∀ i (h : i + 1 < (start :: rest).length),
        (start :: rest)[i + 1] < (start :: rest)[i]) →
      (start :: rest).getLast (List.cons_ne_nil _ _) < start
  | _, [], hNe, _ => absurd rfl hNe
  | start, [last], _, hStep => by
      have h0 := hStep 0 (by simp)
      simpa using h0
  | start, mid :: r2 :: rs, _, hStep => by
      have hFirst : mid < start := by
        have h0 := hStep 0 (by simp)
        simpa using h0
      have hSub : (mid :: r2 :: rs).getLast (List.cons_ne_nil _ _) < mid := by
        apply agRankChain_strict_decrease mid (r2 :: rs) (List.cons_ne_nil _ _)
        intro i h
        have hShift := hStep (i + 1) (by simpa using Nat.succ_lt_succ h)
        simpa using hShift
      have hLastEq :
          (start :: mid :: r2 :: rs).getLast (List.cons_ne_nil _ _) =
          (mid :: r2 :: rs).getLast (List.cons_ne_nil _ _) := rfl
      rw [hLastEq]
      exact Nat.lt_trans hSub hFirst

/-- **Theorem 4 (Assume-Guarantee Graph Acyclicity)**:
Because every cross-node dependency verified by `agClosure_sound_every_assumption_discharged`
strictly decreases `rank` (`provider.rank < consumer.rank`), NO circular
Assume-Guarantee justification chain of any length `≥ 1` can exist. -/
theorem agClosure_strict_rank_acyclic
    (start : Nat) (rest : List Nat) (hNe : rest ≠ [])
    (hStep : ∀ i (h : i + 1 < (start :: rest).length),
      (start :: rest)[i + 1] < (start :: rest)[i])
    (hClosed : (start :: rest).getLast (List.cons_ne_nil _ _) = start) :
    False := by
  have hLt := agRankChain_strict_decrease start rest hNe hStep
  rw [hClosed] at hLt
  exact Nat.lt_irrefl start hLt

/-- **Theorem 5 (Exhaustive Call-Site Guard Soundness)**:
Any non-comment, non-excluded line matching `calleeTokens` whose local window
contains no `guardTokens` MUST emit a blocking violation. -/
theorem callsiteGuard_rejects_unguarded_call
    (spec : CallsiteGuardSpec) (lineNo : Nat) (l : String) (ls : List String)
    (hNotComment : ccIsCommentLine l spec.commentPrefixes = false)
    (hCallee : ccLineHasAny l spec.calleeTokens = true)
    (hNotExcl : ccLineHasAny l spec.excludeLineTokens = false)
    (hNoHere : ccLineHasAny l spec.guardTokens = false)
    (hNoAfter : ccWindowHasGuard spec.guardTokens spec.scopeResetTokens spec.windowLines ls = false) :
    (evalCallsiteGuardLines spec lineNo (l :: ls)).isEmpty = false := by
  have hNotIgnored : ccIsIgnoredLine spec l = false := by
    unfold ccIsIgnoredLine
    split <;> simp [hNotComment]
  unfold evalCallsiteGuardLines
  simp [hNotIgnored, hCallee, hNotExcl, hNoHere, hNoAfter]

/-- **Theorem 5b (Non-Vacuous Call-Site Guard Soundness)**:
Any `CallsiteGuardSpec` matching fewer than `spec.minMatchedCallsites` active
call sites in `content` MUST emit a blocking violation (eliminating silent
zero-match vacuity when callees are renamed or removed). -/
theorem callsiteGuard_rejects_below_min_matches
    (spec : CallsiteGuardSpec) (content : String)
    (hLow : countCallsiteGuardMatches spec content < spec.minMatchedCallsites) :
    (evalCallsiteGuardOnText spec content).isEmpty = false := by
  unfold evalCallsiteGuardOnText
  unfold countCallsiteGuardMatches at hLow
  simp [hLow]

/-- **Theorem 5c (C Preprocessor Directive Preservation)**:
When `spec.allowCppDirectives = true`, C preprocessor directives (`#if`, `#else`,
`#endif`, `#define`, etc.) are never ignored as `#`-prefixed comments. -/
theorem callsiteGuard_preserves_cpp_directives
    (spec : CallsiteGuardSpec) (line : String)
    (hAllow : spec.allowCppDirectives = true)
    (hCpp : ccIsCppDirective line = true) :
    ccIsIgnoredLine spec line = false := by
  simp [ccIsIgnoredLine, hAllow, hCpp]

/-- **Theorem 6 (Prose-Assumption Scanner Soundness)**:
Any line containing a forbidden prose-assumption pattern (case-insensitive)
MUST emit a blocking violation. -/
theorem proseScan_rejects_forbidden_prose
    (patterns : List String) (lineNo : Nat) (l : String) (ls : List String)
    (p : String) (hMem : p ∈ patterns)
    (hNonEmpty : p.isEmpty = false)
    (hHit : ccHasSubstrCI l p = true) :
    (scanProsePatternsLines patterns lineNo (l :: ls)).isEmpty = false := by
  unfold scanProsePatternsLines
  cases hFind : patterns.find? (fun q => !q.isEmpty && ccHasSubstrCI l q) with
  | some _ => rfl
  | none =>
      have hNone := List.find?_eq_none.mp hFind p hMem
      simp [hNonEmpty, hHit] at hNone

/-! ## 6. Pure String & Line Scanning Primitives (shared by `RefinementPremisesModel` and `Challenge.SurfaceModel`) -/

/-- Total, decidable substring containment check (`needle` must be non-empty). -/
def premiseHasSubstr (haystack needle : String) : Bool :=
  !needle.isEmpty && (haystack.splitOn needle).length > 1

/-- Check whether a line is a comment line under any configured prefix after
trimming leading ASCII whitespace. -/
def isCommentLine (commentPrefixes : List String) (line : String) : Bool :=
  let trimmed := line.trimAsciiStart.toString
  commentPrefixes.any fun p => !p.isEmpty && trimmed.startsWith p

/-- Split source text into 1-indexed `(lineNumber, lineText)` pairs. -/
def numberedLines (content : String) : List (Nat × String) :=
  let rec go (idx : Nat) : List String → List (Nat × String)
    | [] => []
    | l :: ls => (idx, l) :: go (idx + 1) ls
  go 1 (content.splitOn "\n")

/-- Take the leading prefix of `cs` before any character in `stopChars` or ASCII
whitespace. -/
def takeUntilStop (stopChars : List Char) : List Char → String
  | [] => ""
  | c :: cs =>
      if c == ' ' || c == '\t' || c == '\r' || c == '\n' || stopChars.contains c then
        ""
      else
        String.singleton c ++ takeUntilStop stopChars cs

/-- Extract every non-empty symbol immediately following `extractPrefix` in `line`
up to the first stop character or whitespace. -/
def extractSymbolsFromLine (extractPrefix stopChars line : String) : List String :=
  if extractPrefix.isEmpty then
    []
  else
    let stops := stopChars.toList
    match line.splitOn extractPrefix with
    | [] => []
    | _ :: tails =>
        tails.filterMap fun tail =>
          let sym := takeUntilStop stops tail.toList
          if sym.isEmpty then none else some sym

end LeanPoo.Verification
