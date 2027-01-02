/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Language-Agnostic Structural Surface & Dispatch-Table Audit Contracts
  (`LeanPoo.Challenge.StructuralProbe`).

  Provides the pure, domain- and language-agnostic Challenge algebra for
  structured AST/IR/dispatch-table auditing — completely decoupled from any
  specific host language parser (C, Scheme, Rust, Go, tree-sitter, clang AST).
  Concrete language parsers and extractors belong in the downstream
  deterministic engineering layer and feed their parsed nodes into these
  kernel-checked contracts:

  1. **Structured Surface & Invariant Contract (`StructuredNode`,
     `StructuredSurfaceProbe`, `evalStructuredSurfaceProbes`)**: operates on
     already-parsed `(head, args)` structured nodes (avoiding raw line-window
     substring false positives), enforcing complete `modeledSites` coverage and
     per-node structural predicates.
  2. **Dispatch-Table Completeness & Fail-Closed Contract (`DispatchTableProbe`,
     `evalDispatchTableProbes`)**: audits any language's case/branch dispatch
     table (`switch`, `match`, `cond`, `case`) for required case handling,
     fail-closed default branches, and absence of raw pass-throughs.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Contract

namespace LeanPoo.Challenge.Structural

open Lean (Json)
open LeanPoo.Challenge

/-! ## 1. Language-Agnostic Structured Node & Surface Contract -/

/-- One language-agnostic structured AST/IR/call node produced by an external
deterministic parser (S-exp, C/clang AST, tree-sitter, LLVM IR, etc.). -/
structure StructuredNode where
  filePath : String := "<host>"
  line : Nat := 0
  scope : String := "<top>"
  head : String
  args : List String := []
  deriving DecidableEq, Repr

/-- One structural violation emitted by a structural or dispatch-table probe. -/
structure StructuralFinding where
  probeLabel : String
  filePath : String
  line : Nat
  kind : String
  detail : String
  deriving DecidableEq, Repr

instance : Lean.ToJson StructuralFinding where
  toJson f :=
    Json.mkObj
      [ ("probe", .str f.probeLabel),
        ("filePath", .str f.filePath),
        ("line", Lean.toJson f.line),
        ("kind", .str f.kind),
        ("detail", .str f.detail) ]

/-- Language-agnostic structural surface & invariant probe over parsed
`StructuredNode`s:
1. Filters nodes whose `head` is in `headOps` (or all nodes when `headOps = []`).
2. Extracts argument strings at 0-based `argPositions` satisfying `argFilter`.
3. Fails closed if `requireNonEmptyDiscovery = true` yields zero sites, if any
   extracted site is absent from `modeledSites`, or if `checkNode?` flags any
   node invariant violation. -/
structure StructuredSurfaceProbe where
  label : String
  nodes : List StructuredNode
  headOps : List String := []
  argPositions : List Nat := [0, 1, 2]
  argFilter : String → Bool := fun _ => true
  modeledSites : List String := []
  checkModeled : Bool := true
  requireNonEmptyDiscovery : Bool := true
  checkNode? : StructuredNode → Option String := fun _ => none

private def dedupStrs (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def nodeMatchesHeads (heads : List String) (n : StructuredNode) : Bool :=
  heads.isEmpty || heads.contains n.head

/-- Discover all matching structural argument symbols from `p.nodes`. -/
def discoverStructuredSites (p : StructuredSurfaceProbe) : List String :=
  let raw := p.nodes.flatMap fun n =>
    if nodeMatchesHeads p.headOps n then
      p.argPositions.filterMap fun idx =>
        match (n.args[idx]? : Option String) with
        | some sym => if p.argFilter sym then some sym else none
        | none => none
    else []
  dedupStrs raw

/-- Collect all per-node structural invariant violations from `p.nodes`. -/
def findStructuredViolations (p : StructuredSurfaceProbe) : List StructuralFinding :=
  p.nodes.filterMap fun n =>
    if nodeMatchesHeads p.headOps n then
      (p.checkNode? n).map fun msg =>
        { probeLabel := p.label
          filePath := n.filePath
          line := n.line
          kind := s!"structural-invariant:{n.head}"
          detail := msg }
    else none

private def evalStructuredLoop (totalProbes : Nat) :
    List StructuredSurfaceProbe → List StructuralFinding → List String → List Json → Verdict
  | [], violations, gaps, summaries =>
      match violations with
      | v :: vs =>
          .refuted s!"structured-surface:{v.probeLabel}"
            (Json.mkObj
              [ ("violationCount", Lean.toJson (vs.length + 1)),
                ("violations", .arr ((v :: vs).map Lean.toJson).toArray) ])
      | [] =>
          match gaps with
          | [] =>
              .passed (Json.mkObj
                [ ("probeCount", Lean.toJson totalProbes),
                  ("probes", .arr summaries.toArray) ])
          | g :: gs =>
              .openGap (g :: gs)
  | p :: rest, violations, gaps, summaries =>
      let discovered := discoverStructuredSites p
      let viols := findStructuredViolations p
      if p.checkModeled && p.requireNonEmptyDiscovery && discovered.isEmpty then
        .vacuous s!"structured surface probe '{p.label}' discovered zero matching sites"
      else
        let missing :=
          if p.checkModeled then
            discovered.filter fun s => !p.modeledSites.contains s
          else []
        let newGaps := missing.map fun s => s!"structured-unmodeled:{p.label}:{s}"
        let summary := Json.mkObj
          [ ("label", .str p.label),
            ("discoveredCount", Lean.toJson discovered.length),
            ("violationCount", Lean.toJson viols.length),
            ("unmodeledCount", Lean.toJson missing.length),
            ("discoveredSites", .arr (discovered.map Json.str).toArray) ]
        evalStructuredLoop totalProbes rest (violations ++ viols) (gaps ++ newGaps)
          (summaries ++ [summary])

/-- Evaluate a list of `StructuredSurfaceProbe`s fail-closed. -/
def evalStructuredSurfaceProbes (targetName : String)
    (probes : List StructuredSurfaceProbe) : Verdict :=
  if probes.isEmpty then
    .vacuous s!"target '{targetName}' declares zero structured-surface probes"
  else
    evalStructuredLoop probes.length probes [] [] []

theorem evalStructuredSurfaceProbes_rejects_empty (targetName : String) :
    (evalStructuredSurfaceProbes targetName []).isPassed = false := rfl

private theorem evalStructuredLoop_rejects_nonempty_violations (totalProbes : Nat) :
    ∀ (ps : List StructuredSurfaceProbe) (vs : List StructuralFinding) (gs : List String) (ss : List Json),
      vs ≠ [] → (evalStructuredLoop totalProbes ps vs gs ss).isPassed = false
  | [], [], _, _, hNe => False.elim (hNe rfl)
  | [], _ :: _, _, _, _ => rfl
  | p :: rest, vs, gs, ss, hNe => by
      unfold evalStructuredLoop
      dsimp only
      split
      · rfl
      · apply evalStructuredLoop_rejects_nonempty_violations totalProbes rest
        intro hApp
        exact hNe (List.append_eq_nil_iff.mp hApp).1

private theorem evalStructuredLoop_rejects_probe_violation (totalProbes : Nat)
    (p : StructuredSurfaceProbe) (v : StructuralFinding)
    (hFind : v ∈ findStructuredViolations p) :
    ∀ (ps : List StructuredSurfaceProbe) (vs : List StructuralFinding) (gs : List String) (ss : List Json),
      p ∈ ps → (evalStructuredLoop totalProbes ps vs gs ss).isPassed = false
  | [], _, _, _, hMem => by cases hMem
  | q :: rest, vs, gs, ss, hMem => by
      unfold evalStructuredLoop
      dsimp only
      split
      · rfl
      · rcases List.mem_cons.mp hMem with rfl | hTail
        · apply evalStructuredLoop_rejects_nonempty_violations totalProbes rest
          intro hNil
          have hEmpty := (List.append_eq_nil_iff.mp hNil).2
          rw [hEmpty] at hFind; cases hFind
        · exact evalStructuredLoop_rejects_probe_violation totalProbes p v hFind rest _ _ _ hTail

/-- **Kernel Soundness of Structured Surface Probes**: if ANY probe finds a
structural node violation, `evalStructuredSurfaceProbes` MUST fail closed. -/
theorem evalStructuredSurfaceProbes_rejects_violation
    (targetName : String) (probes : List StructuredSurfaceProbe)
    (p : StructuredSurfaceProbe) (v : StructuralFinding)
    (hMem : p ∈ probes) (hFind : v ∈ findStructuredViolations p) :
    (evalStructuredSurfaceProbes targetName probes).isPassed = false := by
  unfold evalStructuredSurfaceProbes
  cases hEmp : probes.isEmpty with
  | true =>
      have hNil := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      exact evalStructuredLoop_rejects_probe_violation probes.length p v hFind probes [] [] [] hMem

/-! ## 2. Language-Agnostic Dispatch-Table Completeness & Fail-Closed Contract -/

/-- Language-agnostic summary of a parsed dispatch table (`switch`, `match`,
`cond`, jump table) extracted by the downstream deterministic engineering layer. -/
structure DispatchTableProbe where
  label : String
  filePath : String := "<host>"
  line : Nat := 0
  handlerName : String
  handledCases : List String
  requiredCases : List String
  hasDefault : Bool
  defaultFailsClosed : Bool
  rawPassthroughDetected : Bool := false
  requireFailClosedDefault : Bool := true
  forbidRawPassthrough : Bool := true
  deriving DecidableEq, Repr

/-- Audit one `DispatchTableProbe` for missing cases, non-fail-closed defaults,
and raw pass-through violations. -/
def auditDispatchTableProbe (p : DispatchTableProbe) : List StructuralFinding :=
  let missing := p.requiredCases.filterMap fun req =>
    if p.handledCases.contains req then none
    else some
      { probeLabel := p.label
        filePath := p.filePath
        line := p.line
        kind := "dispatch-missing-case"
        detail := s!"handler '{p.handlerName}' does not handle required case '{req}'" }
  let openDefault :=
    if p.requireFailClosedDefault && (!p.hasDefault || !p.defaultFailsClosed) then
      [{ probeLabel := p.label
         filePath := p.filePath
         line := p.line
         kind := "dispatch-default-not-fail-closed"
         detail := s!"handler '{p.handlerName}' lacks a fail-closed default branch (hasDefault={p.hasDefault})" }]
    else []
  let rawPass :=
    if p.forbidRawPassthrough && p.rawPassthroughDetected then
      [{ probeLabel := p.label
         filePath := p.filePath
         line := p.line
         kind := "dispatch-raw-passthrough"
         detail := s!"handler '{p.handlerName}' forwards raw untranslated input in its fallback path" }]
    else []
  missing ++ openDefault ++ rawPass

/-- Evaluate a list of `DispatchTableProbe`s fail-closed. -/
def evalDispatchTableProbes (targetName : String)
    (probes : List DispatchTableProbe) : Verdict :=
  if probes.isEmpty then
    .vacuous s!"target '{targetName}' declares zero dispatch-table audit probes"
  else
    let findings := probes.flatMap auditDispatchTableProbe
    match findings with
    | [] =>
        .passed (Json.mkObj
          [ ("dispatchTablesChecked", Lean.toJson probes.length),
            ("findingsCount", Lean.toJson (0 : Nat)) ])
    | f :: rest =>
        .refuted s!"dispatch-table:{f.probeLabel}"
          (Json.mkObj
            [ ("findingsCount", Lean.toJson (rest.length + 1)),
              ("findings", .arr ((f :: rest).map Lean.toJson).toArray) ])

theorem evalDispatchTableProbes_rejects_empty (targetName : String) :
    (evalDispatchTableProbes targetName []).isPassed = false := rfl

private theorem flatMap_nonempty_of_mem {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (x : α) (y : β), x ∈ xs → y ∈ f x → y ∈ xs.flatMap f
  | [], _, _, hMem, _ => by cases hMem
  | a :: xs, x, y, hMem, hY => by
      simp only [List.flatMap_cons, List.mem_append]
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact Or.inl hY
      · exact Or.inr (flatMap_nonempty_of_mem f xs x y hTail hY)

/-- **Kernel Soundness of Dispatch-Table Audit**: if ANY probe emits a
`StructuralFinding` (missing case, non-fail-closed default, or raw passthrough),
`evalDispatchTableProbes` MUST fail closed (`isPassed = false`). -/
theorem evalDispatchTableProbes_rejects_finding
    (targetName : String) (probes : List DispatchTableProbe)
    (p : DispatchTableProbe) (f : StructuralFinding)
    (hMem : p ∈ probes) (hFind : f ∈ auditDispatchTableProbe p) :
    (evalDispatchTableProbes targetName probes).isPassed = false := by
  unfold evalDispatchTableProbes
  cases hEmp : probes.isEmpty with
  | true =>
      have hNil := List.isEmpty_iff.mp hEmp
      rw [hNil] at hMem; cases hMem
  | false =>
      have hIn : f ∈ probes.flatMap auditDispatchTableProbe :=
        flatMap_nonempty_of_mem auditDispatchTableProbe probes p f hMem hFind
      cases hAll : probes.flatMap auditDispatchTableProbe with
      | nil => rw [hAll] at hIn; cases hIn
      | cons _ _ => rfl

end LeanPoo.Challenge.Structural
