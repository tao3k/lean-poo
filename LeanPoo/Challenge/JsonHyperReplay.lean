/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Open JSON Hydrators for 2-Safety Non-Interference & 3-Valued Differential
  Witness Replay (`LeanPoo.Challenge.JsonHyperReplay`).

  Eliminates Lean glue boilerplate when users or autonomous agents schedule
  `"prototypes+": ["non-interference", "witness-replay"]` via open JSON-POO
  files (`{"$file": "..."}`, `{"$jsonFile": "..."}`):

  1. `decodeReplayProbeE` (`"replayProbes"`): hydrates differential host
     observations `{input, expectedOut, hostOut, heldOut?, valid?}` directly
     into `Replay.ReplayProbe.ofObservations` under a positive `minHeldOut`
     coverage floor (`max 1 minHeldOut`), inheriting all 3-valued selective
     adjudication theorems (`.refuted`, `.abstain`, `.evidenceSupported`).
  2. `decodeNonInterferenceProbeE` (`"nonInterferenceProbes"`): hydrates
     either:
     - **Trace-pair mode** (`"pairs"`): explicit 2-trace pairs checked via
       `Hyperproperty.NonInterferenceProbe.ofStepPair` with anti-vacuity
       rejection of empty pair arrays; or
     - **Source-order non-interference mode** (`"sourceText"`): comment-stripped
       anchored source-window precedence checking that a canonical/guard token
       (`preferredToken`) precedes an async/ambient-sensitive token
       (`deferredToken`), failing closed if the anchor or either token is absent
       or inverted.
  3. `hyperReplayHydrators`: pluggable `HydratorRegistry` entries wired into
     `builtinHydrators` with kernel-proved `CorePreserved` invariance.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.Refutation
import LeanPoo.Challenge.Hyperproperty
import LeanPoo.Challenge.Replay
import LeanPoo.Verification.JsonProto

namespace LeanPoo.Challenge

open Lean (Json)
open LeanPoo.Verification

/-! ## 1. Minimal JSON Field Decoders -/

private def jhrReqStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: '{k}' must be a string"
  | .error _ => .error s!"{ctx}: missing '{k}'"

private def jhrOptStrE (j : Json) (k ctx d : String) : Except String String :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{ctx}: '{k}' must be a string"

private def jhrOptBoolE (j : Json) (k ctx : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"{ctx}: '{k}' must be a boolean"

private def jhrOptNatE (j : Json) (k ctx : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok v =>
      match jNatOfJson? v with
      | some n => .ok n
      | none => .error s!"{ctx}: '{k}' must be a non-negative integer"

private def jhrValToString (j : Json) : String :=
  match j with
  | .str s => s
  | other => other.compress

private def jhrReqScalarStrE (j : Json) (k ctx : String) : Except String String :=
  match j.getObjVal? k with
  | .ok v => .ok (jhrValToString v)
  | .error _ => .error s!"{ctx}: missing '{k}'"

private def jhrStrListE (j : Json) (k ctx : String) (d : List String) :
    Except String (List String) :=
  match j.getObjVal? k with
  | .error _ => .ok d
  | .ok (.arr xs) =>
      xs.toList.mapM fun
        | .str s => .ok s
        | _ => .error s!"{ctx}: '{k}' elements must be strings"
  | .ok _ => .error s!"{ctx}: '{k}' must be a string array"

/-! ## 2. Open JSON Differential Witness-Replay Hydrator -/

/-- Decoded concrete host-vs-oracle differential observation from JSON. -/
structure JsonReplayEntry where
  input : String
  expectedOut : String
  hostOut : String
  heldOut : Bool := true
  valid : Bool := true
  deriving DecidableEq, Repr

/-- Build a kernel-verified `Replay.ReplayProbe` from decoded JSON observations. -/
def replayProbeOfEntries (label : String) (minHeldOut : Nat)
    (entries : List JsonReplayEntry) : Replay.ReplayProbe :=
  let obs : List (Replay.ReplayObservation (String × String × Bool) String) :=
    entries.map fun e =>
      { input := (e.input, e.expectedOut, e.valid)
        hostOut := e.hostOut
        heldOut := e.heldOut }
  Replay.ReplayProbe.ofObservations
    label
    (fun x => x.2.2)
    (fun x => x.2.1)
    (fun a b => a == b)
    minHeldOut
    obs
    (fun x => Json.str x.1)
    Json.str

private def decodeReplayEntryE (j : Json) : Except String JsonReplayEntry := do
  let inp ← jhrReqScalarStrE j "input" "replayProbes.observations"
  let exp ← jhrReqScalarStrE j "expectedOut" "replayProbes.observations"
  let got ← jhrReqScalarStrE j "hostOut" "replayProbes.observations"
  let held ← jhrOptBoolE j "heldOut" "replayProbes.observations" true
  let val ← jhrOptBoolE j "valid" "replayProbes.observations" true
  .ok { input := inp, expectedOut := exp, hostOut := got, heldOut := held, valid := val }

/-- Decode one JSON object into a `Replay.ReplayProbe`. -/
def decodeReplayProbeE (j : Json) : Except String Replay.ReplayProbe := do
  let label ← jhrReqStrE j "label" "replayProbes"
  let minHeld ← jhrOptNatE j "minHeldOut" "replayProbes" 1
  let entries ← match j.getObjVal? "observations" with
    | .ok (.arr xs) => xs.toList.mapM decodeReplayEntryE
    | .ok _ => .error "replayProbes: 'observations' must be an array"
    | .error _ => .error "replayProbes: missing 'observations'"
  .ok (replayProbeOfEntries label minHeld entries)

/-- **Kernel Soundness (Mismatch Refutation)**: any valid observation entry
with `hostOut ≠ expectedOut` forces `replayProbeOfEntries` to return `.refuted`. -/
theorem replayProbeOfEntries_refutes_mismatch
    (label : String) (minHeldOut : Nat)
    (entries : List JsonReplayEntry) (e : JsonReplayEntry)
    (hMem : e ∈ entries) (hValid : e.valid = true) (hNe : e.hostOut ≠ e.expectedOut) :
    (replayProbeOfEntries label minHeldOut entries).verdict = .refuted := by
  unfold replayProbeOfEntries Replay.ReplayProbe.ofObservations
  dsimp only
  have hFind : ∃ w, Replay.findDivergence
      (fun x : String × String × Bool => x.2.2)
      (fun x => x.2.1)
      (fun a b => a == b)
      (entries.map fun r =>
        { input := (r.input, r.expectedOut, r.valid), hostOut := r.hostOut, heldOut := r.heldOut })
      = some w := by
    have hRec : ∀ (xs : List JsonReplayEntry), e ∈ xs →
        ∃ w, Replay.findDivergence
          (fun x : String × String × Bool => x.2.2)
          (fun x => x.2.1)
          (fun a b => a == b)
          (xs.map fun r =>
            { input := (r.input, r.expectedOut, r.valid), hostOut := r.hostOut, heldOut := r.heldOut })
          = some w := by
      intro xs
      induction xs with
      | nil => intro h; cases h
      | cons a rest ih =>
          intro hM
          unfold Replay.findDivergence
          simp only [List.map_cons, List.findSome?_cons]
          cases hHead : Replay.verifyDivergence
              (fun x : String × String × Bool => x.2.2)
              (fun x => x.2.1)
              (fun u v => u == v)
              { input := (a.input, a.expectedOut, a.valid)
                expectedOut := a.expectedOut
                hostOut := a.hostOut } with
          | true => exact ⟨_, rfl⟩
          | false =>
              rcases List.mem_cons.mp hM with rfl | hTail
              · unfold Replay.verifyDivergence at hHead
                simp only [hValid, beq_self_eq_true, Bool.true_and,
                  Bool.not_eq_false', beq_iff_eq] at hHead
                exact False.elim (hNe hHead)
              · exact ih hTail
    exact hRec entries hMem
  obtain ⟨w, hw⟩ := hFind
  unfold Replay.classifyReplay
  rw [hw]

/-- **Kernel Soundness (Anti-Vacuity Abstention)**: empty observation lists
ALWAYS abstain and can never produce `.evidenceSupported`. -/
theorem replayProbeOfEntries_empty_abstains
    (label : String) (minHeldOut : Nat) :
    (replayProbeOfEntries label minHeldOut []).verdict = .abstain := by
  unfold replayProbeOfEntries Replay.ReplayProbe.ofObservations
    Replay.classifyReplay Replay.findDivergence Replay.validHeldOutCount
  simp only [List.map_nil, List.findSome?_nil, List.filter_nil, List.length_nil]
  have hPos : 0 < max 1 minHeldOut := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 minHeldOut)
  simp [hPos]

/-! ## 3. Open JSON 2-Safety Non-Interference Hydrator -/

/-- Decoded concrete 2-trace pair for `Hyperproperty.NonInterferenceProbe`. -/
structure JsonTracePair where
  leftState : String
  rightState : String
  leftObs : String
  rightObs : String
  lowEquiv : Bool := true
  deriving DecidableEq, Repr

/-- Build a kernel-verified `Hyperproperty.NonInterferenceProbe` from explicit
JSON trace pairs. Empty pair lists fail closed with an explicit vacuity witness
when `requireNonEmpty = true`. -/
def nonInterferenceProbeOfPairs (label : String) (pairs : List JsonTracePair)
    (requireNonEmpty : Bool := true) : Hyperproperty.NonInterferenceProbe :=
  if requireNonEmpty && pairs.isEmpty then
    { label := label
      search := some (Json.mkObj
        [ ("schema", .str "leanpoo.non-interference.v1"),
          ("reason", .str "vacuous-empty-trace-pairs"),
          ("hint", .str "supply at least one low-equivalent trace pair") ]) }
  else
    let indexed := pairs.zipIdx
    let stepFn : (Nat × Bool) → (Nat × Bool) := id
    let lowEq : (Nat × Bool) → (Nat × Bool) → Bool := fun a b =>
      a.1 == b.1 &&
        match pairs[a.1]? with
        | some p => p.lowEquiv
        | none => false
    let lowObs : (Nat × Bool) → String := fun st =>
      match pairs[st.1]? with
      | some p => if st.2 then p.rightObs else p.leftObs
      | none => ""
    let encState : (Nat × Bool) → Json := fun st =>
      match pairs[st.1]? with
      | some p => Json.str (if st.2 then p.rightState else p.leftState)
      | none => Json.str "<oob>"
    let candPairs := indexed.map fun (_, i) => ((i, false), (i, true))
    Hyperproperty.NonInterferenceProbe.ofStepPair
      label lowEq stepFn lowObs (fun a b => a == b) candPairs encState Json.str

private def stripLineCommentWith (prefixes : List String) (line : String) : String :=
  let rec go (ps : List String) (cur : String) : String :=
    match ps with
    | [] => cur
    | p :: rest =>
        if p.isEmpty then go rest cur
        else
          match cur.splitOn p with
          | [] => go rest cur
          | before :: _ => go rest before
  go prefixes line

/-- Source-level precedence non-interference probe: verifies that after
stripping line comments in an anchored window, `preferredToken` (e.g. a
deterministic synchronous artifact check or ambient-environment sanitizer)
appears strictly before `deferredToken` (e.g. an async binary check or
command execution). -/
structure SourceOrderNonInterferenceSpec where
  label : String
  filePath : String := "<host>"
  sourceText : String
  functionAnchor : String := ""
  windowLines : Nat := 80
  preferredToken : String
  deferredToken : String
  stripCommentPrefixes : List String := [";", "//", "#"]
  deriving Repr

private def firstLineWithToken (indexedLines : List (Nat × String)) (tok : String) :
    Option Nat :=
  (indexedLines.find? fun (_, ln) => (ln.splitOn tok).length > 1).map Prod.fst

/-- Evaluate a `SourceOrderNonInterferenceSpec` into a
`Hyperproperty.NonInterferenceProbe`. Fails closed if anchor, `preferredToken`,
or `deferredToken` is missing, or if `deferredToken` precedes or shares a line
before `preferredToken`. -/
def evalSourceOrderNonInterference (spec : SourceOrderNonInterferenceSpec) :
    Hyperproperty.NonInterferenceProbe :=
  let rawLines := spec.sourceText.splitOn "\n"
  let indexed := rawLines.zipIdx.map fun (ln, i) =>
    (i + 1, stripLineCommentWith spec.stripCommentPrefixes ln)
  let anchorLine? : Option Nat :=
    if spec.functionAnchor.isEmpty then some 1
    else firstLineWithToken indexed spec.functionAnchor
  match anchorLine? with
  | none =>
      { label := spec.label
        search := some (Json.mkObj
          [ ("schema", .str "leanpoo.non-interference.v1"),
            ("filePath", .str spec.filePath),
            ("reason", .str "missing-function-anchor"),
            ("functionAnchor", .str spec.functionAnchor) ]) }
  | some startLine =>
      let window := indexed.filter fun (lnNo, _) =>
        lnNo >= startLine && lnNo < startLine + max 1 spec.windowLines
      let pref? := firstLineWithToken window spec.preferredToken
      let def? := firstLineWithToken window spec.deferredToken
      match pref?, def? with
      | some pLine, some dLine =>
          if pLine < dLine then
            { label := spec.label, search := none }
          else
            { label := spec.label
              search := some (Json.mkObj
                [ ("schema", .str "leanpoo.non-interference.v1"),
                  ("filePath", .str spec.filePath),
                  ("reason", .str "precedence-order-inverted"),
                  ("preferredToken", .str spec.preferredToken),
                  ("preferredLine", Lean.toJson pLine),
                  ("deferredToken", .str spec.deferredToken),
                  ("deferredLine", Lean.toJson dLine),
                  ("hint", .str "evaluate canonical/deterministic guard before async or ambient-sensitive branch") ]) }
      | _, _ =>
          { label := spec.label
            search := some (Json.mkObj
              [ ("schema", .str "leanpoo.non-interference.v1"),
                ("filePath", .str spec.filePath),
                ("reason", .str "required-token-missing-in-window"),
                ("preferredToken", .str spec.preferredToken),
                ("preferredFound", .bool pref?.isSome),
                ("deferredToken", .str spec.deferredToken),
                ("deferredFound", .bool def?.isSome) ]) }

private def decodeTracePairE (j : Json) : Except String JsonTracePair := do
  let ls ← jhrReqScalarStrE j "leftState" "nonInterferenceProbes.pairs"
  let rs ← jhrReqScalarStrE j "rightState" "nonInterferenceProbes.pairs"
  let lo ← jhrReqScalarStrE j "leftObs" "nonInterferenceProbes.pairs"
  let ro ← jhrReqScalarStrE j "rightObs" "nonInterferenceProbes.pairs"
  let leq ← jhrOptBoolE j "lowEquiv" "nonInterferenceProbes.pairs" true
  .ok { leftState := ls, rightState := rs, leftObs := lo, rightObs := ro, lowEquiv := leq }

/-- Decode one JSON object into a `Hyperproperty.NonInterferenceProbe`,
supporting either `"pairs"` (2-trace) or `"sourceText"` (source-order). -/
def decodeNonInterferenceProbeE (j : Json) : Except String Hyperproperty.NonInterferenceProbe := do
  let label ← jhrReqStrE j "label" "nonInterferenceProbes"
  match j.getObjVal? "pairs", j.getObjVal? "sourceText" with
  | .ok (.arr xs), _ =>
      let pairs ← xs.toList.mapM decodeTracePairE
      let reqNonEmpty ← jhrOptBoolE j "requireNonEmpty" "nonInterferenceProbes" true
      .ok (nonInterferenceProbeOfPairs label pairs reqNonEmpty)
  | .ok _, _ =>
      .error "nonInterferenceProbes: 'pairs' must be an array"
  | .error _, .ok (.str src) =>
      let fp ← jhrOptStrE j "filePath" "nonInterferenceProbes" "<host>"
      let anchor ← jhrOptStrE j "functionAnchor" "nonInterferenceProbes" ""
      let win ← jhrOptNatE j "windowLines" "nonInterferenceProbes" 80
      let pref ← jhrReqStrE j "preferredToken" "nonInterferenceProbes"
      let deft ← jhrReqStrE j "deferredToken" "nonInterferenceProbes"
      let cmts ← jhrStrListE j "stripCommentPrefixes" "nonInterferenceProbes" [";", "//", "#"]
      .ok (evalSourceOrderNonInterference
        { label := label, filePath := fp, sourceText := src, functionAnchor := anchor
          windowLines := win, preferredToken := pref, deferredToken := deft
          stripCommentPrefixes := cmts })
  | .error _, .ok _ =>
      .error "nonInterferenceProbes: 'sourceText' must be a string"
  | .error _, .error _ =>
      .error "nonInterferenceProbes: requires either 'pairs' array or 'sourceText' string"

/-- **Kernel Soundness (Missing Anchor Fail-Closed)**: whenever a non-empty
`functionAnchor` is absent from the comment-stripped source text,
`evalSourceOrderNonInterference` emits a refutation witness. -/
theorem evalSourceOrderNonInterference_missing_anchor_refutes
    (spec : SourceOrderNonInterferenceSpec)
    (hNonEmpty : spec.functionAnchor.isEmpty = false)
    (hNoAnchor :
      firstLineWithToken
        ((spec.sourceText.splitOn "\n").zipIdx.map fun (ln, i) =>
          (i + 1, stripLineCommentWith spec.stripCommentPrefixes ln))
        spec.functionAnchor = none) :
    (evalSourceOrderNonInterference spec).search.isSome = true := by
  unfold evalSourceOrderNonInterference
  simp [hNonEmpty, hNoAnchor]

/-- **Kernel Soundness (Precedence Inversion Refutation)**: whenever the
anchored window contains `preferredToken` at `pLine` and `deferredToken` at
`dLine` with `dLine ≤ pLine` (order inverted or colliding),
`evalSourceOrderNonInterference` emits a refutation witness. -/
theorem evalSourceOrderNonInterference_inverted_refutes
    (spec : SourceOrderNonInterferenceSpec) (startLine pLine dLine : Nat)
    (hAnchor :
      (if spec.functionAnchor.isEmpty then some 1
       else firstLineWithToken
         ((spec.sourceText.splitOn "\n").zipIdx.map fun (ln, i) =>
           (i + 1, stripLineCommentWith spec.stripCommentPrefixes ln))
         spec.functionAnchor) = some startLine)
    (hPref :
      firstLineWithToken
        (((spec.sourceText.splitOn "\n").zipIdx.map fun (ln, i) =>
          (i + 1, stripLineCommentWith spec.stripCommentPrefixes ln)).filter
          fun (lnNo, _) => lnNo >= startLine && lnNo < startLine + max 1 spec.windowLines)
        spec.preferredToken = some pLine)
    (hDef :
      firstLineWithToken
        (((spec.sourceText.splitOn "\n").zipIdx.map fun (ln, i) =>
          (i + 1, stripLineCommentWith spec.stripCommentPrefixes ln)).filter
          fun (lnNo, _) => lnNo >= startLine && lnNo < startLine + max 1 spec.windowLines)
        spec.deferredToken = some dLine)
    (hInv : ¬ (pLine < dLine)) :
    (evalSourceOrderNonInterference spec).search.isSome = true := by
  unfold evalSourceOrderNonInterference
  dsimp only
  rw [hAnchor]
  dsimp only
  rw [hPref, hDef]
  simp [hInv]

/-! ## 4. Open Pluggable Hydrator Entries -/

private def decodeJhrArrayE {α : Type} (v : Json) (slot : String)
    (f : Json → Except String α) : Except String (List α) :=
  match v with
  | .arr xs => xs.toList.mapM f
  | _ => .error s!"hydrator '{slot}' expects a JSON array"

/-- Open JSON hydrators for `"nonInterferenceProbes"` and `"replayProbes"`. -/
def hyperReplayHydrators : List (String × (Json → Target → Except String Target)) :=
  [ ("nonInterferenceProbes", fun v t => do
      let ps ← decodeJhrArrayE v "nonInterferenceProbes" decodeNonInterferenceProbeE
      .ok { t with nonInterferenceProbes := t.nonInterferenceProbes ++ ps }),
    ("replayProbes", fun v t => do
      let ps ← decodeJhrArrayE v "replayProbes" decodeReplayProbeE
      .ok { t with replayProbes := t.replayProbes ++ ps }) ]

end LeanPoo.Challenge
