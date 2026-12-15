import LeanPoo.Quint.Cache
import LeanPoo.Verification.AdaptiveProfile

/-!
  Pure Conformance, Fault-Injection & Cache-Identity Models
  (`LeanPoo.Verification.ConformanceModel`).

  Zero-IO formal core for `LeanPoo.Verification.Conformance` with kernel-proved
  anti-confirmation-bias soundness theorems (`0 sorryAx`, `0 native_decide`):
  - `conformance_sound_rejects_divergence`
  - `applyUniqueFault_rejects_ambiguous_or_missing`
  - `fault_campaign_sound_rejects_surviving_mutant`
  - `conformance_cache_invalidated_by_spec_change`
  - `conformance_cache_invalidated_by_watch_change`
-/

namespace LeanPoo.Verification

/-- Verdict of replaying one generated trace against a real implementation. -/
structure TraceReplayVerdict where
  traceIndex : Nat
  quintGenerated : Bool
  implExitZero : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- A trace replay conforms iff the trace generated cleanly, the real
implementation accepted every state transition, and neither watchdog tripped. -/
def TraceReplayVerdict.conforms (v : TraceReplayVerdict) : Bool :=
  v.quintGenerated && v.implExitZero && !v.timedOut && !v.oomKilled

/-- A differential conformance campaign passes iff it executed at least one
trace and EVERY trace conformed to the real implementation. -/
def conformanceCampaignPassed (verdicts : List TraceReplayVerdict) : Bool :=
  !verdicts.isEmpty && verdicts.all TraceReplayVerdict.conforms

/-- Anti-confirmation-bias theorem 1: any single real-implementation divergence
(or failed trace generation / timeout / OOM) forces the entire conformance
campaign to fail — zero silent passes. -/
theorem conformance_sound_rejects_divergence (verdicts : List TraceReplayVerdict)
    (v : TraceReplayVerdict) (hMem : v ∈ verdicts)
    (hBad : v.implExitZero = false ∨ v.quintGenerated = false ∨
            v.timedOut = true ∨ v.oomKilled = true) :
    conformanceCampaignPassed verdicts = false := by
  unfold conformanceCampaignPassed
  have hNotConf : v.conforms = false := by
    unfold TraceReplayVerdict.conforms
    rcases hBad with h | h | h | h <;> simp [h]
  have hAllFalse : verdicts.all TraceReplayVerdict.conforms = false := by
    rw [List.all_eq_false]
    exact ⟨v, hMem, by simp [hNotConf]⟩
  simp [hAllFalse]

/-- Count non-overlapping occurrences of `needle` in `haystack` (via `splitOn`). -/
def countOccurrences (haystack needle : String) : Nat :=
  if needle.isEmpty then 0
  else (haystack.splitOn needle).length - 1

/-- Apply a fault substitution ONLY when `original` occurs strictly once in
`source` (rejecting stale/missing or ambiguous fault definitions). -/
def applyUniqueFault (source original mutant : String) : Option String :=
  if countOccurrences source original == 1 then
    some (source.replace original mutant)
  else
    none

/-- Soundness of unique fault injection: missing (`0`) or ambiguous (`>= 2`)
fault anchors are deterministically rejected (`none`). -/
theorem applyUniqueFault_rejects_ambiguous_or_missing (source original mutant : String)
    (hNe : countOccurrences source original ≠ 1) :
    applyUniqueFault source original mutant = none := by
  unfold applyUniqueFault
  have hF : (countOccurrences source original == 1) = false := by
    simp [beq_eq_false_iff_ne, hNe]
  simp [hF]

/-- Verdict of one injected fault case against an oracle. -/
structure FaultCaseVerdict where
  caseName : String
  uniqueAnchor : Bool
  oracleRejectedFault : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- A fault case is killed iff the fault anchor matched uniquely, the oracle
actively rejected the mutated model, and neither resource guard tripped. -/
def FaultCaseVerdict.killed (v : FaultCaseVerdict) : Bool :=
  v.uniqueAnchor && v.oracleRejectedFault && !v.timedOut && !v.oomKilled

/-- A red-team fault campaign passes iff the intact baseline passed, at least
one fault was tested, and EVERY injected fault was killed by the oracle. -/
def faultCampaignPassed (baselinePassed : Bool) (verdicts : List FaultCaseVerdict) : Bool :=
  baselinePassed && !verdicts.isEmpty && verdicts.all FaultCaseVerdict.killed

/-- Anti-confirmation-bias theorem 2: any surviving mutant (an injected bug
that the oracle failed to reject) forces the fault campaign to fail, catching
vacuous invariants or weak test suites. -/
theorem fault_campaign_sound_rejects_surviving_mutant (baselinePassed : Bool)
    (verdicts : List FaultCaseVerdict) (v : FaultCaseVerdict) (hMem : v ∈ verdicts)
    (hSurvived : v.oracleRejectedFault = false ∨ v.uniqueAnchor = false) :
    faultCampaignPassed baselinePassed verdicts = false := by
  unfold faultCampaignPassed
  have hNotKilled : v.killed = false := by
    unfold FaultCaseVerdict.killed
    rcases hSurvived with h | h <;> simp [h]
  have hAllFalse : verdicts.all FaultCaseVerdict.killed = false := by
    rw [List.all_eq_false]
    exact ⟨v, hMem, by simp [hNotKilled]⟩
  simp [hAllFalse]

/-- Exact source-, transitive-import-, and watched-implementation-bound cache
identity for a differential conformance campaign. -/
structure ConformanceCacheIdentity where
  specHash : String
  importsHash : String
  watchHash : String
  mainModule? : Option String
  invariant? : Option String
  maxSteps : Nat
  traces : Nat
  seedStart : Nat
  implCmd : String
  implArgs : List String
  deriving DecidableEq, Repr

/-- Serialize a `ConformanceCacheIdentity` into a canonical receipt key string. -/
def ConformanceCacheIdentity.canonicalString (id : ConformanceCacheIdentity) : String :=
  String.intercalate "|"
    [ "conformance-v1",
      id.specHash,
      id.importsHash,
      id.watchHash,
      id.mainModule?.getD "<default>",
      id.invariant?.getD "<none>",
      toString id.maxSteps,
      toString id.traces,
      toString id.seedStart,
      id.implCmd,
      String.intercalate "," id.implArgs ]

/-- Soundness of conformance caching: changing the spec invalidates the
cached conformance identity. -/
theorem conformance_cache_invalidated_by_spec_change (id1 id2 : ConformanceCacheIdentity)
    (hNe : id1.specHash ≠ id2.specHash) : id1 ≠ id2 := by
  intro hEq
  exact hNe (congrArg ConformanceCacheIdentity.specHash hEq)

/-- Soundness of conformance caching: changing any watched production module or
oracle implementation invalidates the cached conformance identity. -/
theorem conformance_cache_invalidated_by_watch_change (id1 id2 : ConformanceCacheIdentity)
    (hNe : id1.watchHash ≠ id2.watchHash) : id1 ≠ id2 := by
  intro hEq
  exact hNe (congrArg ConformanceCacheIdentity.watchHash hEq)

/-! ## Transitive Oracle Local-Include Hashing (`extractOracleIncludeTargets` / `oracleBundleHash`) -/

/-- Extract a local relative include path from a single oracle source line:
- Scheme/Lisp: `(include "rel/path.ss")`
- C/C++: `#include "rel/path.h"`
Skips blank lines, comment lines (`;` or `//`), absolute paths (`/`), and
Gambit runtime library roots (`~~`). -/
def extractOracleIncludeTarget (line : String) : Option String :=
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty || trimmed.startsWith ";" || trimmed.startsWith "//" then
    none
  else
    let rest? : Option String :=
      match trimmed.splitOn "(include \"" with
      | [_, r] => some r
      | _ =>
          match trimmed.splitOn "#include \"" with
          | [_, r] => some r
          | _ => none
    match rest? with
    | none => none
    | some r =>
        match r.splitOn "\"" with
        | target :: _ =>
            if target.isEmpty || target.startsWith "/" || target.startsWith "~~" then none
            else some target
        | [] => none

/-- Extract all local relative include targets referenced by an oracle file. -/
def extractOracleIncludeTargets (content : String) : List String :=
  (content.splitOn "\n").filterMap extractOracleIncludeTarget

/-- Deterministic content hash of an oracle file bundled with its transitively
included local helper files. When `includedHashes` is empty, reduces identically
to `hashString128 oracleBody` for standalone oracles. -/
def oracleBundleHash (oracleBody : String) (includedHashes : List (String × String)) : String :=
  if includedHashes.isEmpty then
    LeanPoo.Quint.hashString128 oracleBody
  else
    let sorted := includedHashes.mergeSort (fun a b => a.1 <= b.1)
    let incLines := sorted.map fun (p, h) => s!"include:{p}={h}"
    LeanPoo.Quint.hashString128 <|
      String.intercalate "\n" (LeanPoo.Quint.hashString128 oracleBody :: incLines)

/-- Standalone oracles with no local includes preserve exact single-file digests. -/
theorem oracleBundleHash_standalone_eq (oracleBody : String) :
    oracleBundleHash oracleBody [] = LeanPoo.Quint.hashString128 oracleBody :=
  rfl

/-- Comment lines (`;` or `//`) are never parsed as oracle include directives. -/
theorem extractOracleIncludeTarget_skips_comments (line : String)
    (hComment : line.trimAscii.toString.startsWith ";" = true ∨
                line.trimAscii.toString.startsWith "//" = true) :
    extractOracleIncludeTarget line = none := by
  dsimp only [extractOracleIncludeTarget]
  rcases hComment with h | h <;> simp only [h, Bool.or_true, Bool.true_or, ↓reduceIte]

/-- Soundness of transitive oracle include caching: any change to an included
helper file that alters `oracleBundleHash` strictly invalidates the conformance
cache identity. -/
theorem conformance_cache_invalidated_by_oracle_include_change
    (id1 id2 : ConformanceCacheIdentity)
    (oracleBody : String) (inc1 inc2 : List (String × String))
    (hW1 : id1.watchHash = oracleBundleHash oracleBody inc1)
    (hW2 : id2.watchHash = oracleBundleHash oracleBody inc2)
    (hNe : oracleBundleHash oracleBody inc1 ≠ oracleBundleHash oracleBody inc2) :
    id1 ≠ id2 := by
  apply conformance_cache_invalidated_by_watch_change id1 id2
  rw [hW1, hW2]
  exact hNe

/-! ## Goal-Directed Adversarial Counterexample Search Models & Soundness -/

/-- Search mode for an adversarial Quint goal:
- `reach`: hunt a dangerous/corner state `P` via negated invariant `not(P)`;
  requires Quint to synthesize a concrete ITF counterexample trace reaching `P`
  AND the real production code oracle to pass on that synthesized attack trace.
- `refute`: actively try to break an independent critical safety invariant `S`
  via `--invariant=S` across `maxSamples`; fails loudly if any counterexample
  trace is synthesized. -/
inductive AdversarialGoalMode where
  | reach
  | refute
  deriving DecidableEq, Repr

/-- Canonical wire tag for an `AdversarialGoalMode`. -/
def AdversarialGoalMode.tag : AdversarialGoalMode → String
  | .reach => "reach"
  | .refute => "refute"

/-- Declarative adversarial counterexample-search goal attached to a suite target. -/
structure AdversarialGoalSpec where
  name : String
  predicate : String
  mode : AdversarialGoalMode := .reach
  maxSamples : Nat := 500
  maxSteps : Nat := 30
  tier : VerificationTier := .blocking
  step : Option String := none
  deriving DecidableEq, Repr

/-- True iff an `AdversarialGoalSpec` is structurally well-formed. -/
def AdversarialGoalSpec.valid (g : AdversarialGoalSpec) : Bool :=
  !g.name.isEmpty && !g.predicate.isEmpty && g.maxSamples >= 1 && g.maxSteps >= 1 &&
    (match g.step with | none => true | some s => !s.isEmpty)

/-- Canonical cache key fragment for an `AdversarialGoalSpec`. -/
def AdversarialGoalSpec.canonicalString (g : AdversarialGoalSpec) : String :=
  let tTag := if g.tier == .blocking then "" else s!":{g.tier.tag}"
  let sTag := match g.step with | none => "" | some s => s!":step={s}"
  s!"{g.name}:{g.mode.tag}:{g.maxSamples}:{g.maxSteps}{tTag}{sTag}:{g.predicate}"

/-- An empty custom step action name is rejected by `AdversarialGoalSpec.valid`. -/
theorem adversarialGoal_valid_rejects_empty_step (g : AdversarialGoalSpec)
    (hStep : g.step = some "") : g.valid = false := by
  simp [AdversarialGoalSpec.valid, hStep]

/-- Outcome of executing one goal-directed adversarial search against spec + real code. -/
structure AdversarialGoalVerdict where
  goalName : String
  mode : AdversarialGoalMode
  quintViolated : Bool
  itfProduced : Bool
  implExitZero : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- Fail-closed verdict predicate for goal-directed adversarial search:
- `.reach` passes iff no resource guard tripped, Quint violated `not(P)` and
  produced an ITF attack trace reaching `P`, AND the real implementation oracle
  handled that attack trace cleanly (`implExitZero = true`).
- `.refute` passes iff no resource guard tripped and Quint found ZERO
  counterexample violating the independent safety predicate `S`. -/
def AdversarialGoalVerdict.passed (v : AdversarialGoalVerdict) : Bool :=
  if v.timedOut || v.oomKilled then
    false
  else
    match v.mode with
    | .reach => v.quintViolated && v.itfProduced && v.implExitZero
    | .refute => !v.quintViolated

/-- Dead/vacuous corner-state goals that Quint could never reach can NEVER pass. -/
theorem adversarialGoal_reach_rejects_unreachable (v : AdversarialGoalVerdict)
    (hMode : v.mode = .reach) (hNoReach : v.quintViolated = false) :
    v.passed = false := by
  unfold AdversarialGoalVerdict.passed
  split
  · rfl
  · simp [hMode, hNoReach]

/-- Synthesized corner-state attack traces that expose a divergence in real
production code can NEVER pass. -/
theorem adversarialGoal_reach_rejects_impl_divergence (v : AdversarialGoalVerdict)
    (hMode : v.mode = .reach) (hDiv : v.implExitZero = false) :
    v.passed = false := by
  unfold AdversarialGoalVerdict.passed
  split
  · rfl
  · simp [hMode, hDiv]

/-- Independent safety predicates refuted by a counterexample can NEVER pass. -/
theorem adversarialGoal_refute_rejects_counterexample (v : AdversarialGoalVerdict)
    (hMode : v.mode = .refute) (hViol : v.quintViolated = true) :
    v.passed = false := by
  unfold AdversarialGoalVerdict.passed
  split
  · rfl
  · simp [hMode, hViol]

/-! ## Language-Agnostic Suite Target Kinds & Declarative Overlay Adapters -/

/-- Verification mode for one declarative suite target:
- `quintItf`: Quint ITF differential trace replay + active fault kill + optional
  goal-directed adversarial counterexample search + overlay source mutations.
- `nativeTest`: Direct language-agnostic binding to any existing native test
  runner (`pytest`, `cargo test`, `go test`, `ctest`, `npm test`, `gxtest`, ...)
  paired with whole-file stratified isolated-overlay source-mutation killing
  (zero separate conformance glue script required). -/
inductive SuiteTargetKind where
  | quintItf
  | nativeTest
  deriving DecidableEq, Repr

/-- Canonical wire tag for a `SuiteTargetKind`. -/
def SuiteTargetKind.tag : SuiteTargetKind → String
  | .quintItf => "quint-itf"
  | .nativeTest => "native-test"

/-- Language-agnostic declarative isolated-overlay adapter for source-mutation
refutation. Downstream repositories declare how their language builds and runs
one mutated source file inside an ephemeral shadow overlay directory using
template placeholders `{overlay}`, `{lib}`, `{source}`, `{shadow}`, `{root}`,
`{case}` — zero language hardcoding inside `LeanPoo`. -/
structure OverlayAdapter where
  buildCmd : Option String := none
  buildArgs : List String := []
  runInOverlay : Bool := false
  envPrepend : List (String × String) := []
  envSet : List (String × String) := []
  oraclePrefixArgs : List String := []
  deriving DecidableEq, Repr

/-- Default language-agnostic overlay adapter: executes the user's test command
directly inside `{overlay}` where the mutated shadow file replaces the original. -/
def OverlayAdapter.defaultInOverlay : OverlayAdapter :=
  { runInOverlay := true }

/-- Merge a base extension adapter with per-target overrides (non-empty override
fields win; `oraclePrefixArgs` / env bindings append cleanly). -/
def OverlayAdapter.merge (base override : OverlayAdapter) : OverlayAdapter :=
  { buildCmd := override.buildCmd.orElse (fun _ => base.buildCmd)
    buildArgs := if override.buildArgs.isEmpty then base.buildArgs else override.buildArgs
    runInOverlay := base.runInOverlay || override.runInOverlay
    envPrepend := base.envPrepend ++ override.envPrepend
    envSet := base.envSet ++ override.envSet
    oraclePrefixArgs := base.oraclePrefixArgs ++ override.oraclePrefixArgs }

/-- Expand deterministic template placeholders (`{overlay}`, `{lib}`, `{source}`,
`{shadow}`, `{root}`, `{case}`) in an adapter argument or environment value. -/
def expandOverlayTemplate (vars : List (String × String)) (s : String) : String :=
  vars.foldl (fun acc (k, v) => acc.replace k v) s

/-- Extract the trailing path component of an executable command
(e.g., `"/usr/bin/pytest"` -> `"pytest"`). -/
def commandBasename (cmd : String) : String :=
  match (cmd.splitOn "/").reverse with
  | last :: _ => last
  | [] => cmd

/-- Merge an optional base adapter with an optional override adapter. -/
private def mergeOptAdapter (base? override? : Option OverlayAdapter) : Option OverlayAdapter :=
  match base?, override? with
  | none, none => none
  | some b, none => some b
  | none, some ov => some ov
  | some b, some ov => some (OverlayAdapter.merge b ov)

/-- Resolve the effective `OverlayAdapter` for `(sourcePath, implCmd)` by merging:
1. Extension adapter (`byExt`, matched via `sourcePath.endsWith ext`),
2. Command adapter (`byCmd`, matched via `implCmd` or `commandBasename implCmd`),
3. Per-target override (`perTarget?`).
Falls back to `OverlayAdapter.defaultInOverlay` when none match. -/
def resolveOverlayAdapterForCommand (perTarget? : Option OverlayAdapter)
    (byExt byCmd : List (String × OverlayAdapter))
    (sourcePath implCmd : String) : OverlayAdapter :=
  let ext? := (byExt.find? fun (ext, _) => !ext.isEmpty && sourcePath.endsWith ext).map (·.2)
  let baseCmd := commandBasename implCmd
  let cmd? := (byCmd.find? fun (k, _) => !k.isEmpty && (k == implCmd || k == baseCmd)).map (·.2)
  let merged? := mergeOptAdapter (mergeOptAdapter ext? cmd?) perTarget?
  merged?.getD OverlayAdapter.defaultInOverlay

/-- Resolve the effective `OverlayAdapter` for `sourcePath` from registered
extension adapters (`byExt`, matched via `sourcePath.endsWith ext`) and an
optional per-target override (`perTarget?`). Falls back to `defaultInOverlay`
when no language adapter is declared. -/
def resolveOverlayAdapter (perTarget? : Option OverlayAdapter)
    (byExt : List (String × OverlayAdapter)) (sourcePath : String) : OverlayAdapter :=
  resolveOverlayAdapterForCommand perTarget? byExt [] sourcePath ""

/-- Canonical cache-key serialization of an `OverlayAdapter`. -/
def OverlayAdapter.canonicalString (a : OverlayAdapter) : String :=
  let bCmd := a.buildCmd.getD ""
  let ep := String.intercalate "," (a.envPrepend.map fun (k, v) => s!"{k}={v}")
  let es := String.intercalate "," (a.envSet.map fun (k, v) => s!"{k}={v}")
  String.intercalate ";"
    [ bCmd, String.intercalate "," a.buildArgs, toString a.runInOverlay,
      ep, es, String.intercalate "," a.oraclePrefixArgs ]

/-- Soundness of language-agnostic fallback: when no language-specific adapter
is configured, `resolveOverlayAdapterForCommand` defaults to executing directly
inside the isolated shadow overlay directory (`runInOverlay = true`). -/
theorem resolveOverlayAdapterForCommand_default_runs_in_overlay
    (sourcePath implCmd : String) :
    (resolveOverlayAdapterForCommand none [] [] sourcePath implCmd).runInOverlay = true :=
  rfl

/-- Backwards-compatible specialization of `resolveOverlayAdapterForCommand_default_runs_in_overlay`. -/
theorem resolveOverlayAdapter_default_runs_in_overlay (sourcePath : String) :
    (resolveOverlayAdapter none [] sourcePath).runInOverlay = true :=
  rfl

/-- Merging an override onto a `runInOverlay = true` base adapter never disables
isolated overlay execution. -/
theorem OverlayAdapter.merge_preserves_runInOverlay_left (base ov : OverlayAdapter)
    (h : base.runInOverlay = true) :
    (OverlayAdapter.merge base ov).runInOverlay = true := by
  simp [OverlayAdapter.merge, h]

/-- Command-scoped declarative adapter lookup selects `ad` directly when no
extension adapter or per-target override is present. -/
theorem resolveOverlayAdapterForCommand_uses_command_override
    (src cmd : String) (ad : OverlayAdapter) (hNonEmpty : cmd.isEmpty = false) :
    resolveOverlayAdapterForCommand none [] [(cmd, ad)] src cmd = ad := by
  simp [resolveOverlayAdapterForCommand, mergeOptAdapter, hNonEmpty]

/-! ## Declarative Live Attack-Trace Replay Model (100% Language-Agnostic) -/

/-- Declarative live attack-trace replay specification attached to any suite
target (`native-test` or `quint-itf`). Replays a universal JSON attack trace
(e.g., synthesized by `LeanPoo.Verification.BackwardSearch` via
`AttackTrace.toJsonString`) against ANY external language binary under
`ProcessGuard`. When `cmd` is omitted, reuses the enclosing target's `implCmd`
and `implArgs`. -/
structure AttackReplaySpec where
  name : String
  traceFile : String
  cmd : Option String := none
  args : List String := []
  expectRejected : Bool := true
  tier : VerificationTier := .blocking
  deriving DecidableEq, Repr

/-- Well-formedness of an `AttackReplaySpec`: non-empty name, non-empty trace
path, and (when provided) non-empty override command. -/
def AttackReplaySpec.valid (a : AttackReplaySpec) : Bool :=
  !a.name.isEmpty && !a.traceFile.isEmpty &&
  match a.cmd with
  | some c => !c.isEmpty
  | none => true

/-- Deterministic canonical serialization for content-addressed suite caching. -/
def AttackReplaySpec.canonicalString (a : AttackReplaySpec) : String :=
  let c := a.cmd.getD ""
  let tTag := if a.tier == .blocking then "" else s!"|{a.tier.tag}"
  s!"{a.name}|{a.traceFile}|{c}|{String.intercalate "," a.args}|{a.expectRejected}{tTag}"

/-- Verdict of replaying one language-agnostic JSON attack trace live against
real production code under `ProcessGuard`. -/
structure AttackReplayVerdict where
  attackName : String
  traceParsed : Bool
  expectRejected : Bool
  observedRejected : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- An attack replay passes iff the trace JSON parsed cleanly, the real code's
rejection behavior matched `expectRejected`, and neither resource guard tripped. -/
def AttackReplayVerdict.passed (v : AttackReplayVerdict) : Bool :=
  v.traceParsed && (v.observedRejected == v.expectRejected) && !v.timedOut && !v.oomKilled

/-- Fail-closed theorem: an unparseable or missing attack trace JSON can never
produce a passing verdict. -/
theorem attackReplayVerdict_rejects_unparsed (v : AttackReplayVerdict)
    (hBad : v.traceParsed = false) :
    v.passed = false := by
  simp [AttackReplayVerdict.passed, hBad]

/-- Fail-closed theorem: if the real implementation fails to reject an expected
attack (or crashes on a defensive reachability trace), the replay fails. -/
theorem attackReplayVerdict_rejects_mismatch (v : AttackReplayVerdict)
    (hNe : v.observedRejected ≠ v.expectRejected) :
    v.passed = false := by
  unfold AttackReplayVerdict.passed
  have hF : (v.observedRejected == v.expectRejected) = false := by
    simp [beq_eq_false_iff_ne, hNe]
  simp [hF]

/-- Fail-closed theorem: any `ProcessGuard` timeout or OOM kill forces the
attack replay verdict to fail. -/
theorem attackReplayVerdict_rejects_guard_trip (v : AttackReplayVerdict)
    (hTrip : v.timedOut = true ∨ v.oomKilled = true) :
    v.passed = false := by
  unfold AttackReplayVerdict.passed
  rcases hTrip with h | h <;> simp [h]

end LeanPoo.Verification
