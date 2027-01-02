import Lean.Data.Json
import Std.Sync.Mutex

/-!
  Declarative Agent-Adaptive Verification Profiles, Signal/Noise Triage Algebra,
  and Dynamic Work-Queue Parallel Scheduler (`LeanPoo.Verification.AdaptiveProfile`).

  Designed for AI-era formal verification workflows where an agent (or CI
  pipeline) declaratively dials refutation intensity up or down without editing
  specifications or test code:
  1. `RefutationProfile`: named declarative presets (`conservative`, `balanced`,
     `aggressive`, or custom manifest profiles) controlling source-mutation
     depth (`mutantsPerFile`, `blockingMutantsPerFile`), trace/goal sampling
     scales, direct `.qnt` loader budgets, and signal/noise policy.
  2. `VerificationTier` (`blocking` vs `exploratory`) + `NoisePolicy` (`strict`
     vs `quarantineExploratory`): kernel-proved soundness guarantees that
     `.blocking` obligations can NEVER be silenced under any noise policy, while
     aggressive `.exploratory` hunts emit structured findings without breaking
     deterministic CI gates.
  3. `runParallelQueue`: dynamic `Std.Mutex`-backed work-stealing scheduler over
     `IO.asTask`, eliminating lockstep batch stragglers while preserving
     deterministic index-ordered results.
  4. `VerificationReport`: machine-readable JSON telemetry (`--report-json`)
     for programmatic agent triage of blocking vs exploratory findings and
     per-target timings.
-/

namespace LeanPoo.Verification

/-! ## 1. Verification Tiers, Noise Policy, and Triage Algebra -/

/-- Obligation tier for an adversarial goal, attack replay, or source mutant:
- `blocking`: mandatory safety/conformance check that ALWAYS fails closed.
- `exploratory`: aggressive bug-hunting check whose findings are either
  blocking (under `NoisePolicy.strict`) or quarantined as structured telemetry
  (under `NoisePolicy.quarantineExploratory`). -/
inductive VerificationTier where
  | blocking
  | exploratory
  deriving DecidableEq, Repr

/-- Canonical JSON/wire tag for `VerificationTier`. -/
def VerificationTier.tag : VerificationTier → String
  | .blocking => "blocking"
  | .exploratory => "exploratory"

/-- How the verification runner handles `.exploratory` failures:
- `strict`: every `.blocking` and `.exploratory` failure fails the gate.
- `quarantineExploratory`: every `.blocking` failure still fails closed, while
  `.exploratory` failures are reported in structured telemetry without failing
  the blocking CI gate. -/
inductive NoisePolicy where
  | strict
  | quarantineExploratory
  deriving DecidableEq, Repr

/-- Canonical JSON/wire tag for `NoisePolicy`. -/
def NoisePolicy.tag : NoisePolicy → String
  | .strict => "strict"
  | .quarantineExploratory => "quarantine-exploratory"

/-- Triage input for one executed verification check. -/
structure FindingTriage where
  tier : VerificationTier
  passed : Bool
  deriving DecidableEq, Repr

/-- Returns `true` iff this finding must fail the verification gate under
`policy`. -/
def FindingTriage.blocksGate (policy : NoisePolicy) (f : FindingTriage) : Bool :=
  if f.passed then
    false
  else
    match f.tier, policy with
    | .blocking, _ => true
    | .exploratory, .strict => true
    | .exploratory, .quarantineExploratory => false

/-- Kernel soundness theorem: a failed `.blocking` check ALWAYS fails the gate,
regardless of `NoisePolicy` (aggressive quarantine can never weaken mandatory
safety gates). -/
theorem blocking_failure_always_blocks_gate (policy : NoisePolicy) (f : FindingTriage)
    (hTier : f.tier = .blocking) (hFail : f.passed = false) :
    f.blocksGate policy = true := by
  simp [FindingTriage.blocksGate, hTier, hFail]

/-- Under `NoisePolicy.quarantineExploratory`, a failed `.exploratory` check is
isolated as advisory telemetry rather than breaking the blocking gate. -/
theorem quarantine_isolates_exploratory_failure (f : FindingTriage)
    (hTier : f.tier = .exploratory) (hFail : f.passed = false) :
    f.blocksGate .quarantineExploratory = false := by
  simp [FindingTriage.blocksGate, hTier, hFail]

/-- Under `NoisePolicy.strict`, even `.exploratory` failures fail closed. -/
theorem strict_blocks_exploratory_failure (f : FindingTriage)
    (hTier : f.tier = .exploratory) (hFail : f.passed = false) :
    f.blocksGate .strict = true := by
  simp [FindingTriage.blocksGate, hTier, hFail]

/-- Any passing check never blocks the gate under any `NoisePolicy`. -/
theorem passed_finding_never_blocks (policy : NoisePolicy) (f : FindingTriage)
    (hPass : f.passed = true) :
    f.blocksGate policy = false := by
  simp [FindingTriage.blocksGate, hPass]

/-! ## 2. Declarative Agent-Adaptive Verification Profiles -/

/-- Scale a positive budget `base` by percentage `pct`, clamping at `>= 1`. -/
def scaleBudget (base pct : Nat) : Nat :=
  max 1 ((base * pct) / 100)

/-- Scaled budgets are always strictly positive (`>= 1`). -/
theorem scaleBudget_pos (base pct : Nat) : scaleBudget base pct >= 1 := by
  unfold scaleBudget
  exact Nat.le_max_left 1 _

/-- Scaling by `100%` is the identity on any positive budget (`base >= 1`). -/
theorem scaleBudget_100 (base : Nat) (h : base >= 1) : scaleBudget base 100 = base := by
  unfold scaleBudget
  have hDiv : base * 100 / 100 = base := Nat.mul_div_cancel base (by decide)
  rw [hDiv]
  exact Nat.max_eq_right h

set_option genSizeOf false in
set_option genInjectivity false in
/-- Declarative verification profile controlling refutation aggressiveness,
sampling budgets, and signal/noise separation. Language-agnostic and
JSON-configurable in suite manifests or selectable via `--profile <name>`. -/
structure RefutationProfile where
  name : String
  mutantsPerFile : Nat := 2
  blockingMutantsPerFile : Nat := 2
  traceScalePct : Nat := 100
  goalSampleScalePct : Nat := 100
  goalStepScalePct : Nat := 100
  quintSimSamples : Nat := 2000
  quintMutantSamples : Nat := 500
  includeExploratory : Bool := false
  noisePolicy : NoisePolicy := .strict
  deriving Repr

instance : BEq RefutationProfile where
  beq a b :=
    a.name == b.name &&
    a.mutantsPerFile == b.mutantsPerFile &&
    a.blockingMutantsPerFile == b.blockingMutantsPerFile &&
    a.traceScalePct == b.traceScalePct &&
    a.goalSampleScalePct == b.goalSampleScalePct &&
    a.goalStepScalePct == b.goalStepScalePct &&
    a.quintSimSamples == b.quintSimSamples &&
    a.quintMutantSamples == b.quintMutantSamples &&
    a.includeExploratory == b.includeExploratory &&
    a.noisePolicy == b.noisePolicy

/-- Fast deterministic inner-loop profile: 1 mutant/file, reduced goal samples,
strict blocking gate, zero exploratory noise. -/
def RefutationProfile.conservative : RefutationProfile :=
  { name := "conservative"
    mutantsPerFile := 1
    blockingMutantsPerFile := 1
    traceScalePct := 100
    goalSampleScalePct := 50
    goalStepScalePct := 100
    quintSimSamples := 1000
    quintMutantSamples := 250
    includeExploratory := false
    noisePolicy := .strict }

/-- Default CI-grade balanced profile: 2 blocking mutants/file, 100% trace and
goal budgets, matching `DiscoveryProfile` defaults cleanly. -/
def RefutationProfile.balanced : RefutationProfile :=
  { name := "balanced"
    mutantsPerFile := 2
    blockingMutantsPerFile := 2
    traceScalePct := 100
    goalSampleScalePct := 100
    goalStepScalePct := 100
    quintSimSamples := 2000
    quintMutantSamples := 500
    includeExploratory := false
    noisePolicy := .strict }

/-- AI-agent deep bug-hunting profile: 4 mutants/file (2 blocking + 2
exploratory), 150% traces, 200% adversarial goal samples, 125% steps, 2x Quint
loader samples, exploratory goals enabled, quarantined signal/noise telemetry. -/
def RefutationProfile.aggressive : RefutationProfile :=
  { name := "aggressive"
    mutantsPerFile := 4
    blockingMutantsPerFile := 2
    traceScalePct := 150
    goalSampleScalePct := 200
    goalStepScalePct := 125
    quintSimSamples := 4000
    quintMutantSamples := 1000
    includeExploratory := true
    noisePolicy := .quarantineExploratory }

/-- Built-in profile presets available to every manifest without boilerplate. -/
def builtinRefutationProfiles : List RefutationProfile :=
  [RefutationProfile.conservative, RefutationProfile.balanced, RefutationProfile.aggressive]

/-- Structural well-formedness of a `RefutationProfile`: non-empty name,
positive scale/sample budgets, and `blockingMutantsPerFile <= mutantsPerFile`. -/
def RefutationProfile.valid (p : RefutationProfile) : Bool :=
  !p.name.isEmpty &&
  p.blockingMutantsPerFile <= p.mutantsPerFile &&
  p.traceScalePct >= 1 &&
  p.goalSampleScalePct >= 1 &&
  p.goalStepScalePct >= 1 &&
  p.quintSimSamples >= 1 &&
  p.quintMutantSamples >= 1

/-- Fail-closed validation theorem: a profile cannot require more blocking
mutants than its total `mutantsPerFile` budget. -/
theorem refutationProfile_valid_rejects_blocking_gt_total (p : RefutationProfile)
    (hGt : p.blockingMutantsPerFile > p.mutantsPerFile) :
    p.valid = false := by
  unfold RefutationProfile.valid
  have hDec : decide (p.blockingMutantsPerFile ≤ p.mutantsPerFile) = false :=
    decide_eq_false (Nat.not_le.mpr hGt)
  simp [hDec]

/-- Resolve a normalized profile key, preferring user-declared manifest `custom`
profiles over `builtinRefutationProfiles`. Fails closed on unknown names. -/
def resolveRefutationProfileKey (custom : List RefutationProfile) (key : String) :
    Except String RefutationProfile :=
  match custom.find? fun p => p.name == key with
  | some p => pure p
  | none =>
      match builtinRefutationProfiles.find? fun p => p.name == key with
      | some p => pure p
      | none =>
          throw s!"unknown refutation profile '{key}' (built-ins: conservative, balanced, aggressive)"

/-- Resolve a profile by name (trimming ASCII whitespace), preferring manifest
`custom` profiles over `builtinRefutationProfiles`. -/
def resolveRefutationProfile (custom : List RefutationProfile) (name : String) :
    Except String RefutationProfile :=
  resolveRefutationProfileKey custom name.trimAscii.toString

/-- Built-in `"balanced"` profile always resolves cleanly. -/
theorem resolveRefutationProfile_builtin_balanced :
    resolveRefutationProfileKey [] "balanced" = .ok RefutationProfile.balanced := by
  rfl

set_option genSizeOf false in
set_option genInjectivity false in
/-- Parameter-level cache identity tuple for a `RefutationProfile`. Every knob
that changes execution rigor is represented so a weaker profile's receipt can
never satisfy a stronger profile. -/
structure ProfileCacheIdentity where
  mutantsPerFile : Nat
  blockingMutantsPerFile : Nat
  traceScalePct : Nat
  goalSampleScalePct : Nat
  goalStepScalePct : Nat
  quintSimSamples : Nat
  quintMutantSamples : Nat
  includeExploratory : Bool
  noisePolicy : NoisePolicy
  deriving BEq, Repr

/-- Project a `RefutationProfile` to its `ProfileCacheIdentity`. -/
def RefutationProfile.cacheIdentity (p : RefutationProfile) : ProfileCacheIdentity :=
  { mutantsPerFile := p.mutantsPerFile
    blockingMutantsPerFile := p.blockingMutantsPerFile
    traceScalePct := p.traceScalePct
    goalSampleScalePct := p.goalSampleScalePct
    goalStepScalePct := p.goalStepScalePct
    quintSimSamples := p.quintSimSamples
    quintMutantSamples := p.quintMutantSamples
    includeExploratory := p.includeExploratory
    noisePolicy := p.noisePolicy }

/-- Canonical cache key string for a `ProfileCacheIdentity`. -/
def ProfileCacheIdentity.canonicalString (c : ProfileCacheIdentity) : String :=
  String.intercalate ":"
    [ "prof-v1",
      toString c.mutantsPerFile,
      toString c.blockingMutantsPerFile,
      toString c.traceScalePct,
      toString c.goalSampleScalePct,
      toString c.goalStepScalePct,
      toString c.quintSimSamples,
      toString c.quintMutantSamples,
      toString c.includeExploratory,
      c.noisePolicy.tag ]

/-- True iff `p` has the exact default parameters of `RefutationProfile.balanced`
(enabling zero-churn warm reuse of default receipts while isolating any modified
or non-default profile). -/
def RefutationProfile.usesDefaultBalancedParams (p : RefutationProfile) : Bool :=
  p.cacheIdentity == RefutationProfile.balanced.cacheIdentity

/-- Cache tag appended to suite/mutation keys: empty for exact default balanced
parameters, full canonical identity string for any other profile or override. -/
def RefutationProfile.suiteCacheTag (p : RefutationProfile) : String :=
  if p.usesDefaultBalancedParams then "" else p.cacheIdentity.canonicalString

/-- Distinct `mutantsPerFile` settings strictly separate cache identities. -/
theorem profileCacheIdentity_distinguishes_mutants (p1 p2 : RefutationProfile)
    (hNe : p1.mutantsPerFile ≠ p2.mutantsPerFile) :
    p1.cacheIdentity ≠ p2.cacheIdentity := by
  intro hEq
  exact hNe (congrArg ProfileCacheIdentity.mutantsPerFile hEq)

/-- Distinct `noisePolicy` settings strictly separate cache identities. -/
theorem profileCacheIdentity_distinguishes_noisePolicy (p1 p2 : RefutationProfile)
    (hNe : p1.noisePolicy ≠ p2.noisePolicy) :
    p1.cacheIdentity ≠ p2.cacheIdentity := by
  intro hEq
  exact hNe (congrArg ProfileCacheIdentity.noisePolicy hEq)

/-- Determine the `VerificationTier` of source mutant index `idx` (0-based)
under `profile`: the first `blockingMutantsPerFile` mutants are `.blocking`,
and any additional mutants are `.exploratory`. -/
def sourceMutantTier (profile : RefutationProfile) (mutantIdx : Nat) : VerificationTier :=
  if mutantIdx < profile.blockingMutantsPerFile then .blocking else .exploratory

/-! ## 3. JSON Parsers for Tiers, Noise Policies, and Declarative Profiles -/

/-- Parse an optional `"tier"` JSON field (`"blocking"` or `"exploratory"`),
defaulting to `.blocking` when omitted. -/
def parseVerificationTierE (obj : Lean.Json) (ctx : String) :
    Except String VerificationTier :=
  match obj.getObjVal? "tier" with
  | .error _ => pure .blocking
  | .ok (.str "blocking") => pure .blocking
  | .ok (.str "exploratory") => pure .exploratory
  | .ok _ => throw s!"{ctx}: field 'tier' must be \"blocking\" or \"exploratory\""

private def parseNoisePolicyE (obj : Lean.Json) (defaultPol : NoisePolicy) (ctx : String) :
    Except String NoisePolicy :=
  match obj.getObjVal? "noisePolicy" with
  | .error _ => pure defaultPol
  | .ok (.str "strict") => pure .strict
  | .ok (.str "quarantine-exploratory") => pure .quarantineExploratory
  | .ok _ => throw s!"{ctx}: field 'noisePolicy' must be \"strict\" or \"quarantine-exploratory\""

private def parseOptNatE (obj : Lean.Json) (key : String) (defaultVal : Nat) (minVal : Nat)
    (ctx : String) : Except String Nat :=
  match obj.getObjVal? key with
  | .error _ => pure defaultVal
  | .ok v => do
      let n ← (v.getNat?).mapError fun e => s!"{ctx}: invalid '{key}' ({e})"
      if n < minVal then
        throw s!"{ctx}: field '{key}' must be >= {minVal}"
      pure n

private def parseOptBoolE (obj : Lean.Json) (key : String) (defaultVal : Bool) (ctx : String) :
    Except String Bool :=
  match obj.getObjVal? key with
  | .error _ => pure defaultVal
  | .ok (.bool b) => pure b
  | .ok _ => throw s!"{ctx}: field '{key}' must be a JSON boolean"

/-- Parse one declarative `RefutationProfile` JSON object, inheriting omitted
fields from a built-in preset of the same `key` (or `balanced`). -/
def parseOneRefutationProfileE (key : String) (v : Lean.Json) (ctx : String) :
    Except String RefutationProfile := do
  let profName ←
    match v.getObjVal? "name" with
    | .error _ => pure key
    | .ok (.str s) =>
        let t := s.trimAscii.toString
        if t.isEmpty then throw s!"{ctx}: field 'name' must be non-empty" else pure t
    | .ok _ => throw s!"{ctx}: field 'name' must be a JSON string"
  let base :=
    (builtinRefutationProfiles.find? fun p => p.name == key).getD
      { RefutationProfile.balanced with name := profName }
  let muts ← parseOptNatE v "mutantsPerFile" base.mutantsPerFile 0 ctx
  let defaultBlock := min base.blockingMutantsPerFile muts
  let blockMuts ← parseOptNatE v "blockingMutantsPerFile" defaultBlock 0 ctx
  let tracePct ← parseOptNatE v "traceScalePct" base.traceScalePct 1 ctx
  let goalSampPct ← parseOptNatE v "goalSampleScalePct" base.goalSampleScalePct 1 ctx
  let goalStepPct ← parseOptNatE v "goalStepScalePct" base.goalStepScalePct 1 ctx
  let qSim ← parseOptNatE v "quintSimSamples" base.quintSimSamples 1 ctx
  let qMut ← parseOptNatE v "quintMutantSamples" base.quintMutantSamples 1 ctx
  let inclExp ← parseOptBoolE v "includeExploratory" base.includeExploratory ctx
  let nPol ← parseNoisePolicyE v base.noisePolicy ctx
  let prof : RefutationProfile :=
    { name := profName
      mutantsPerFile := muts
      blockingMutantsPerFile := blockMuts
      traceScalePct := tracePct
      goalSampleScalePct := goalSampPct
      goalStepScalePct := goalStepPct
      quintSimSamples := qSim
      quintMutantSamples := qMut
      includeExploratory := inclExp
      noisePolicy := nPol }
  if !prof.valid then
    throw s!"{ctx}: invalid profile (require blockingMutantsPerFile <= mutantsPerFile and positive budgets)"
  pure prof

/-- Parse optional top-level `"profiles": { "<name>": { ... } }` map from a
suite manifest. Inheriting from a built-in preset of the same name (or
`balanced` for new names) keeps declarations terse and Scheme-like. -/
def parseProfilesMapE (root : Lean.Json) : Except String (List RefutationProfile) :=
  match root.getObjVal? "profiles" with
  | .error _ => pure []
  | .ok (.obj m) => do
      let mut out : List RefutationProfile := []
      for (name, v) in m.toList do
        let key := name.trimAscii.toString
        if key.isEmpty then
          throw "refute-suite.profiles: profile name must be non-empty"
        let prof ← parseOneRefutationProfileE key v s!"refute-suite.profiles.{key}"
        out := out ++ [prof]
      pure out
  | .ok _ => throw "refute-suite: field 'profiles' must be a JSON object"

/-- Pointwise join of two `RefutationProfile` budgets for multi-domain targets:
takes the deepest exploration budget on every dimension without ever lowering
`blockingMutantsPerFile`. -/
def RefutationProfile.joinDeep (a b : RefutationProfile) : RefutationProfile :=
  if a == b then
    a
  else
    { name := if a.name == b.name then a.name else s!"{a.name}+{b.name}"
      mutantsPerFile := max a.mutantsPerFile b.mutantsPerFile
      blockingMutantsPerFile := max a.blockingMutantsPerFile b.blockingMutantsPerFile
      traceScalePct := max a.traceScalePct b.traceScalePct
      goalSampleScalePct := max a.goalSampleScalePct b.goalSampleScalePct
      goalStepScalePct := max a.goalStepScalePct b.goalStepScalePct
      quintSimSamples := max a.quintSimSamples b.quintSimSamples
      quintMutantSamples := max a.quintMutantSamples b.quintMutantSamples
      includeExploratory := a.includeExploratory || b.includeExploratory
      noisePolicy :=
        match a.noisePolicy, b.noisePolicy with
        | .strict, .strict => .strict
        | _, _ => .quarantineExploratory }

theorem RefutationProfile.joinDeep_ge_left_mutants (a b : RefutationProfile) :
    (a.joinDeep b).mutantsPerFile >= a.mutantsPerFile := by
  unfold RefutationProfile.joinDeep
  split
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

theorem RefutationProfile.joinDeep_ge_right_mutants (a b : RefutationProfile) :
    (a.joinDeep b).mutantsPerFile >= b.mutantsPerFile := by
  unfold RefutationProfile.joinDeep
  split
  · rename_i hEq
    have hM : (a.mutantsPerFile == b.mutantsPerFile) = true := by
      simp only [BEq.beq, Bool.and_eq_true] at hEq
      exact hEq.1.1.1.1.1.1.1.1.2
    have hEqNat : a.mutantsPerFile = b.mutantsPerFile := eq_of_beq hM
    omega
  · exact Nat.le_max_right _ _

theorem RefutationProfile.joinDeep_ge_left_blocking (a b : RefutationProfile) :
    (a.joinDeep b).blockingMutantsPerFile >= a.blockingMutantsPerFile := by
  unfold RefutationProfile.joinDeep
  split
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

/-- Declarative per-target effective profile resolution lattice:
1. Explicit CLI override (`cliOverride?`), if present;
2. Target-level `"profile"` (from atomic fragment, `targetTemplates`, or POO
   `targetOverrides` overlay), if present;
3. Deepest join across matching `domainProfiles` for the target's `domains`;
4. Suite `defaultProfile`. -/
def resolveTargetEffectiveProfile (defaultProfile : RefutationProfile)
    (domainProfiles : List (String × RefutationProfile))
    (targetDomains : List String)
    (targetProfile? : Option RefutationProfile)
    (cliOverride? : Option RefutationProfile := none) : RefutationProfile :=
  match cliOverride? with
  | some p => p
  | none =>
      match targetProfile? with
      | some p => p
      | none =>
          let matched := targetDomains.filterMap fun d =>
            (domainProfiles.find? fun kv => kv.1 == d).map Prod.snd
          match matched with
          | [] => defaultProfile
          | first :: rest => rest.foldl RefutationProfile.joinDeep first

theorem resolveTargetEffectiveProfile_cli_overrides (defP cliP : RefutationProfile)
    (domPs : List (String × RefutationProfile)) (doms : List String)
    (targetP? : Option RefutationProfile) :
    resolveTargetEffectiveProfile defP domPs doms targetP? (some cliP) = cliP := rfl

theorem resolveTargetEffectiveProfile_target_overrides_domain (defP targetP : RefutationProfile)
    (domPs : List (String × RefutationProfile)) (doms : List String) :
    resolveTargetEffectiveProfile defP domPs doms (some targetP) none = targetP := rfl

theorem resolveTargetEffectiveProfile_falls_back_to_default (defP : RefutationProfile)
    (doms : List String) :
    resolveTargetEffectiveProfile defP [] doms none none = defP := by
  unfold resolveTargetEffectiveProfile
  have hNil : doms.filterMap (fun _ => (none : Option RefutationProfile)) = [] := by
    induction doms with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp [hNil]

/-! ## 4. Structured Machine-Readable Telemetry (`VerificationReport`) -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- One quarantined exploratory finding surfaced during an aggressive sweep. -/
structure ExploratoryFinding where
  target : String
  kind : String
  probeId : String
  detail : String
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Per-target execution timing, effective profile, and memory telemetry. -/
structure TargetTiming where
  target : String
  cached : Bool
  elapsedMs : Nat
  peakRssMb : Nat
  profile : String := "balanced"
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Per-domain rollup statistics inside a `VerificationReport`. -/
structure DomainRollupEntry where
  domain : String
  targets : Nat
  exploratoryFindings : Nat
  deriving BEq, Repr

/-- Aggregate target counts and exploratory findings per declarative domain. -/
def computeDomainRollup (targetDomains : List (String × List String))
    (findings : List ExploratoryFinding) : List DomainRollupEntry :=
  let domains :=
    (targetDomains.flatMap Prod.snd).foldl
      (fun acc d => if acc.contains d then acc else acc ++ [d]) []
  domains.map fun d =>
    let matching := targetDomains.filter fun td => td.2.contains d
    let targetNames := matching.map Prod.fst
    let fCount := (findings.filter fun f => targetNames.contains f.target).length
    { domain := d, targets := matching.length, exploratoryFindings := fCount }

theorem computeDomainRollup_nil (findings : List ExploratoryFinding) :
    computeDomainRollup [] findings = [] := rfl

set_option genSizeOf false in
set_option genInjectivity false in
/-- Full machine-readable verification report emitted by `--report-json`. -/
structure VerificationReport where
  profile : RefutationProfile
  blockingOk : Bool
  targetsTotal : Nat
  targetsPassed : Nat
  targetsCached : Nat
  targetsFailed : Nat
  mutantsBlockingKilled : Nat
  mutantsBlockingTotal : Nat
  mutantsExploratoryKilled : Nat
  mutantsExploratoryTotal : Nat
  exploratoryFindings : List ExploratoryFinding
  targetTimings : List TargetTiming
  domainRollup : List DomainRollupEntry := []
  peakRssMb : Nat
  elapsedMs : Nat
  deriving Repr

/-- Serialize a `VerificationReport` to strict JSON (`leanpoo.verification-report.v1`). -/
def VerificationReport.toJson (r : VerificationReport) : Lean.Json :=
  let findingsJson := Lean.Json.arr <| (r.exploratoryFindings.map fun f =>
    Lean.Json.mkObj
      [ ("target", Lean.Json.str f.target),
        ("kind", Lean.Json.str f.kind),
        ("probeId", Lean.Json.str f.probeId),
        ("detail", Lean.Json.str f.detail) ]).toArray
  let timingsJson := Lean.Json.arr <| (r.targetTimings.map fun t =>
    Lean.Json.mkObj
      [ ("target", Lean.Json.str t.target),
        ("profile", Lean.Json.str t.profile),
        ("cached", Lean.Json.bool t.cached),
        ("elapsedMs", Lean.Json.num t.elapsedMs),
        ("peakRssMb", Lean.Json.num t.peakRssMb) ]).toArray
  let rollupJson := Lean.Json.arr <| (r.domainRollup.map fun d =>
    Lean.Json.mkObj
      [ ("domain", Lean.Json.str d.domain),
        ("targets", Lean.Json.num d.targets),
        ("exploratoryFindings", Lean.Json.num d.exploratoryFindings) ]).toArray
  Lean.Json.mkObj
    [ ("schema", Lean.Json.str "leanpoo.verification-report.v1"),
      ("profile", Lean.Json.str r.profile.name),
      ("noisePolicy", Lean.Json.str r.profile.noisePolicy.tag),
      ("includeExploratory", Lean.Json.bool r.profile.includeExploratory),
      ("blockingOk", Lean.Json.bool r.blockingOk),
      ("targetsTotal", Lean.Json.num r.targetsTotal),
      ("targetsPassed", Lean.Json.num r.targetsPassed),
      ("targetsCached", Lean.Json.num r.targetsCached),
      ("targetsFailed", Lean.Json.num r.targetsFailed),
      ("mutantsBlockingKilled", Lean.Json.num r.mutantsBlockingKilled),
      ("mutantsBlockingTotal", Lean.Json.num r.mutantsBlockingTotal),
      ("mutantsExploratoryKilled", Lean.Json.num r.mutantsExploratoryKilled),
      ("mutantsExploratoryTotal", Lean.Json.num r.mutantsExploratoryTotal),
      ("exploratoryFindingsCount", Lean.Json.num r.exploratoryFindings.length),
      ("exploratoryFindings", findingsJson),
      ("domainRollup", rollupJson),
      ("targetTimings", timingsJson),
      ("peakRssMb", Lean.Json.num r.peakRssMb),
      ("elapsedMs", Lean.Json.num r.elapsedMs) ]

/-! ## 5. Dynamic Work-Queue Parallel Scheduler (`runParallelQueue`) -/

set_option genSizeOf false in
set_option genInjectivity false in
private structure QueueState (β : Type) where
  nextIdx : Nat
  results : Array (Option (Except IO.Error β))

/-- Execute `fn idx item` across `items` using a bounded pool of `workers`
dedicated tasks pulling dynamically from a shared `Std.Mutex` work queue.
Eliminates lockstep batch stragglers while preserving exact deterministic index
order `0 .. items.size - 1` in the returned array. -/
def runParallelQueue {α β : Type} (workers : Nat) (items : Array α)
    (fn : Nat → α → IO β) : IO (Array (Except IO.Error β)) := do
  let n := items.size
  if n == 0 then
    return #[]
  let w := min (max 1 workers) n
  if w <= 1 then
    let mut out : Array (Except IO.Error β) := Array.mkEmpty n
    for i in [0:n] do
      if h : i < items.size then
        let r ← try
            let v ← fn i items[i]
            pure (.ok v)
          catch err =>
            pure (.error err)
        out := out.push r
    return out
  let state ← Std.Mutex.new ({ nextIdx := 0, results := Array.replicate n none } : QueueState β)
  let workerLoop : IO Unit := do
    let mut done := false
    while !done do
      let idx? ← state.atomically do
        let st ← get
        if st.nextIdx < n then
          let i := st.nextIdx
          set { st with nextIdx := i + 1 }
          pure (some i)
        else
          pure none
      match idx? with
      | none => done := true
      | some i =>
          if h : i < items.size then
            let r ← try
                let v ← fn i items[i]
                pure (.ok v)
              catch err =>
                pure (.error err)
            state.atomically do
              let st ← get
              set { st with results := st.results.set! i (some r) }
  let mut tasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty w
  for _ in [0:w] do
    let t ← IO.asTask (prio := .dedicated) workerLoop
    tasks := tasks.push t
  for t in tasks do
    match t.get with
    | .ok _ => pure ()
    | .error err => throw err
  let finalState ← state.atomically get
  let mut out : Array (Except IO.Error β) := Array.mkEmpty n
  for i in [0:n] do
    match finalState.results[i]?.join with
    | some r => out := out.push r
    | none => out := out.push (.error (IO.userError s!"runParallelQueue: missing slot {i}"))
  pure out

/-! ## 6. Fail-Closed Target Selection Filter (`selectTargetsByNames`) -/

/-- Filter manifest entries by explicit target names (`--target <name>`).
- When `filters` is empty, returns all `items` in original order.
- When `filters` is non-empty, verifies EVERY requested name exists in
  `items.map nameOf` (fail-closed against typos) and returns matching items
  preserving original manifest order. -/
def selectTargetsByNames {α : Type} (nameOf : α → String) (filters : List String)
    (items : List α) : Except String (List α) :=
  if filters.isEmpty then
    .ok items
  else
    let known := items.map nameOf
    let unknown := filters.filter fun f => !known.contains f
    if !unknown.isEmpty then
      .error s!"unknown target(s): {String.intercalate ", " unknown}"
    else
      .ok (items.filter fun x => filters.contains (nameOf x))

/-- Empty target filter returns the full item list untouched. -/
theorem selectTargetsByNames_empty {α : Type} (nameOf : α → String) (items : List α) :
    selectTargetsByNames nameOf [] items = .ok items := by
  simp [selectTargetsByNames]

/-- Requesting any unknown target name fails closed instead of silently running
zero targets. -/
theorem selectTargetsByNames_rejects_unknown {α : Type} (nameOf : α → String)
    (filters : List String) (items : List α) (f : String)
    (hMem : f ∈ filters) (hUnknown : (items.map nameOf).contains f = false) :
    (selectTargetsByNames nameOf filters items).isOk = false := by
  have hNe : filters.isEmpty = false := by
    cases filters with
    | nil => cases hMem
    | cons _ _ => rfl
  unfold selectTargetsByNames
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  have hUnkMem : f ∈ filters.filter (fun x => !(items.map nameOf).contains x) :=
    List.mem_filter.mpr ⟨hMem, by rw [hUnknown]; rfl⟩
  have hUnkNe : (filters.filter (fun x => !(items.map nameOf).contains x)).isEmpty = false := by
    cases hEq : filters.filter (fun x => !(items.map nameOf).contains x) with
    | nil => rw [hEq] at hUnkMem; cases hUnkMem
    | cons _ _ => rfl
  rw [hUnkNe]
  rfl

/-- Every item selected by `selectTargetsByNames` belongs to the original list. -/
theorem selectTargetsByNames_subset {α : Type} (nameOf : α → String)
    (filters : List String) (items selected : List α)
    (hOk : selectTargetsByNames nameOf filters items = .ok selected)
    (x : α) (hX : x ∈ selected) : x ∈ items := by
  unfold selectTargetsByNames at hOk
  split at hOk
  · cases hOk
    exact hX
  · dsimp only at hOk
    split at hOk
    · cases hOk
    · cases hOk
      exact (List.mem_filter.mp hX).1

/-! ## 7. Fail-Closed Verification Domain Filter (`selectTargetsByDomains`) -/

/-- Filter manifest entries by declarative verification domains (`--domain <name>`,
e.g. `safety`, `optimization-refinement`, `algebraic-law`, `theoretical-bound`).
Fails closed if any requested domain does not appear on at least one item. -/
def selectTargetsByDomains {α : Type} (domainsOf : α → List String)
    (domainFilters : List String) (items : List α) : Except String (List α) :=
  if domainFilters.isEmpty then
    .ok items
  else
    let known := items.flatMap domainsOf
    let unknown := domainFilters.filter fun d => !known.contains d
    if !unknown.isEmpty then
      .error s!"unknown domain(s): {String.intercalate ", " unknown}"
    else
      .ok (items.filter fun x => (domainsOf x).any fun d => domainFilters.contains d)

theorem selectTargetsByDomains_empty {α : Type} (domainsOf : α → List String) (items : List α) :
    selectTargetsByDomains domainsOf [] items = .ok items := by
  simp [selectTargetsByDomains]

theorem selectTargetsByDomains_rejects_unknown {α : Type} (domainsOf : α → List String)
    (domainFilters : List String) (items : List α) (d : String)
    (hMem : d ∈ domainFilters) (hUnknown : (items.flatMap domainsOf).contains d = false) :
    (selectTargetsByDomains domainsOf domainFilters items).isOk = false := by
  have hNe : domainFilters.isEmpty = false := by
    cases domainFilters with
    | nil => cases hMem
    | cons _ _ => rfl
  unfold selectTargetsByDomains
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  have hUnkMem : d ∈ domainFilters.filter (fun x => !(items.flatMap domainsOf).contains x) :=
    List.mem_filter.mpr ⟨hMem, by rw [hUnknown]; rfl⟩
  have hUnkNe : (domainFilters.filter (fun x => !(items.flatMap domainsOf).contains x)).isEmpty = false := by
    cases hEq : domainFilters.filter (fun x => !(items.flatMap domainsOf).contains x) with
    | nil => rw [hEq] at hUnkMem; cases hUnkMem
    | cons _ _ => rfl
  rw [hUnkNe]
  rfl

theorem selectTargetsByDomains_subset {α : Type} (domainsOf : α → List String)
    (domainFilters : List String) (items selected : List α)
    (hOk : selectTargetsByDomains domainsOf domainFilters items = .ok selected)
    (x : α) (hX : x ∈ selected) : x ∈ items := by
  unfold selectTargetsByDomains at hOk
  split at hOk
  · cases hOk
    exact hX
  · dsimp only at hOk
    split at hOk
    · cases hOk
    · cases hOk
      exact (List.mem_filter.mp hX).1

end LeanPoo.Verification
