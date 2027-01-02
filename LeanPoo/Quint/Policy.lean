import LeanPoo.Quint.Loader
import LeanPoo.Quint.Runner
import LeanPoo.Verification.JsonProtoIO
import LeanPoo.Verification.AdaptiveProfile

/-!
  Declarative JSON-POO Adaptive Quint Verification Policy Engine (`LeanPoo.Quint.Policy`).

  Bridges `LeanPoo.Verification.JsonProtoIO` (C3 diamond multi-mixin `extends`,
  `includes`, `$import`, `${self.*}`, `${super.*}`, `$each`, `$variants`, and C4
  non-bypassable `$sealed` / `$appendOnly` / `$min` / `$max` / `$required`) with
  `LeanPoo.Quint.Loader` and `LeanPoo.Quint.Runner`.

  Eliminates hardcoded simulation budgets, step bounds, and static backend flags
  by letting AI agents and engineers declaratively dial verification intensity per
  domain or per specification (e.g., `conservative` 500x16 for fast inner loops,
  `balanced` 2000x25 for CI, `aggressive` 20000x50 or `exhaustive` TLC+Apalache
  for high-risk concurrent seams) via composable JSON-POO overlays whose safety
  floors (`$min`), resource caps (`$max`), and blocking tiers (`$sealed`) cannot
  be weakened.
-/

namespace LeanPoo.Quint

open LeanPoo.Verification

/-! ## 1. Policy Data Model -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Declarative Quint verification profile (materialized from JSON-POO `profiles`). -/
structure QuintPolicyProfile where
  name : String
  includeTest : Bool := true
  includeSim : Bool := true
  includeTlc : Bool := false
  includeApalache : Bool := false
  includeMutants : Bool := true
  maxSteps : Nat := 10
  simSteps : Nat := 25
  simSamples : Nat := 2000
  mutantSimSteps : Nat := 20
  mutantSimSamples : Nat := 500
  mutantBackend : String := "sim"
  invariantOverride? : Option String := none
  deriving BEq, Repr, Inhabited

set_option genSizeOf false in
set_option genInjectivity false in
/-- Declarative per-path / per-domain / per-module adaptive rule overriding the
active profile for matching specifications. -/
structure QuintPolicyRule where
  name : String := ""
  matchSubstr : String
  profile? : Option String := none
  includeTest? : Option Bool := none
  includeSim? : Option Bool := none
  includeTlc? : Option Bool := none
  includeApalache? : Option Bool := none
  includeMutants? : Option Bool := none
  maxSteps? : Option Nat := none
  simSteps? : Option Nat := none
  simSamples? : Option Nat := none
  mutantSimSteps? : Option Nat := none
  mutantSimSamples? : Option Nat := none
  mutantBackend? : Option String := none
  invariantOverride? : Option String := none
  supportsTlc? : Option Bool := none
  tier? : Option VerificationTier := none
  enabled? : Option Bool := none
  deriving BEq, Repr

set_option genSizeOf false in
set_option genInjectivity false in
/-- Complete materialized declarative Quint verification suite policy. -/
structure QuintSuitePolicy where
  defaultProfile : String := "balanced"
  noisePolicy : NoisePolicy := .strict
  scanRoots : List String := []
  runner : RunnerConfig := {}
  profiles : List (String × QuintPolicyProfile) := []
  rules : List QuintPolicyRule := []
  materializedJson : Lean.Json := .null

/-! ## 2. Built-In Composable Base Profiles & Pure Resolution Semantics -/

private def mkBaseProfileObj (incTest incSim incTlc incBmc incMut : Bool)
    (simSamples simSteps mutSamples mutSteps maxSteps : Nat)
    (mutBackend : String) (ext? : Option String := none) : Lean.Json :=
  let base : List (String × Lean.Json) :=
    [ ("includeTest", .bool incTest),
      ("includeSim", .bool incSim),
      ("includeTlc", .bool incTlc),
      ("includeApalache", .bool incBmc),
      ("includeMutants", .bool incMut),
      ("simSamples", Lean.Json.num simSamples),
      ("simSteps", Lean.Json.num simSteps),
      ("mutantSimSamples", Lean.Json.num mutSamples),
      ("mutantSimSteps", Lean.Json.num mutSteps),
      ("maxSteps", Lean.Json.num maxSteps),
      ("mutantBackend", .str mutBackend) ]
  match ext? with
  | some p => Lean.Json.mkObj (("extends", .str p) :: base)
  | none => Lean.Json.mkObj base

/-- Built-in prototype hierarchy (`conservative` < `balanced` < `aggressive` < `exhaustive`)
available as base templates in every JSON-POO Quint policy document. -/
def builtinQuintProfileProtos : List (String × Lean.Json) :=
  [ ("conservative",
      mkBaseProfileObj true true false false true 500 16 200 16 8 "sim"),
    ("balanced",
      mkBaseProfileObj true true false false true 2000 25 500 20 10 "sim" (some "conservative")),
    ("aggressive",
      mkBaseProfileObj true true false false true 20000 50 5000 35 15 "sim" (some "balanced")),
    ("exhaustive",
      mkBaseProfileObj true true true true true 50000 60 5000 40 16 "tlc" (some "aggressive")) ]

/-- Convert a `QuintPolicyProfile` into a `LeanPoo.Quint.DiscoveryProfile`. -/
def QuintPolicyProfile.toDiscoveryProfile (p : QuintPolicyProfile) : DiscoveryProfile :=
  let mBackend : QuintBackend :=
    match p.mutantBackend with
    | "tlc" => .tlc
    | "apalache" => .apalache
    | _ => .sim p.mutantSimSamples
  { includeTest := p.includeTest
    includeSim := p.includeSim
    includeTlc := p.includeTlc
    includeApalache := p.includeApalache
    includeMutants := p.includeMutants
    maxSteps := p.maxSteps
    simSteps := p.simSteps
    simSamples := p.simSamples
    mutantSimSteps := p.mutantSimSteps
    mutantSimSamples := p.mutantSimSamples
    mutantBackend := mBackend
    invariantOverride? := p.invariantOverride? }

/-- True iff `rule` matches `(relPath, moduleName)` (empty `matchSubstr` matches all). -/
def QuintPolicyRule.matches (rule : QuintPolicyRule) (relPath moduleName : String) : Bool :=
  rule.matchSubstr.isEmpty ||
  (relPath.splitOn rule.matchSubstr).length > 1 ||
  (moduleName.splitOn rule.matchSubstr).length > 1

/-- Apply one matching `QuintPolicyRule`'s overrides onto `(prof, tier, enabled, supportsTlc?)`. -/
def applyPolicyRule (profiles : List (String × QuintPolicyProfile))
    (state : QuintPolicyProfile × VerificationTier × Bool × Option Bool)
    (rule : QuintPolicyRule) : QuintPolicyProfile × VerificationTier × Bool × Option Bool :=
  let (curProf, curTier, curEnabled, curSuppTlc?) := state
  let baseProf :=
    match rule.profile? with
    | some pName =>
        match profiles.find? (fun (kv : String × QuintPolicyProfile) => kv.1 == pName) with
        | some (_, p) => p
        | none => curProf
    | none => curProf
  let nextProf : QuintPolicyProfile :=
    { name := rule.profile?.getD baseProf.name
      includeTest := rule.includeTest?.getD baseProf.includeTest
      includeSim := rule.includeSim?.getD baseProf.includeSim
      includeTlc := rule.includeTlc?.getD baseProf.includeTlc
      includeApalache := rule.includeApalache?.getD baseProf.includeApalache
      includeMutants := rule.includeMutants?.getD baseProf.includeMutants
      maxSteps := rule.maxSteps?.getD baseProf.maxSteps
      simSteps := rule.simSteps?.getD baseProf.simSteps
      simSamples := rule.simSamples?.getD baseProf.simSamples
      mutantSimSteps := rule.mutantSimSteps?.getD baseProf.mutantSimSteps
      mutantSimSamples := rule.mutantSimSamples?.getD baseProf.mutantSimSamples
      mutantBackend := rule.mutantBackend?.getD baseProf.mutantBackend
      invariantOverride? := rule.invariantOverride?.orElse (fun _ => baseProf.invariantOverride?) }
  let nextTier := rule.tier?.getD curTier
  let nextEnabled := rule.enabled?.getD curEnabled
  let nextSuppTlc? := rule.supportsTlc?.orElse (fun _ => curSuppTlc?)
  (nextProf, nextTier, nextEnabled, nextSuppTlc?)

/-- Resolve the effective `(profile, tier, enabled, supportsTlcOverride?)` for a
given `(relPath, moduleName)` by layering all matching rules over `activeProfile`. -/
def QuintSuitePolicy.resolveEffective (policy : QuintSuitePolicy)
    (activeProfile : QuintPolicyProfile) (relPath moduleName : String) :
    QuintPolicyProfile × VerificationTier × Bool × Option Bool :=
  policy.rules.foldl
    (fun st rule =>
      if rule.matches relPath moduleName then
        applyPolicyRule policy.profiles st rule
      else
        st)
    (activeProfile, .blocking, true, none)

/-- Gate-pass predicate over tier-tagged Quint outcomes using `AdaptiveProfile`'s
kernel-proved `FindingTriage.blocksGate`. Returns `true` iff no outcome blocks the gate. -/
def triageQuintOutcomes (noisePolicy : NoisePolicy)
    (tagged : List (VerificationTier × JobOutcome)) : Bool :=
  tagged.all fun (tier, o) => !(FindingTriage.blocksGate noisePolicy { tier := tier, passed := o.passed })

/-! ## 3. Pure JSON-POO Policy Parser (Fail-Closed) -/

private def getOptBoolE (obj : Lean.Json) (k : String) (ctx : String) : Except String (Option Bool) :=
  match obj.getObjVal? k with
  | .error _ => .ok none
  | .ok (.bool b) => .ok (some b)
  | .ok _ => .error s!"{ctx}: field '{k}' must be a JSON boolean"

private def getOptNatE (obj : Lean.Json) (k : String) (ctx : String) : Except String (Option Nat) :=
  match obj.getObjVal? k with
  | .error _ => .ok none
  | .ok v =>
      match jNatOfJson? v with
      | some n => .ok (some n)
      | none => .error s!"{ctx}: field '{k}' must be a non-negative integer"

private def getOptStrE (obj : Lean.Json) (k : String) (ctx : String) : Except String (Option String) :=
  match obj.getObjVal? k with
  | .error _ => .ok none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error s!"{ctx}: field '{k}' must be a JSON string"

private def getOptStrListE (obj : Lean.Json) (k : String) (ctx : String) :
    Except String (List String) :=
  match obj.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr xs) =>
      xs.toList.mapM fun x =>
        match x with
        | .str s => .ok s
        | _ => .error s!"{ctx}: field '{k}' must be a JSON array of strings"
  | .ok _ => .error s!"{ctx}: field '{k}' must be a JSON array of strings"

private def parseTierOptE (obj : Lean.Json) (ctx : String) :
    Except String (Option VerificationTier) := do
  match ← getOptStrE obj "tier" ctx with
  | none => pure none
  | some "blocking" => pure (some .blocking)
  | some "exploratory" => pure (some .exploratory)
  | some other => throw s!"{ctx}: invalid tier '{other}' (expected 'blocking' or 'exploratory')"

private def parseNoisePolicyE (obj : Lean.Json) (ctx : String) : Except String NoisePolicy := do
  match ← getOptStrE obj "noisePolicy" ctx with
  | none => pure .strict
  | some "strict" => pure .strict
  | some "quarantine-exploratory" => pure .quarantineExploratory
  | some other =>
      throw s!"{ctx}: invalid noisePolicy '{other}' (expected 'strict' or 'quarantine-exploratory')"

private def parseMutantBackendE (s : String) (ctx : String) : Except String String :=
  if s == "sim" || s == "tlc" || s == "apalache" then .ok s
  else .error s!"{ctx}: invalid mutantBackend '{s}' (expected 'sim', 'tlc', or 'apalache')"

private def checkAllowedKeysE (obj : Lean.Json) (allowed : List String) (ctx : String) :
    Except String Unit :=
  match obj with
  | .obj m =>
      let unknown := m.toList.filterMap fun (k, _) =>
        if k.startsWith "$" || allowed.contains k then none else some k
      if unknown.isEmpty then .ok ()
      else .error s!"{ctx}: unknown key(s): {String.intercalate ", " unknown} (allowed: {String.intercalate ", " allowed})"
  | _ => .error s!"{ctx}: expected a JSON object"

private def allowedTopKeys : List String :=
  ["defaultProfile", "noisePolicy", "scanRoots", "runner", "profiles", "ruleTemplates", "rules"]

private def allowedProfileKeys : List String :=
  ["extends", "includeTest", "includeSim", "includeTlc", "includeApalache", "includeMutants",
   "maxSteps", "simSteps", "simSamples", "mutantSimSteps", "mutantSimSamples",
   "mutantBackend", "invariant"]

private def allowedRuleKeys : List String :=
  ["extends", "name", "match", "profile", "domain",
   "includeTest", "includeSim", "includeTlc", "includeApalache", "includeMutants",
   "maxSteps", "simSteps", "simSamples", "mutantSimSteps", "mutantSimSamples",
   "mutantBackend", "invariant", "supportsTlc", "tier", "enabled"]

private def allowedRunnerKeys : List String :=
  ["quintBin", "rootDir", "cacheDir", "useCache", "workers", "maxHostSlots", "basePort",
   "serverReadyTimeoutMs", "slotAcquireTimeoutMs", "jobTimeoutMs", "maxJobRssMb",
   "nodeHeapMb", "jvmHeapMb", "rayonThreads", "progressEvery"]

private def parsePolicyProfileE (name : String) (j : Lean.Json) (ctx : String) :
    Except String QuintPolicyProfile := do
  checkAllowedKeysE j allowedProfileKeys ctx
  let mBeRaw := (← getOptStrE j "mutantBackend" ctx).getD "sim"
  let mBe ← parseMutantBackendE mBeRaw ctx
  pure
    { name := name
      includeTest := (← getOptBoolE j "includeTest" ctx).getD true
      includeSim := (← getOptBoolE j "includeSim" ctx).getD true
      includeTlc := (← getOptBoolE j "includeTlc" ctx).getD false
      includeApalache := (← getOptBoolE j "includeApalache" ctx).getD false
      includeMutants := (← getOptBoolE j "includeMutants" ctx).getD true
      maxSteps := max 1 ((← getOptNatE j "maxSteps" ctx).getD 10)
      simSteps := max 1 ((← getOptNatE j "simSteps" ctx).getD 25)
      simSamples := max 1 ((← getOptNatE j "simSamples" ctx).getD 2000)
      mutantSimSteps := max 1 ((← getOptNatE j "mutantSimSteps" ctx).getD 20)
      mutantSimSamples := max 1 ((← getOptNatE j "mutantSimSamples" ctx).getD 500)
      mutantBackend := mBe
      invariantOverride? := ← getOptStrE j "invariant" ctx }

private def parsePolicyRuleE (knownProfiles : List String) (j : Lean.Json) (ctx : String) :
    Except String QuintPolicyRule := do
  checkAllowedKeysE j allowedRuleKeys ctx
  let matchSubstr := (← getOptStrE j "match" ctx).getD ""
  let prof? ← getOptStrE j "profile" ctx
  if let some pName := prof? then
    if !knownProfiles.contains pName then
      throw s!"{ctx}: rule references unknown profile '{pName}'"
  let mBe? ←
    match ← getOptStrE j "mutantBackend" ctx with
    | none => pure none
    | some s => some <$> parseMutantBackendE s ctx
  pure
    { name := (← getOptStrE j "name" ctx).getD ""
      matchSubstr := matchSubstr
      profile? := prof?
      includeTest? := ← getOptBoolE j "includeTest" ctx
      includeSim? := ← getOptBoolE j "includeSim" ctx
      includeTlc? := ← getOptBoolE j "includeTlc" ctx
      includeApalache? := ← getOptBoolE j "includeApalache" ctx
      includeMutants? := ← getOptBoolE j "includeMutants" ctx
      maxSteps? := (← getOptNatE j "maxSteps" ctx).map (max 1)
      simSteps? := (← getOptNatE j "simSteps" ctx).map (max 1)
      simSamples? := (← getOptNatE j "simSamples" ctx).map (max 1)
      mutantSimSteps? := (← getOptNatE j "mutantSimSteps" ctx).map (max 1)
      mutantSimSamples? := (← getOptNatE j "mutantSimSamples" ctx).map (max 1)
      mutantBackend? := mBe?
      invariantOverride? := ← getOptStrE j "invariant" ctx
      supportsTlc? := ← getOptBoolE j "supportsTlc" ctx
      tier? := ← parseTierOptE j ctx
      enabled? := ← getOptBoolE j "enabled" ctx }

private def parseRunnerConfigE (j : Lean.Json) (ctx : String) : Except String RunnerConfig := do
  let d : RunnerConfig := {}
  match j.getObjVal? "runner" with
  | .error _ => pure d
  | .ok rObj =>
      match rObj with
      | .obj _ => do
          checkAllowedKeysE rObj allowedRunnerKeys ctx
          pure
            { quintBin := (← getOptStrE rObj "quintBin" ctx).getD d.quintBin
              rootDir := (← getOptStrE rObj "rootDir" ctx).getD d.rootDir
              cacheDir := (← getOptStrE rObj "cacheDir" ctx).getD d.cacheDir
              useCache := (← getOptBoolE rObj "useCache" ctx).getD d.useCache
              workers := max 1 ((← getOptNatE rObj "workers" ctx).getD d.workers)
              maxHostSlots := max 1 ((← getOptNatE rObj "maxHostSlots" ctx).getD d.maxHostSlots)
              basePort := (← getOptNatE rObj "basePort" ctx).getD d.basePort
              serverReadyTimeoutMs := (← getOptNatE rObj "serverReadyTimeoutMs" ctx).getD d.serverReadyTimeoutMs
              slotAcquireTimeoutMs := (← getOptNatE rObj "slotAcquireTimeoutMs" ctx).getD d.slotAcquireTimeoutMs
              jobTimeoutMs := (← getOptNatE rObj "jobTimeoutMs" ctx).getD d.jobTimeoutMs
              maxJobRssMb := (← getOptNatE rObj "maxJobRssMb" ctx).getD d.maxJobRssMb
              nodeHeapMb := (← getOptNatE rObj "nodeHeapMb" ctx).getD d.nodeHeapMb
              jvmHeapMb := (← getOptNatE rObj "jvmHeapMb" ctx).getD d.jvmHeapMb
              rayonThreads := max 1 ((← getOptNatE rObj "rayonThreads" ctx).getD d.rayonThreads)
              progressEvery := (← getOptNatE rObj "progressEvery" ctx).getD d.progressEvery }
      | _ => throw s!"{ctx}: 'runner' must be a JSON object"

/-- Parse and materialize a `QuintSuitePolicy` from a JSON-POO document, resolving
C3 diamond inheritance across `profiles`, `ruleTemplates`, `$variants`, `$each`,
`${self.*}`, `${super.*}`, and C4 `$sealed`/`$appendOnly`/`$min`/`$max`/`$required`. -/
def parseQuintSuitePolicyJsonE (doc : Lean.Json) (ctx : String := "quint-policy") :
    Except String QuintSuitePolicy := do
  let interpDoc ← finalizeProtoInstanceE doc ctx false
  validateRequiredSlotsE interpDoc ctx
  let finDoc ← applyEachProtosE interpDoc ctx
  checkAllowedKeysE finDoc allowedTopKeys ctx
  let some defaultProfile ← getOptStrE finDoc "defaultProfile" ctx
    | throw s!"{ctx}: missing required 'defaultProfile' (no implicit default allowed)"
  let noisePolicy ← parseNoisePolicyE finDoc ctx
  let scanRoots ← getOptStrListE finDoc "scanRoots" ctx
  let runner ← parseRunnerConfigE finDoc s!"{ctx}.runner"
  -- Materialize built-in + user profiles under C3 linearization and C4 contracts
  let userProfilesRaw : List (String × Lean.Json) :=
    match finDoc.getObjVal? "profiles" with
    | .ok (.obj m) => m.toList
    | _ => []
  let combinedEnv := userProfilesRaw ++ builtinQuintProfileProtos
  let allProfileNames :=
    (builtinQuintProfileProtos.map Prod.fst ++ userProfilesRaw.map Prod.fst).foldl
      (fun acc nm => if acc.contains nm then acc else acc ++ [nm]) []
  let mut parsedProfiles : List (String × QuintPolicyProfile) := []
  for nm in allProfileNames do
    let mat ← resolveLinearizedProtoE combinedEnv s!"{ctx}.profiles" nm
    let finP ← finalizeProtoInstanceE mat s!"{ctx}.profiles.{nm}" true
    let parsed ← parsePolicyProfileE nm finP s!"{ctx}.profiles.{nm}"
    parsedProfiles := parsedProfiles ++ [(nm, parsed)]
  if !(parsedProfiles.any fun kv => kv.1 == defaultProfile) then
    throw s!"{ctx}: unknown defaultProfile '{defaultProfile}'"
  -- Materialize rule templates & rules (with C3 extends + $variants)
  let rawTemplates : List (String × Lean.Json) :=
    match finDoc.getObjVal? "ruleTemplates" with
    | .ok (.obj m) => m.toList
    | _ => []
  let matTemplates ← resolveLinearizedProtoMapE [] rawTemplates s!"{ctx}.ruleTemplates"
  let rawRules : List Lean.Json :=
    match finDoc.getObjVal? "rules" with
    | .ok (.arr xs) => xs.toList
    | _ => []
  let mut expandedRules : List Lean.Json := []
  let mut rIdx : Nat := 0
  for rj in rawRules do
    let exp ← expandProtoWithVariantsE matTemplates rj s!"{ctx}.rules[{rIdx}]" true
    expandedRules := expandedRules ++ exp
    rIdx := rIdx + 1
  let knownProfNames := parsedProfiles.map Prod.fst
  let mut parsedRules : List QuintPolicyRule := []
  let mut eIdx : Nat := 0
  for er in expandedRules do
    let pr ← parsePolicyRuleE knownProfNames er s!"{ctx}.rules[{eIdx}]"
    parsedRules := parsedRules ++ [pr]
    eIdx := eIdx + 1
  let materializedProfilesObj :=
    Lean.Json.mkObj (parsedProfiles.map fun (nm, p) =>
      (nm, Lean.Json.mkObj
        [ ("includeTest", .bool p.includeTest),
          ("includeSim", .bool p.includeSim),
          ("includeTlc", .bool p.includeTlc),
          ("includeApalache", .bool p.includeApalache),
          ("includeMutants", .bool p.includeMutants),
          ("simSamples", Lean.Json.num p.simSamples),
          ("simSteps", Lean.Json.num p.simSteps),
          ("mutantSimSamples", Lean.Json.num p.mutantSimSamples),
          ("mutantSimSteps", Lean.Json.num p.mutantSimSteps),
          ("maxSteps", Lean.Json.num p.maxSteps),
          ("mutantBackend", .str p.mutantBackend) ]))
  let materializedDoc :=
    Lean.Json.mkObj
      [ ("defaultProfile", .str defaultProfile),
        ("noisePolicy", .str noisePolicy.tag),
        ("scanRoots", .arr (scanRoots.map Lean.Json.str).toArray),
        ("runner", stripProtoMetaDeep (match finDoc.getObjVal? "runner" with | .ok r => r | .error _ => Lean.Json.mkObj [])),
        ("profiles", materializedProfilesObj),
        ("rules", .arr (expandedRules.map stripProtoMetaDeep).toArray) ]
  pure
    { defaultProfile := defaultProfile
      noisePolicy := noisePolicy
      scanRoots := scanRoots
      runner := runner
      profiles := parsedProfiles
      rules := parsedRules
      materializedJson := materializedDoc }

/-- Parse a raw JSON string into a materialized `QuintSuitePolicy`. -/
def parseQuintSuitePolicyE (rawJson : String) (ctx : String := "quint-policy") :
    Except String QuintSuitePolicy := do
  let j ← Lean.Json.parse rawJson
  parseQuintSuitePolicyJsonE j ctx

/-- Load a declarative JSON-POO Quint policy from disk with zero or more agent
overlay files and inline JSON overlays under non-bypassable C4 contracts. -/
def loadQuintSuitePolicyIO (rootDir : System.FilePath) (policyPath : String)
    (overlayPaths : List String := []) (inlineOverlays : List String := []) :
    IO (Except String QuintSuitePolicy) := do
  match ← loadProtoJsonWithOverlaysIO rootDir policyPath overlayPaths inlineOverlays false with
  | .error err => pure (.error err)
  | .ok mergedDoc => pure (parseQuintSuitePolicyJsonE mergedDoc policyPath)

/-! ## 4. Kernel-Proved Policy & Gate Soundness Theorems (`0 sorryAx`, `0 native_decide`) -/

/-- Soundness Theorem 1: ANY failed `.blocking` Quint job ALWAYS fails the gate
under EVERY `NoisePolicy` (`strict` or `quarantineExploratory`). -/
theorem triageQuintOutcomes_blocking_failure_fails (noisePolicy : NoisePolicy)
    (tagged : List (VerificationTier × JobOutcome)) (o : JobOutcome)
    (hMem : (VerificationTier.blocking, o) ∈ tagged)
    (hFail : o.passed = false) :
    triageQuintOutcomes noisePolicy tagged = false := by
  unfold triageQuintOutcomes
  cases hAll : tagged.all (fun p => !(FindingTriage.blocksGate noisePolicy { tier := p.1, passed := p.2.passed })) with
  | false => rfl
  | true =>
      have hElem := List.all_eq_true.mp hAll (VerificationTier.blocking, o) hMem
      have hBlk : FindingTriage.blocksGate noisePolicy { tier := .blocking, passed := o.passed } = true :=
        blocking_failure_always_blocks_gate noisePolicy _ rfl hFail
      rw [hBlk] at hElem
      cases hElem

/-- Soundness Theorem 2: Under `NoisePolicy.quarantineExploratory`, if every
`.blocking` job passes, failed `.exploratory` aggressive hunts do NOT fail the gate. -/
theorem triageQuintOutcomes_quarantine_ignores_exploratory
    (tagged : List (VerificationTier × JobOutcome))
    (hBlockOk : ∀ o, (VerificationTier.blocking, o) ∈ tagged → o.passed = true) :
    triageQuintOutcomes .quarantineExploratory tagged = true := by
  unfold triageQuintOutcomes
  apply List.all_eq_true.mpr
  intro ⟨tier, o⟩ hMem
  cases tier with
  | blocking =>
      have hp := hBlockOk o hMem
      simp [FindingTriage.blocksGate, hp]
  | exploratory =>
      cases hp : o.passed <;> simp [FindingTriage.blocksGate, hp]

/-- Resolution Identity Theorem 3: when no policy rules are declared,
`resolveEffective` returns the exact active profile with `.blocking` tier. -/
theorem resolveEffective_no_rules_preserves_base (policy : QuintSuitePolicy)
    (active : QuintPolicyProfile) (relPath modName : String)
    (hEmpty : policy.rules = []) :
    policy.resolveEffective active relPath modName = (active, .blocking, true, none) := by
  simp [QuintSuitePolicy.resolveEffective, hEmpty]

/-- Fail-Closed Theorem 4: a rule with empty `matchSubstr` matches every target. -/
theorem policyRule_empty_matches_all (r : QuintPolicyRule) (relPath modName : String)
    (hEmpty : r.matchSubstr = "") :
    r.matches relPath modName = true := by
  simp [QuintPolicyRule.matches, hEmpty]

/-! ## 5. Unified Policy-Driven CLI Runner (`runPolicyVerifyCli`) -/

private def matchesOnly (filter? : Option String) (relPath modName : String) : Bool :=
  match filter? with
  | none => true
  | some needle =>
      (relPath.splitOn needle).length > 1 || (modName.splitOn needle).length > 1

private def normalizeRel (p : String) : String :=
  if p.startsWith "./" then (p.drop 2).toString else p

private def buildPolicyTargetJobs (tgt : LazyVerifyTarget)
    (effProf : QuintPolicyProfile) (suppTlcOverride? : Option Bool) : List QuintCheckJob :=
  let suppTlc := suppTlcOverride?.getD tgt.supportsTlc
  let disc := effProf.toDiscoveryProfile
  let mBackend : QuintBackend :=
    match disc.mutantBackend with
    | .tlc => if suppTlc then .tlc else .sim disc.mutantSimSamples
    | other => other
  tgt.artifact.get.toCheckJobs
    (maxSteps := disc.maxSteps)
    (includeTlc := disc.includeTlc && suppTlc)
    (includeApalache := disc.includeApalache)
    (includeMutants := disc.includeMutants)
    (includeTest := disc.includeTest)
    (includeSim := disc.includeSim)
    (simSteps := disc.simSteps)
    (simSamples := disc.simSamples)
    (mutantSimSteps := disc.mutantSimSteps)
    (mutantSimSamples := disc.mutantSimSamples)
    (mutantBackend := mBackend)
    (invariant := disc.invariantOverride?.getD tgt.invariant)

private def renderPolicyReportJson (profileName : String) (noisePolicy : NoisePolicy)
    (elapsedMs : Nat) (summary : RunnerSummary)
    (tagged : List (VerificationTier × JobOutcome)) (gatePassed : Bool) : Lean.Json :=
  let blockingFailed : Nat :=
    tagged.foldl (fun (n : Nat) (t, o) => if t == .blocking && !o.passed then n + 1 else n) 0
  let exploratoryFailed : Nat :=
    tagged.foldl (fun (n : Nat) (t, o) => if t == .exploratory && !o.passed then n + 1 else n) 0
  let items := tagged.map fun (t, o) =>
    Lean.Json.mkObj
      [ ("label", .str o.label),
        ("tier", .str t.tag),
        ("passed", .bool o.passed),
        ("cached", .bool o.cached),
        ("timedOut", .bool o.timedOut),
        ("oomKilled", .bool o.oomKilled),
        ("peakRssMb", Lean.Json.num o.peakRssMb),
        ("elapsedMs", Lean.Json.num o.elapsedMs) ]
  Lean.Json.mkObj
    [ ("profile", .str profileName),
      ("noisePolicy", .str noisePolicy.tag),
      ("gatePassed", .bool gatePassed),
      ("total", Lean.Json.num summary.total),
      ("cached", Lean.Json.num summary.cached),
      ("executed", Lean.Json.num summary.executed),
      ("failed", Lean.Json.num summary.failed),
      ("blockingFailed", Lean.Json.num blockingFailed),
      ("exploratoryFailed", Lean.Json.num exploratoryFailed),
      ("timedOut", Lean.Json.num summary.timedOut),
      ("oomKilled", Lean.Json.num summary.oomKilled),
      ("peakRssMb", Lean.Json.num summary.peakRssMb),
      ("elapsedMs", Lean.Json.num elapsedMs),
      ("outcomes", .arr items.toArray) ]

/-- Policy-driven Quint verification CLI supporting declarative JSON-POO
policies, agent overlays (`--overlay`, `--overlay-json`), profile switching
(`--profile conservative|balanced|aggressive|exhaustive|<custom>`), `--dump-policy`,
and machine-readable telemetry (`--report-json`). -/
def runPolicyVerifyCli (targets : List LazyVerifyTarget)
    (defaultPolicyPath? : Option String := none) (args : List String) : IO UInt32 := do
  let rec parse (policyPath? profile? filter? reportJson? : Option String)
      (overlays inlineOverlays scanDirs explicitFiles : List String)
      (rootDir : String) (workers? : Option Nat)
      (noCache quiet dumpPolicy : Bool) :
      List String → IO (Option String × Option String × Option String × Option String ×
        List String × List String × List String × List String ×
        String × Option Nat × Bool × Bool × Bool)
    | [] =>
        pure (policyPath?, profile?, filter?, reportJson?, overlays, inlineOverlays,
          scanDirs, explicitFiles, rootDir, workers?, noCache, quiet, dumpPolicy)
    | "--quint-policy" :: rest =>
        parse policyPath? profile? filter? reportJson? overlays inlineOverlays
          scanDirs explicitFiles rootDir workers? noCache quiet dumpPolicy rest
    | "--policy" :: v :: rest =>
        parse (some v) profile? filter? reportJson? overlays inlineOverlays
          scanDirs explicitFiles rootDir workers? noCache quiet dumpPolicy rest
    | "--profile" :: v :: rest =>
        parse policyPath? (some v) filter? reportJson? overlays inlineOverlays
          scanDirs explicitFiles rootDir workers? noCache quiet dumpPolicy rest
    | "--overlay" :: v :: rest =>
        parse policyPath? profile? filter? reportJson? (overlays ++ [v]) inlineOverlays
          scanDirs explicitFiles rootDir workers? noCache quiet dumpPolicy rest
    | "--overlay-json" :: v :: rest =>
        parse policyPath? profile? filter? reportJson? overlays (inlineOverlays ++ [v])
          scanDirs explicitFiles rootDir workers? noCache quiet dumpPolicy rest
    | "--only" :: v :: rest =>
        parse policyPath? profile? (some v) reportJson? overlays inlineOverlays
          scanDirs explicitFiles rootDir workers? noCache quiet dumpPolicy rest
    | "--scan" :: v :: rest =>
        parse policyPath? profile? filter? reportJson? overlays inlineOverlays
          (scanDirs ++ [v]) explicitFiles rootDir workers? noCache quiet dumpPolicy rest
    | "--file" :: v :: rest =>
        parse policyPath? profile? filter? reportJson? overlays inlineOverlays
          scanDirs (explicitFiles ++ [v]) rootDir workers? noCache quiet dumpPolicy rest
    | "--root" :: v :: rest =>
        parse policyPath? profile? filter? reportJson? overlays inlineOverlays
          scanDirs explicitFiles v workers? noCache quiet dumpPolicy rest
    | "--workers" :: v :: rest =>
        let w? := v.toNat?.map (max 1)
        parse policyPath? profile? filter? reportJson? overlays inlineOverlays
          scanDirs explicitFiles rootDir (w?.orElse fun _ => workers?) noCache quiet dumpPolicy rest
    | "--no-cache" :: rest =>
        parse policyPath? profile? filter? reportJson? overlays inlineOverlays
          scanDirs explicitFiles rootDir workers? true quiet dumpPolicy rest
    | "--quiet" :: rest =>
        parse policyPath? profile? filter? reportJson? overlays inlineOverlays
          scanDirs explicitFiles rootDir workers? noCache true dumpPolicy rest
    | "--dump-policy" :: rest =>
        parse policyPath? profile? filter? reportJson? overlays inlineOverlays
          scanDirs explicitFiles rootDir workers? noCache quiet true rest
    | "--report-json" :: v :: rest =>
        parse policyPath? profile? filter? (some v) overlays inlineOverlays
          scanDirs explicitFiles rootDir workers? noCache quiet dumpPolicy rest
    | other :: _ =>
        throw (IO.userError s!"Unknown quint-policy CLI flag: {other}")
  let (polPath?, profArg?, filt?, repJson?, ovs, inlineOvs, cliScans, expFiles,
       rootDir, workers?, noCache, quiet, dumpPolicy) ←
    parse defaultPolicyPath? none none none [] [] [] [] "." none false false false args
  let some polPath := polPath?
    | do
        IO.eprintln "LEANPOO_QUINT_POLICY_ERROR: missing --policy <path.json>"
        return 1
  let policy ←
    match ← loadQuintSuitePolicyIO (System.FilePath.mk rootDir) polPath ovs inlineOvs with
    | .error err =>
        IO.eprintln s!"LEANPOO_QUINT_POLICY_ERROR: {err}"
        return 1
    | .ok p => pure p
  if dumpPolicy then
    IO.println policy.materializedJson.pretty
    return 0
  let activeName := profArg?.getD policy.defaultProfile
  let some activeProf := (policy.profiles.find? fun kv => kv.1 == activeName).map Prod.snd
    | do
        IO.eprintln s!"LEANPOO_QUINT_POLICY_ERROR: unknown profile '{activeName}'"
        return 1
  let effCfg : RunnerConfig :=
    { policy.runner with
      rootDir := rootDir
      workers := workers?.getD policy.runner.workers
      useCache := if noCache then false else policy.runner.useCache }
  let effScanRoots := if cliScans.isEmpty && expFiles.isEmpty then policy.scanRoots else cliScans
  let mut jobs : Array (VerificationTier × QuintCheckJob) := #[]
  let mut projectedSet : Std.HashSet String := {}
  for tgt in targets do
    let nRel := normalizeRel tgt.relPath
    projectedSet := projectedSet.insert nRel
    if expFiles.isEmpty && matchesOnly filt? nRel tgt.moduleName then
      let (effP, tier, enabled, suppTlc?) := policy.resolveEffective activeProf nRel tgt.moduleName
      if enabled then
        for j in buildPolicyTargetJobs tgt effP suppTlc? do
          jobs := jobs.push (tier, j)
  let mut directPaths : Array String := #[]
  let mut seen : Std.HashSet String := {}
  for f in expFiles do
    let nf := normalizeRel f
    if !seen.contains nf then
      seen := seen.insert nf
      directPaths := directPaths.push nf
  for dir in effScanRoots do
    let found ← discoverQuintPaths effCfg.rootDir dir
    for p in found do
      let np := normalizeRel p
      if !projectedSet.contains np && !seen.contains np then
        seen := seen.insert np
        directPaths := directPaths.push np
  for p in directPaths do
    if matchesOnly filt? p p then
      let analysis ← loadQuintFileResolved effCfg.rootDir p
      let modName := (analysis.modules.head?.map QntModuleInfo.name).getD p
      let (effP, tier, enabled, _) := policy.resolveEffective activeProf p modName
      if enabled then
        for j in analysis.toCheckJobs effP.toDiscoveryProfile do
          jobs := jobs.push (tier, j)
  let jobPairs := jobs.toList
  if jobPairs.isEmpty then
    IO.eprintln s!"LEANPOO_QUINT_POLICY_EMPTY (profile={activeName} filter={filt?.getD "<all>"})"
    return 1
  let mut tierByLabel : Std.HashMap String VerificationTier := {}
  for (tier, j) in jobPairs do
    tierByLabel := tierByLabel.insert j.label tier
  let t0 ← IO.monoMsNow
  let summary ← runQuintJobs effCfg (jobPairs.map Prod.snd)
  let elapsed := (← IO.monoMsNow) - t0
  let taggedOutcomes : List (VerificationTier × JobOutcome) :=
    summary.outcomes.map fun o => (tierByLabel.getD o.label .blocking, o)
  let gatePassed := triageQuintOutcomes policy.noisePolicy taggedOutcomes
  let blockingFailed :=
    taggedOutcomes.foldl (fun n (t, o) => if t == .blocking && !o.passed then n + 1 else n) 0
  let exploratoryFailed :=
    taggedOutcomes.foldl (fun n (t, o) => if t == .exploratory && !o.passed then n + 1 else n) 0
  for (tier, o) in taggedOutcomes do
    if o.passed then
      if !quiet then
        let tag := if o.cached then "CACHE-HIT" else "PASS"
        IO.println s!"[{tag}] {o.label}"
    else
      let prefixTag := if tier == .blocking then "FAIL" else "EXPLORATORY-FAIL"
      IO.eprintln s!"[{prefixTag}] {o.label}"
      if !o.detail.isEmpty then
        IO.eprintln o.detail
  if let some repPath := repJson? then
    let repJson := renderPolicyReportJson activeName policy.noisePolicy elapsed summary taggedOutcomes gatePassed
    IO.FS.writeFile (System.FilePath.mk repPath) (repJson.pretty ++ "\n")
  IO.println s!"LEANPOO_QUINT_POLICY_SUMMARY profile={activeName} noise={policy.noisePolicy.tag} total={summary.total} cached={summary.cached} executed={summary.executed} blocking_failed={blockingFailed} exploratory_failed={exploratoryFailed} timed_out={summary.timedOut} oom_killed={summary.oomKilled} peak_rss_mb={summary.peakRssMb} elapsed_ms={elapsed}"
  pure (if gatePassed then 0 else 1)

end LeanPoo.Quint
