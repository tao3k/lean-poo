import LeanPoo.Verification.Feature
import LeanPoo.Verification.Manifest
import LeanPoo.Verification.ManifestProto
import LeanPoo.Verification.BackwardSearch
import LeanPoo.Verification.AdversarialSearch
import LeanPoo.Verification.SourceMutation
import LeanPoo.Verification.Discovery
import LeanPoo.Verification.RefinementPremisesModel
import LeanPoo.Verification.RefinementPremises

/-!
  Kernel-checked Red-Team / Blue-Team tests for the top-level
  `LeanPoo.Verification` architecture (`Feature`, `SourceMutation`, `Discovery`):
  - Multi-feature campaign soundness (findings, failures, surviving mutants)
  - Unique-anchor production source mutation discovery (zero ambiguous anchors)
  - Whole-repo package-import extraction & production-oracle graph construction
  - Axiom hygiene (`0 sorryAx`, `0 native_decide`).
-/

namespace Tests.Verification

open LeanPoo.Verification

private def sampleProdSource : String :=
  "; comment fx<= ignored\n" ++
  "(def (bound-ok? n cap)\n" ++
  "  (if (fx<= n cap) #t #f))\n" ++
  "(def (floor-ok? x lo)\n" ++
  "  (if (fl>= x lo) #t #f))\n"

#guard (discoverUniqueSourceMutants "std/algorithms/bound.ss" sampleProdSource 2).length == 2
#guard (discoverUniqueSourceMutants "std/algorithms/bound.ss" sampleProdSource 2).all fun m =>
  countOccurrences sampleProdSource m.original == 1
#guard compiledArtifactPath ".gerbil/lib" "tao3k/kontinuum" "std/algorithms/bound.ss" ==
  ".gerbil/lib/tao3k/kontinuum/std/algorithms/bound.ssi"
#guard subsystemOfPath "runtime/residency/governor.ss" == "runtime"

private def sampleValidManifestJson : String :=
  "{\"targets\":[{\"name\":\"demo-target\",\"spec\":\"dev/demo.qnt\",\"main\":\"demo\"," ++
  "\"traces\":10,\"maxSteps\":25,\"sources\":[\"std/a.ss\",\"std/b.ss\"]," ++
  "\"implCmd\":\"gxi\",\"implArgs\":[\"t/demo-itf.ss\"]," ++
  "\"fault\":{\"anchor\":\"x' = x + 1\",\"mutant\":\"x' = x + 2\"}}]}"

#guard (parseRefuteSuiteManifestE sampleValidManifestJson).isOk == true
#guard (parseRefuteSuiteManifest sampleValidManifestJson).length == 1
#guard ((parseRefuteSuiteManifest sampleValidManifestJson).head?.map (·.sourceFiles)) ==
  some ["std/a.ss", "std/b.ss"]
#guard ((parseRefuteSuiteManifest sampleValidManifestJson).head?.map (·.batchTraces)) == some false
#guard ((parseRefuteSuiteManifest
  ("{\"targets\":[{\"name\":\"batched\",\"spec\":\"a.qnt\",\"main\":\"a\",\"traces\":4,\"maxSteps\":10," ++
   "\"sources\":[\"a.ss\"],\"implCmd\":\"gxi\",\"implArgs\":[\"o.ss\"],\"batchTraces\":true," ++
   "\"fault\":{\"anchor\":\"x\",\"mutant\":\"y\"}}]}")).head?.map (·.batchTraces)) == some true
#guard (parseRefuteSuiteManifestE
  ("{\"targets\":[{\"name\":\"bad-batch\",\"spec\":\"a.qnt\",\"main\":\"a\",\"traces\":4,\"maxSteps\":10," ++
   "\"sources\":[\"a.ss\"],\"implCmd\":\"gxi\",\"implArgs\":[\"o.ss\"],\"batchTraces\":\"yes\"," ++
   "\"fault\":{\"anchor\":\"x\",\"mutant\":\"y\"}}]}")).isOk == false
#guard (parseRefuteSuiteManifestE "not json").isOk == false
#guard (parseRefuteSuiteManifestE "{\"targets\":[]}").isOk == false
#guard (parseRefuteSuiteManifestE
  ("{\"targets\":[{\"name\":\"dup\",\"spec\":\"a.qnt\",\"main\":\"a\",\"traces\":1,\"maxSteps\":1,\"sources\":[\"a.ss\"],\"implCmd\":\"gxi\",\"implArgs\":[],\"fault\":{\"anchor\":\"x\",\"mutant\":\"y\"}}," ++
   "{\"name\":\"dup\",\"spec\":\"b.qnt\",\"main\":\"b\",\"traces\":1,\"maxSteps\":1,\"sources\":[\"b.ss\"],\"implCmd\":\"gxi\",\"implArgs\":[],\"fault\":{\"anchor\":\"x\",\"mutant\":\"y\"}}]}")).isOk == false
#guard (parseRefuteSuiteManifestE
  "{\"targets\":[{\"name\":\"id-fault\",\"spec\":\"a.qnt\",\"main\":\"a\",\"traces\":1,\"maxSteps\":1,\"sources\":[\"a.ss\"],\"implCmd\":\"gxi\",\"implArgs\":[],\"fault\":{\"anchor\":\"x\",\"mutant\":\"x\"}}]}").isOk == false
#guard (parseFaultManifestE
  "{\"faults\":[{\"case\":\"c1\",\"anchor\":\"x + 1\",\"mutant\":\"x + 2\"}]}").isOk == true
#guard (parseFaultManifestE "{\"faults\":[]}").isOk == false

private def sampleTestSource : String :=
  ";; (import :tao3k/kontinuum/std/ignored-comment)\n" ++
  "(import :std/test\n" ++
  "        :tao3k/kontinuum/std/algorithms/interval-pruner\n" ++
  "        (only-in :tao3k/kontinuum/reasoning/temporal-causality/think-risk-semiring ascent-risk-oplus)\n" ++
  "        :tao3k/kontinuum/std/algorithms/interval-pruner)\n"

#guard extractPackageImports "tao3k/kontinuum" sampleTestSource ==
  ["std/algorithms/interval-pruner.ss",
   "reasoning/temporal-causality/think-risk-semiring.ss"]

#guard extractRelativeImports
  "t/yanxu/Reasoning/temporal-causality/temporal-causality-test.ss"
  "(import \"../../../../reasoning/temporal-causality/think-risk-semiring.ss\")" ==
  ["reasoning/temporal-causality/think-risk-semiring.ss"]

private def sampleGraph :=
  buildProductionOracleGraph
    [ ("t/a-test.ss", ["std/a.ss", "std/b.ss"]),
      ("t/b-test.ss", ["std/b.ss"]) ]

#guard sampleGraph.length == 2
#guard (sampleGraph.find? (fun b => b.sourcePath == "std/b.ss")).map (·.testFiles) ==
  some ["t/b-test.ss", "t/a-test.ss"]

private def passingVerdict : VerificationVerdict :=
  { featureName := "quint"
    kind := .modelCheck
    targetsRun := 10
    targetsPassed := 10
    targetsFailed := 0
    mutantsKilled := 3
    mutantsTotal := 3 }

#guard passingVerdict.soundPassed == true
#guard verificationCampaignPassed [passingVerdict] == true
#guard verificationCampaignPassed [] == false

example :
    ({ passingVerdict with
       findings := [{ featureName := "source-mutation", severity := .critical,
                      sourcePath := "std/a.ss", summary := "nan crash" }] }).soundPassed = false := by
  exact verificationVerdict_rejects_finding _
    { featureName := "source-mutation", severity := .critical,
      sourcePath := "std/a.ss", summary := "nan crash" }
    (by simp)

example :
    ({ passingVerdict with mutantsKilled := 2, mutantsTotal := 3 }).soundPassed = false := by
  exact verificationVerdict_rejects_surviving_mutant _ (by decide)

example :
    verificationCampaignPassed [passingVerdict, { passingVerdict with targetsFailed := 1 }] = false := by
  exact verificationCampaign_sound_rejects_any_failure _
    { passingVerdict with targetsFailed := 1 }
    (by simp)
    (verificationVerdict_rejects_failure _ (by decide))

example :
    sourceMutationCampaignPassed true
      [{ name := "m1", sourcePath := "a.ss", uniqueAnchor := true, killed := false }] = false := by
  exact sourceMutationCampaign_sound_rejects_survivor true _
    { name := "m1", sourcePath := "a.ss", uniqueAnchor := true, killed := false }
    (by simp) (Or.inl rfl)

-- Stratified whole-file mutation selection spans top and bottom of multi-function files
private def sampleStratifiedSource : String :=
  "(def (f1 x) (if (fx<= x 10) 1 0))\n" ++
  "(def (f2 x) (if (fx>= x 20) 1 0))\n" ++
  "(def (f3 x) (if (fx< x 30) 1 0))\n" ++
  "(def (f4 x cap) (fxmin x cap))\n"

#guard (discoverAllUniqueSourceMutants "std/strat.ss" sampleStratifiedSource).length == 4
#guard ((discoverUniqueSourceMutants "std/strat.ss" sampleStratifiedSource 2).map (·.name)) ==
  ["mut-fxle-to-fxgt-L1", "mut-fxmin-to-fxmax-L4"]
-- Inline trailing comments and string literals must NEVER produce equivalent non-code mutants
#guard firstSourceLineMutation? "  live-rev-b     ;; atomic-fxbox >= 1" == none
#guard firstSourceLineMutation? "  (fx<= x 10) ;; keep >= 0" == some ("fxle-to-fxgt", "  (fx> x 10) ;; keep >= 0")
#guard firstSourceLineMutation? "  (error \"block must be >= 28 bytes\" n)" == none
#guard firstSourceLineMutation? "  (when (fx< n 28) (error \"must be >= 28\"))" ==
  some ("fxlt-to-fxgt", "  (when (fx> n 28) (error \"must be >= 28\"))")

-- Adversarial goal JSON parsing & fail-closed validation
private def sampleAdversarialGoalsJson : String :=
  "{\"targets\":[{\"name\":\"goal-demo\",\"spec\":\"dev/demo.qnt\",\"main\":\"demo\"," ++
  "\"traces\":4,\"maxSteps\":20,\"sources\":[\"std/a.ss\"]," ++
  "\"implCmd\":\"gxi\",\"implArgs\":[\"t/demo-itf.ss\"],\"batchTraces\":true," ++
  "\"fault\":{\"anchor\":\"x' = 1\",\"mutant\":\"x' = 2\"}," ++
  "\"adversarialGoals\":[" ++
  "{\"name\":\"corner-max\",\"predicate\":\"lvl == 3\",\"mode\":\"reach\",\"maxSamples\":300,\"maxSteps\":25}," ++
  "{\"name\":\"anti-mono\",\"predicate\":\"lease <= cap\",\"mode\":\"refute\",\"maxSamples\":500}]}]}"

#guard (parseRefuteSuiteManifestE sampleAdversarialGoalsJson).isOk == true
#guard ((parseRefuteSuiteManifest sampleAdversarialGoalsJson).head?.map (fun e => e.adversarialGoals.length)) == some 2
#guard (parseRefuteSuiteManifestE
  ("{\"targets\":[{\"name\":\"bad-mode\",\"spec\":\"a.qnt\",\"main\":\"a\",\"traces\":1,\"maxSteps\":5," ++
   "\"sources\":[\"a.ss\"],\"implCmd\":\"gxi\",\"implArgs\":[],\"fault\":{\"anchor\":\"x\",\"mutant\":\"y\"}," ++
   "\"adversarialGoals\":[{\"name\":\"g1\",\"predicate\":\"p\",\"mode\":\"unknown\"}]}]}")).isOk == false
#guard (parseRefuteSuiteManifestE
  ("{\"targets\":[{\"name\":\"dup-goal\",\"spec\":\"a.qnt\",\"main\":\"a\",\"traces\":1,\"maxSteps\":5," ++
   "\"sources\":[\"a.ss\"],\"implCmd\":\"gxi\",\"implArgs\":[],\"fault\":{\"anchor\":\"x\",\"mutant\":\"y\"}," ++
   "\"adversarialGoals\":[{\"name\":\"g1\",\"predicate\":\"p\"},{\"name\":\"g1\",\"predicate\":\"q\"}]}]}")).isOk == false

-- Backward state-space search: automatically refutes a buggy antitonicity inversion
-- where stepping from pressure level 2 -> 3 lets lease jump UP from 125 -> 250.
private def buggyLeaseUniverse : List (Nat × Nat) :=
  [(0, 500), (1, 250), (2, 125), (3, 250)]

private def buggyLeaseStep : (Nat × Nat) → List (String × (Nat × Nat))
  | (0, 500) => [("raise-1", (1, 250))]
  | (1, 250) => [("raise-2", (2, 125))]
  | (2, 125) => [("open-breaker-bug", (3, 250))]
  | _ => []

private def buggyLeaseSys : BackwardSystem (Nat × Nat) String :=
  BackwardSystem.ofForwardStep (fun s => s == (0, 500)) buggyLeaseUniverse buggyLeaseStep

private def buggyRefutation : BackwardRefuteResult (Nat × Nat) String :=
  backwardSearch buggyLeaseSys [(3, 250)] 6 32

#guard buggyRefutation.isRefuted == true
#guard buggyRefutation ==
  .refuted { initial := (0, 500)
             steps := [("raise-1", (1, 250)), ("raise-2", (2, 125)), ("open-breaker-bug", (3, 250))] }

-- Constructive kernel proof that backwardSearch refutes the candidate invariant `(s.1 = 3 → s.2 ≤ 125)`!
example :
    ¬ (∀ s, Reachable buggyLeaseSys.isInit buggyLeaseSys.stepRel s → (s.1 = 3 → s.2 ≤ 125)) := by
  apply backwardSearch_refutes_invariant buggyLeaseSys [(3, 250)] (fun s => s.1 = 3 → s.2 ≤ 125)
    6 32 ((32 + 1 + 1) * 16)
    { initial := (0, 500)
      steps := [("raise-1", (1, 250)), ("raise-2", (2, 125)), ("open-breaker-bug", (3, 250))] }
  · intro s hs hInv
    simp only [List.mem_singleton] at hs
    subst hs
    have hLe := hInv rfl
    omega
  · rfl

-- Fixed system (level 3 stays clamped at 125): backward search exhausts with ZERO counterexample!
private def fixedLeaseStep : (Nat × Nat) → List (String × (Nat × Nat))
  | (0, 500) => [("raise-1", (1, 250))]
  | (1, 250) => [("raise-2", (2, 125))]
  | (2, 125) => [("open-breaker-fixed", (3, 125))]
  | _ => []

private def fixedLeaseSys : BackwardSystem (Nat × Nat) String :=
  BackwardSystem.ofForwardStep (fun s => s == (0, 500))
    [(0, 500), (1, 250), (2, 125), (3, 125), (3, 250)] fixedLeaseStep

#guard (backwardSearch fixedLeaseSys [(3, 250)] 6 32).isRefuted == false

-- Universal language-agnostic JSON export of synthesized BackwardSearch attack traces
private def sampleAttackJson : String :=
  match buggyRefutation with
  | .refuted tr =>
      tr.toJsonString
        (fun s => Lean.Json.mkObj [("lvl", Lean.Json.num s.1), ("lease", Lean.Json.num s.2)])
        Lean.Json.str
  | _ => ""

#guard (Lean.Json.parse sampleAttackJson).isOk == true
#guard (sampleAttackJson.splitOn "open-breaker-bug").length > 1

-- Language-agnostic declarative overlay + command adapters & `native-test` manifest (Python + Rust, zero Quint/Scheme)
private def sampleMultiLangNativeManifestJson : String :=
  "{\"overlayAdapters\":{\".py\":{\"envPrepend\":{\"PYTHONPATH\":\"{overlay}\"}}}," ++
  "\"commandAdapters\":{\"pytest\":{\"oraclePrefixArgs\":[\"--basetemp={overlay}/.pytest\"]}}," ++
  "\"targets\":[" ++
  "{\"name\":\"py-limiter\",\"kind\":\"native-test\",\"spec\":\"proofs/Limiter.lean\"," ++
   "\"sources\":[\"src/limiter.py\"],\"implCmd\":\"/usr/bin/pytest\",\"implArgs\":[\"-q\",\"tests/test_limiter.py\"]}," ++
  "{\"name\":\"rs-ring\",\"kind\":\"native-test\",\"spec\":\"proofs/Ring.lean\"," ++
   "\"sources\":[\"src/ring.rs\"],\"implCmd\":\"cargo\",\"implArgs\":[\"test\",\"ring\"],\"oracleFile\":\"tests/ring.rs\"}]}"

#guard (parseRefuteSuiteManifestE sampleMultiLangNativeManifestJson).isOk == true
#guard ((parseRefuteSuiteManifest sampleMultiLangNativeManifestJson).map (·.kind)) ==
  [.nativeTest, .nativeTest]
#guard ((parseRefuteSuiteManifest sampleMultiLangNativeManifestJson).map RefuteSuiteEntry.oracleRelPath) ==
  ["tests/test_limiter.py", "tests/ring.rs"]
#guard commandBasename "/usr/bin/pytest" == "pytest"
#guard
  let entries := parseRefuteSuiteManifest sampleMultiLangNativeManifestJson
  match entries with
  | [pyE, rsE] =>
      let pyAd := resolveOverlayAdapterForCommand pyE.overlay pyE.overlayAdapters pyE.commandAdapters "src/limiter.py" pyE.implCmd
      let rsAd := resolveOverlayAdapterForCommand rsE.overlay rsE.overlayAdapters rsE.commandAdapters "src/ring.rs" rsE.implCmd
      pyAd.envPrepend == [("PYTHONPATH", "{overlay}")] &&
      pyAd.oraclePrefixArgs == ["--basetemp={overlay}/.pytest"] &&
      rsAd.runInOverlay == true
  | _ => false
#guard expandOverlayTemplate [("{overlay}", "/tmp/ov"), ("{source}", "a.py")] "{overlay}/{source}" == "/tmp/ov/a.py"

-- Declarative language-agnostic `attackReplays` manifest parsing, fail-closed validation, & cache probe round-trip
private def sampleAttackReplayManifestJson : String :=
  "{\"targets\":[" ++
  "{\"name\":\"py-limiter\",\"kind\":\"native-test\",\"spec\":\"proofs/Limiter.lean\"," ++
   "\"sources\":[\"src/limiter.py\"],\"implCmd\":\"pytest\",\"implArgs\":[\"-q\",\"tests/test_limiter.py\"]," ++
   "\"attackReplays\":[" ++
    "{\"name\":\"lease-spike\",\"traceFile\":\"attacks/lease-spike.json\",\"cmd\":\"python3\",\"args\":[\"scripts/replay.py\"],\"expectRejected\":true}," ++
    "{\"name\":\"safe-edge\",\"traceFile\":\"attacks/safe-edge.json\",\"expectRejected\":false}]}]}"

#guard (parseRefuteSuiteManifestE sampleAttackReplayManifestJson).isOk == true
#guard
  match parseRefuteSuiteManifest sampleAttackReplayManifestJson with
  | [e] =>
      e.attackReplays.length == 2 &&
      e.attackReplays.all AttackReplaySpec.valid &&
      (match e.attackReplays with
       | [a1, a2] =>
           a1.cmd == some "python3" && a1.expectRejected == true &&
           a2.cmd == none && a2.expectRejected == false
       | _ => false)
  | _ => false
#guard (parseRefuteSuiteManifestE "{\"targets\":[{\"name\":\"t\",\"kind\":\"native-test\",\"spec\":\"s\",\"sources\":[\"a.py\"],\"implCmd\":\"pytest\",\"implArgs\":[],\"attackReplays\":[{\"name\":\"dup\",\"traceFile\":\"a.json\"},{\"name\":\"dup\",\"traceFile\":\"b.json\"}]}]}").isOk == false
#guard (AttackReplayVerdict.passed { attackName := "a", traceParsed := true, expectRejected := true, observedRejected := true }) == true
#guard (AttackReplayVerdict.passed { attackName := "a", traceParsed := true, expectRejected := true, observedRejected := false }) == false
#guard (AttackReplayVerdict.passed { attackName := "a", traceParsed := false, expectRejected := true, observedRejected := true }) == false
#guard parseCachedProbeLine (serializeCachedProbeLine { probeId := "t:attack:a", kind := .backwardRefutation, expectedRejection := true }) ==
  some { probeId := "t:attack:a", kind := .backwardRefutation, expectedRejection := true }
#guard parseCachedProbeLine (serializeCachedProbeLine { probeId := "t:attack:b", kind := .backwardRefutation, expectedRejection := false }) ==
  some { probeId := "t:attack:b", kind := .backwardRefutation, expectedRejection := false }

-- Complementary direct `.qnt` path binding on a `native-test` target (with `main` + `adversarialGoals`)
private def sampleNativeTestWithQntPathJson : String :=
  "{\"targets\":[{\"name\":\"ledger-qnt\",\"kind\":\"native-test\"," ++
  "\"spec\":\"specs/ledger.qnt\",\"main\":\"ledger_spec\"," ++
  "\"sources\":[\"src/ledger.rs\"],\"implCmd\":\"cargo\",\"implArgs\":[\"test\",\"ledger\"]," ++
  "\"adversarialGoals\":[{\"name\":\"refute-inv\",\"mode\":\"refute\",\"predicate\":\"invAll\",\"maxSamples\":200}]}]}"

#guard (parseRefuteSuiteManifestE sampleNativeTestWithQntPathJson).isOk == true
#guard
  match parseRefuteSuiteManifest sampleNativeTestWithQntPathJson with
  | [e] =>
      e.kind == .nativeTest && e.specPath == "specs/ledger.qnt" &&
      e.mainMod == "ledger_spec" && e.adversarialGoals.length == 1
  | _ => false

-- Declarative agent-adaptive verification profiles & signal/noise triage tests
private def sampleAdaptiveProfilesJson : String :=
  "{\"defaultProfile\":\"balanced\",\"profiles\":{" ++
  "\"fast\":{\"mutantsPerFile\":1,\"blockingMutantsPerFile\":1,\"goalSampleScalePct\":50,\"includeExploratory\":false,\"noisePolicy\":\"strict\"}," ++
  "\"hunt\":{\"mutantsPerFile\":6,\"blockingMutantsPerFile\":2,\"goalSampleScalePct\":300,\"goalStepScalePct\":150,\"includeExploratory\":true,\"noisePolicy\":\"quarantine-exploratory\"}}," ++
  "\"targets\":[{\"name\":\"ledger-qnt\",\"kind\":\"native-test\"," ++
  "\"spec\":\"specs/ledger.qnt\",\"main\":\"ledger_spec\"," ++
  "\"sources\":[\"src/ledger.rs\"],\"implCmd\":\"cargo\",\"implArgs\":[\"test\",\"ledger\"]," ++
  "\"adversarialGoals\":[{\"name\":\"deep-hunt\",\"mode\":\"refute\",\"tier\":\"exploratory\",\"predicate\":\"invAll\",\"maxSamples\":200}]}]}"

#guard (parseRefuteSuiteManifestFullE sampleAdaptiveProfilesJson).isOk == true
#guard
  match parseRefuteSuiteManifestFullE sampleAdaptiveProfilesJson with
  | .ok m =>
      m.defaultProfile == "balanced" &&
      (resolveRefutationProfile m.profiles "fast").toOption.map (·.mutantsPerFile) == some 1 &&
      (resolveRefutationProfile m.profiles "hunt").toOption.map (·.noisePolicy) == some .quarantineExploratory &&
      (resolveRefutationProfile m.profiles "aggressive").isOk &&
      (resolveRefutationProfile m.profiles "nonexistent").isOk == false &&
      match m.entries with
      | [e] => match e.adversarialGoals with
               | [g] => g.tier == .exploratory
               | _ => false
      | _ => false
  | .error _ => false

-- Invalid profile (`blockingMutantsPerFile > mutantsPerFile`) fails closed
private def sampleInvalidProfileJson : String :=
  "{\"profiles\":{\"bad\":{\"mutantsPerFile\":2,\"blockingMutantsPerFile\":5}}," ++
  "\"targets\":[{\"name\":\"t\",\"kind\":\"native-test\",\"spec\":\"s.qnt\"," ++
  "\"sources\":[\"a.rs\"],\"implCmd\":\"cargo\",\"implArgs\":[\"test\"]}]}"

#guard (parseRefuteSuiteManifestFullE sampleInvalidProfileJson).isOk == false

-- Signal/noise triage soundness checks
#guard ({ tier := .blocking, passed := false } : FindingTriage).blocksGate .quarantineExploratory == true
#guard ({ tier := .exploratory, passed := false } : FindingTriage).blocksGate .quarantineExploratory == false
#guard ({ tier := .exploratory, passed := false } : FindingTriage).blocksGate .strict == true
#guard RefutationProfile.balanced.usesDefaultBalancedParams == true
#guard RefutationProfile.aggressive.usesDefaultBalancedParams == false
#guard RefutationProfile.balanced.suiteCacheTag == ""
#guard !RefutationProfile.aggressive.suiteCacheTag.isEmpty
#guard sourceMutantTier RefutationProfile.aggressive 0 == .blocking
#guard sourceMutantTier RefutationProfile.aggressive 1 == .blocking
#guard sourceMutantTier RefutationProfile.aggressive 2 == .exploratory

-- Monotonic tiered selection preserves exact 2-mutant balanced baseline as blocking prefix of 4-mutant aggressive selection
private def sampleFourCandidates : List SourceMutantSpec :=
  [ { name := "m0", sourcePath := "a.ss", original := "l0", mutant := "l0'" },
    { name := "m1", sourcePath := "a.ss", original := "l1", mutant := "l1'" },
    { name := "m2", sourcePath := "a.ss", original := "l2", mutant := "l2'" },
    { name := "m3", sourcePath := "a.ss", original := "l3", mutant := "l3'" } ]

#guard (selectTieredMutants sampleFourCandidates 4 2).map SourceMutantSpec.name == ["m0", "m3", "m1", "m2"]
#guard (selectTieredMutants sampleFourCandidates 2 2).map SourceMutantSpec.name == ["m0", "m3"]

-- Target filter selection (`--target`) preserves manifest order and fails closed on unknown targets
#guard (selectTargetsByNames id [] ["a", "b", "c"]).toOption == some ["a", "b", "c"]
#guard (selectTargetsByNames id ["c", "a"] ["a", "b", "c"]).toOption == some ["a", "c"]
#guard (selectTargetsByNames id ["a", "typo"] ["a", "b", "c"]).isOk == false

-- Optional `step` action field on `AdversarialGoalSpec`
private def sampleStepGoalJson : String :=
  "{\"targets\":[{\"name\":\"t\",\"kind\":\"native-test\",\"spec\":\"s.qnt\"," ++
  "\"sources\":[\"a.rs\"],\"implCmd\":\"cargo\",\"implArgs\":[\"test\"]," ++
  "\"adversarialGoals\":[{\"name\":\"g1\",\"predicate\":\"x > 0\",\"mode\":\"reach\",\"step\":\"stepSafe\"}]}]}"

#guard
  match parseRefuteSuiteManifestFullE sampleStepGoalJson with
  | .ok m =>
      match m.entries with
      | [e] =>
          match e.adversarialGoals with
          | [g] => g.step == some "stepSafe" && g.valid &&
              (g.canonicalString.splitOn ":step=stepSafe:").length == 2
          | _ => false
      | _ => false
  | .error _ => false

-- POO Prototype Manifest Composition (`extends`, `targetTemplates`, profile inheritance, `+` array append, `${self.<slot>}`)
private def samplePooProtoSuiteJson : String :=
  "{\"defaultProfile\":\"hunt-proto\"," ++
  "\"profiles\":{\"hunt-proto\":{\"extends\":\"aggressive\",\"mutantsPerFile\":5}}," ++
  "\"targetTemplates\":{" ++
  "\"base-native\":{\"kind\":\"native-test\",\"implCmd\":\"cargo\"," ++
  "\"adversarialGoals\":[{\"name\":\"base-inv\",\"predicate\":\"invSafe\",\"mode\":\"refute\"}]}," ++
  "\"rust-crate\":{\"extends\":\"base-native\",\"implArgs\":[\"test\",\"--package\",\"${self.name}\"]}}," ++
  "\"targets\":[{\"name\":\"ledger-core\",\"extends\":\"rust-crate\"," ++
  "\"spec\":\"specs/${self.name}.qnt\",\"sources\":[\"src/ledger.rs\"]," ++
  "\"adversarialGoals+\":[{\"name\":\"corner\",\"predicate\":\"x > 0\",\"mode\":\"reach\"}]}]}"

#guard
  match parseRefuteSuiteManifestProtoE samplePooProtoSuiteJson with
  | .ok m =>
      m.defaultProfile == "hunt-proto" &&
      (resolveRefutationProfile m.profiles "hunt-proto").toOption.map (fun p => (p.mutantsPerFile, p.noisePolicy)) ==
        some (5, .quarantineExploratory) &&
      match m.entries with
      | [e] =>
          e.name == "ledger-core" &&
          e.kind == .nativeTest &&
          e.specPath == "specs/ledger-core.qnt" &&
          e.implCmd == "cargo" &&
          e.implArgs == ["test", "--package", "ledger-core"] &&
          e.adversarialGoals.map AdversarialGoalSpec.name == ["base-inv", "corner"]
      | _ => false
  | .error _ => false

-- Cyclic `extends` in `targetTemplates` fails closed
private def sampleCyclicProtoJson : String :=
  "{\"targetTemplates\":{\"a\":{\"extends\":\"b\"},\"b\":{\"extends\":\"a\"}}," ++
  "\"targets\":[{\"name\":\"t\",\"extends\":\"a\",\"spec\":\"s.qnt\",\"sources\":[\"a.rs\"],\"implCmd\":\"cargo\",\"implArgs\":[]}]}"

#guard (parseRefuteSuiteManifestProtoE sampleCyclicProtoJson).isOk == false

-- Unknown template in target `extends` fails closed
private def sampleUnknownTplJson : String :=
  "{\"targetTemplates\":{}," ++
  "\"targets\":[{\"name\":\"t\",\"extends\":\"missing-tpl\",\"spec\":\"s.qnt\",\"sources\":[\"a.rs\"],\"implCmd\":\"cargo\",\"implArgs\":[]}]}"

#guard (parseRefuteSuiteManifestProtoE sampleUnknownTplJson).isOk == false

-- `--inspect-suite` materializes profiles, budgets, domains, and filtered targets cleanly,
-- and fails closed on unknown profile, unknown target filter, or unknown domain filter.
#guard
  match parseRefuteSuiteManifestProtoE samplePooProtoSuiteJson with
  | .ok m =>
      match inspectRefuteSuiteJsonE m (some "hunt-proto") ["ledger-core"] ["safety"] with
      | .ok j =>
          (j.getObjVal? "selectedTargets" |>.toOption) == some (Lean.Json.num 1) &&
          (j.getObjVal? "filtered" |>.toOption) == some (Lean.Json.bool true) &&
          (inspectRefuteSuiteJsonE m (some "no-such-profile") []).isOk == false &&
          (inspectRefuteSuiteJsonE m none ["no-such-target"]).isOk == false &&
          (inspectRefuteSuiteJsonE m none [] ["no-such-domain"]).isOk == false
      | .error _ => false
  | .error _ => false

-- Algorithmic, optimization, and theoretical counterexample synthesis (`AlgorithmicRefutation`):
-- 1. Optimization refinement refutation disproves a buggy fast-path that overflows/rounds wrong.
#guard
  let spec := fun (n : Nat) => n * 2 + 1
  let buggyOpt := fun (n : Nat) => if n == 7 then n * 2 else n * 2 + 1
  refuteOptimization [0, 1, 5, 7, 10] spec buggyOpt (fun _ a b => a == b) == some 7

-- 2. Cost domination refutation disproves an optimization that regresses cost below its knee.
#guard
  let optCost := fun (kOps : Nat) => 1000 + 2 * kOps
  let baseCost := fun (kOps : Nat) => 100 + 10 * kOps
  refuteCostDomination [10, 50, 200] (fun k => k > 0) optCost baseCost == some 10

-- 3. Algebraic non-commutativity refutation & universal JSON schema detection.
#guard
  let affineCompose := fun (a b : Int × Int) => (b.1 * a.1, b.1 * a.2 + b.2)
  let pair? := refuteCommutativity [((2, 1), (3, 5))] affineCompose
  let w := exportAlgebraicCounterexample "affine-commutativity"
    (affineCompose (2, 1) (3, 5)) (affineCompose (3, 5) (2, 1))
    (Lean.Json.mkObj [("x", Lean.Json.str "(2,1)"), ("y", Lean.Json.str "(3,5)")])
    (fun p => Lean.Json.mkObj [("a", Lean.Json.num p.1), ("b", Lean.Json.num p.2)])
  pair? == some ((2, 1), (3, 5)) &&
  detectWitnessProbeKind w.toJson == .algebraicLaw &&
  (CounterexampleWitness.fromJson? w.toJson).isSome

-- 4. Probe attestation roundtrip for algorithmic/optimization/theoretical probe kinds.
#guard parseCachedProbeLine (serializeCachedProbeLine { probeId := "t:opt:1", kind := .optimizationRefinement, expectedRejection := true }) ==
  some { probeId := "t:opt:1", kind := .optimizationRefinement, expectedRejection := true }
#guard parseCachedProbeLine (serializeCachedProbeLine { probeId := "t:opt:2", kind := .optimizationRefinement, expectedRejection := false }) ==
  some { probeId := "t:opt:2", kind := .optimizationRefinement, expectedRejection := false }
#guard parseCachedProbeLine (serializeCachedProbeLine { probeId := "t:alg:1", kind := .algebraicLaw, expectedRejection := true }) ==
  some { probeId := "t:alg:1", kind := .algebraicLaw, expectedRejection := true }
#guard parseCachedProbeLine (serializeCachedProbeLine { probeId := "t:bnd:1", kind := .theoreticalBound, expectedRejection := true }) ==
  some { probeId := "t:bnd:1", kind := .theoreticalBound, expectedRejection := true }

-- Axiom cleanliness checks across all top-level `LeanPoo.Verification` theorems.
#print axioms LeanPoo.Verification.CounterexampleKind.fromTag_tag
#print axioms LeanPoo.Verification.detectWitnessProbeKindTag_counterexample
#print axioms LeanPoo.Verification.searchCounterexample_mem
#print axioms LeanPoo.Verification.searchCounterexample_refutes
#print axioms LeanPoo.Verification.searchCounterexample_none_complete
#print axioms LeanPoo.Verification.refuteOptimization_disproves
#print axioms LeanPoo.Verification.refuteCostDomination_witness
#print axioms LeanPoo.Verification.refuteCostDomination_disproves
#print axioms LeanPoo.Verification.refuteMonotonicity_disproves
#print axioms LeanPoo.Verification.refuteBinaryLaw_disproves
#print axioms LeanPoo.Verification.refuteCommutativity_disproves
#print axioms LeanPoo.Verification.refuteAssociativity_disproves
#print axioms LeanPoo.Verification.quintAlgorithmicLink_valid_implies_replay_valid
#print axioms LeanPoo.Verification.selectTargetsByDomains_empty
#print axioms LeanPoo.Verification.selectTargetsByDomains_rejects_unknown
#print axioms LeanPoo.Verification.selectTargetsByDomains_subset
#print axioms LeanPoo.Verification.inspectRefuteSuiteJsonE_rejects_unknown_profile
#print axioms LeanPoo.Verification.inspectRefuteSuiteJsonE_rejects_unknown_target
#print axioms LeanPoo.Verification.inspectRefuteSuiteJsonE_rejects_unknown_domain
#print axioms LeanPoo.Verification.jsonPatchProto_compose_assoc
#print axioms LeanPoo.Verification.composeJsonLayers_nil
#print axioms LeanPoo.Verification.resolveNamedProtoE_rejects_cycle
#print axioms LeanPoo.Verification.resolveNamedProtoE_rejects_unknown
#print axioms LeanPoo.Verification.expandTargetProtoE_rejects_unknown_template
#print axioms LeanPoo.Verification.selectTargetsByNames_empty
#print axioms LeanPoo.Verification.selectTargetsByNames_rejects_unknown
#print axioms LeanPoo.Verification.selectTargetsByNames_subset
#print axioms LeanPoo.Verification.adversarialGoal_valid_rejects_empty_step
#print axioms LeanPoo.Verification.selectTieredMutants_subset
#print axioms LeanPoo.Verification.selectTieredMutants_blocking_prefix_eq
#print axioms LeanPoo.Verification.blocking_failure_always_blocks_gate
#print axioms LeanPoo.Verification.quarantine_isolates_exploratory_failure
#print axioms LeanPoo.Verification.strict_blocks_exploratory_failure
#print axioms LeanPoo.Verification.passed_finding_never_blocks
#print axioms LeanPoo.Verification.scaleBudget_pos
#print axioms LeanPoo.Verification.scaleBudget_100
#print axioms LeanPoo.Verification.refutationProfile_valid_rejects_blocking_gt_total
#print axioms LeanPoo.Verification.resolveRefutationProfile_builtin_balanced
#print axioms LeanPoo.Verification.profileCacheIdentity_distinguishes_mutants
#print axioms LeanPoo.Verification.profileCacheIdentity_distinguishes_noisePolicy
#print axioms LeanPoo.Verification.verificationVerdict_rejects_finding
#print axioms LeanPoo.Verification.verificationVerdict_rejects_failure
#print axioms LeanPoo.Verification.verificationVerdict_rejects_surviving_mutant
#print axioms LeanPoo.Verification.verificationCampaign_rejects_empty
#print axioms LeanPoo.Verification.verificationCampaign_sound_rejects_any_failure
#print axioms LeanPoo.Verification.discoverUniqueSourceMutants_all_unique
#print axioms LeanPoo.Verification.selectSpreadMutants_subset
#print axioms LeanPoo.Verification.sourceMutationCampaign_sound_rejects_survivor
#print axioms LeanPoo.Verification.sourceMutationCache_invalidated_by_source_change
#print axioms LeanPoo.Verification.sourceMutationCache_invalidated_by_oracle_change
#print axioms LeanPoo.Verification.extractPackageImports_all_nonempty
#print axioms LeanPoo.Verification.buildProductionOracleGraph_no_empty_oracles
#print axioms LeanPoo.Verification.compiledArtifactPath_nonempty
#print axioms LeanPoo.Verification.validateRefuteSuiteEntry_rejects_identity_fault
#print axioms LeanPoo.Verification.validateRefuteSuiteEntry_rejects_empty_sources
#print axioms LeanPoo.Verification.validateRefuteSuiteEntry_rejects_invalid_goal
#print axioms LeanPoo.Verification.validateRefuteSuiteEntry_rejects_invalid_attack_replay
#print axioms LeanPoo.Verification.validateRefuteSuiteEntry_nativeTest_admits_without_quint
#print axioms LeanPoo.Verification.resolveOverlayAdapterForCommand_default_runs_in_overlay
#print axioms LeanPoo.Verification.resolveOverlayAdapter_default_runs_in_overlay
#print axioms LeanPoo.Verification.OverlayAdapter.merge_preserves_runInOverlay_left
#print axioms LeanPoo.Verification.resolveOverlayAdapterForCommand_uses_command_override
#print axioms LeanPoo.Verification.attackReplayVerdict_rejects_unparsed
#print axioms LeanPoo.Verification.attackReplayVerdict_rejects_mismatch
#print axioms LeanPoo.Verification.attackReplayVerdict_rejects_guard_trip
#print axioms LeanPoo.Verification.adversarialGoal_reach_rejects_unreachable
#print axioms LeanPoo.Verification.adversarialGoal_reach_rejects_impl_divergence
#print axioms LeanPoo.Verification.adversarialGoal_refute_rejects_counterexample
#print axioms LeanPoo.Verification.forwardPredecessors_sound
#print axioms LeanPoo.Verification.backwardSearch_sound
#print axioms LeanPoo.Verification.backwardSearch_refutes_invariant
#print axioms LeanPoo.Verification.backwardSearch_depth_zero_finds_init_bad
#print axioms LeanPoo.Verification.backwardSearch_budgetExceeded_fails_closed
#print axioms LeanPoo.Verification.computeDomainRollup_nil
#print axioms LeanPoo.Verification.RefutationProfile.joinDeep_ge_left_mutants
#print axioms LeanPoo.Verification.RefutationProfile.joinDeep_ge_right_mutants
#print axioms LeanPoo.Verification.RefutationProfile.joinDeep_ge_left_blocking
#print axioms LeanPoo.Verification.resolveTargetEffectiveProfile_cli_overrides
#print axioms LeanPoo.Verification.resolveTargetEffectiveProfile_target_overrides_domain
#print axioms LeanPoo.Verification.resolveTargetEffectiveProfile_falls_back_to_default
#print axioms LeanPoo.Verification.applyTargetOverridesE_rejects_unknown
#print axioms LeanPoo.Verification.premiseRuleResult_rejects_zero_files
#print axioms LeanPoo.Verification.premiseRuleResult_rejects_violation
#print axioms LeanPoo.Verification.forbidPatternLines_rejects_hit
#print axioms LeanPoo.Verification.closedRegistryLines_rejects_unclassified
#print axioms LeanPoo.Verification.requireAllTokens_rejects_missing
#print axioms LeanPoo.Verification.forbidSequenceAfter_rejects_window_hit
#print axioms LeanPoo.Verification.premiseSuite_blocking_rejects_any_violation
#print axioms LeanPoo.Verification.premiseSuite_verdict_rejects_blocking_failure
#print axioms LeanPoo.Verification.selectPremiseRulesE_rejects_unknown_name
#print axioms LeanPoo.Verification.jsonCheckedMergeE_rejects_sealed_override
#print axioms LeanPoo.Verification.jsonCheckedMergeE_rejects_appendOnly_replace
#print axioms LeanPoo.Verification.linearizeProtoOrderE_rejects_cycle
#print axioms LeanPoo.Verification.linearizeProtoOrderE_rejects_unknown

#guard LeanPoo.Verification.computeDomainRollup
  [("t1", ["safety", "algebraic-law"]), ("t2", ["safety"])]
  [{ target := "t1", kind := "source-mutant", probeId := "p1", detail := "d1" }] ==
  [ { domain := "safety", targets := 2, exploratoryFindings := 1 },
    { domain := "algebraic-law", targets := 1, exploratoryFindings := 1 } ]

private def sampleAdaptiveOverlayJson : String :=
  "{\"defaultProfile\":\"balanced\"," ++
  "\"profiles\":{\"agent-hunt\":{\"extends\":\"aggressive\",\"mutantsPerFile\":6}}," ++
  "\"domainProfiles\":{\"optimization-refinement\":\"aggressive\",\"theoretical-bound\":{\"extends\":\"balanced\",\"mutantsPerFile\":5,\"includeExploratory\":true,\"noisePolicy\":\"quarantine-exploratory\"}}," ++
  "\"targetTemplates\":{\"native-py\":{\"kind\":\"native-test\",\"implCmd\":\"pytest\",\"implArgs\":[\"t/${self.name}.py\"]}}," ++
  "\"targetOverrides\":{\"opt-core\":{\"profile\":{\"extends\":\"agent-hunt\",\"mutantsPerFile\":8}}}," ++
  "\"select\":{\"domains\":[\"optimization-refinement\",\"theoretical-bound\"]}," ++
  "\"targets\":[" ++
    "{\"name\":\"opt-core\",\"extends\":\"native-py\",\"spec\":\"s1.qnt\",\"sources\":[\"src/opt.py\"],\"domains\":[\"safety\",\"optimization-refinement\"]}," ++
    "{\"name\":\"bound-core\",\"extends\":\"native-py\",\"spec\":\"s2.qnt\",\"sources\":[\"src/bound.py\"],\"domains\":[\"safety\",\"optimization-refinement\",\"theoretical-bound\"]}," ++
    "{\"name\":\"cold-core\",\"extends\":\"native-py\",\"spec\":\"s3.qnt\",\"sources\":[\"src/cold.py\"],\"domains\":[\"safety\"],\"profile\":\"conservative\"}" ++
  "]}"

#guard
  match parseRefuteSuiteManifestProtoE sampleAdaptiveOverlayJson with
  | .ok m =>
      let defP := RefutationProfile.balanced
      let effOpt := m.entries.find? (·.name == "opt-core") |>.map fun e =>
        resolveTargetEffectiveProfile defP m.domainProfiles e.domains e.profile? none
      let effBound := m.entries.find? (·.name == "bound-core") |>.map fun e =>
        resolveTargetEffectiveProfile defP m.domainProfiles e.domains e.profile? none
      let effCold := m.entries.find? (·.name == "cold-core") |>.map fun e =>
        resolveTargetEffectiveProfile defP m.domainProfiles e.domains e.profile? none
      (effOpt.map RefutationProfile.mutantsPerFile == some 8) &&
      (effOpt.map RefutationProfile.name == some "agent-hunt+custom") &&
      (effBound.map RefutationProfile.mutantsPerFile == some 5) &&
      (effBound.map RefutationProfile.noisePolicy == some .quarantineExploratory) &&
      (effCold.map RefutationProfile.name == some "conservative") &&
      (effCold.map RefutationProfile.mutantsPerFile == some 1) &&
      (match inspectRefuteSuiteJsonE m none [] [] with
       | .ok j => ((j.getObjValAs? Nat "selectedTargets").toOption == some 2) &&
                  ((j.getObjValAs? Bool "filtered").toOption == some true)
       | .error _ => false)
  | .error _ => false

#guard
  (parseRefuteSuiteManifestProtoE
    "{\"targetOverrides\":{\"ghost-target\":{\"profile\":\"aggressive\"}},\"targets\":[{\"name\":\"real\",\"kind\":\"native-test\",\"spec\":\"s.qnt\",\"sources\":[\"a.py\"],\"implCmd\":\"pytest\",\"implArgs\":[]}]}").isOk == false

/-! ## Whole-Codebase Refinement Premise Engine (`RefinementPremises`) -/

private def samplePremiseManifestJson : String :=
  "{" ++
  "\"ruleTemplates\":{" ++
    "\"c-base\":{\"roots\":[\"lib\"],\"suffixes\":[\".c\",\".inc\"],\"commentPrefixes\":[\"//\",\"/*\",\"*\"]}," ++
    "\"scm-base\":{\"roots\":[\"lib\"],\"suffixes\":[\".scm\"],\"commentPrefixes\":[\";\"]}" ++
  "}," ++
  "\"premiseRules\":[" ++
    "{\"name\":\"p1-no-raw-close\",\"domain\":\"io\",\"extends\":\"c-base\"," ++
     "\"kind\":\"forbidPattern\",\"pattern\":\"close (\",\"allowlist\":[\"lib/posix.inc\"]}," ++
    "{\"name\":\"p2-closed-globals\",\"domain\":\"smp\",\"extends\":\"scm-base\"," ++
     "\"kind\":\"closedRegistry\",\"extractPrefix\":\"(set! ##\",\"stopChars\":\"() \\t\"," ++
     "\"registry\":{\"known-global\":\"mutex-guarded\"}}," ++
    "{\"name\":\"p3-kqueue-symmetry\",\"domain\":\"io\",\"extends\":\"c-base\"," ++
     "\"kind\":\"requireAllTokens\",\"startMarker\":\"#ifdef USE_kqueue\",\"endMarker\":\"#endif\"," ++
     "\"requiredTokens\":[\"___fd_op_lock\",\"dev_gen\"]}," ++
    "{\"name\":\"p4-no-post-unlock-read\",\"domain\":\"smp\",\"extends\":\"scm-base\"," ++
     "\"kind\":\"forbidSequenceAfter\",\"trigger\":\"mutex-unlock!\",\"resetTrigger\":\"mutex-lock!\"," ++
     "\"forbiddenTokens\":[\"port-rtimeout\"],\"windowLines\":4}" ++
  "]}"

#guard
  match parsePremiseManifestProtoE samplePremiseManifestJson with
  | .ok m =>
      let cleanFiles : List (String × String) :=
        [ ("lib/posix.inc", "int safe() { return close (fd); }\n#ifdef USE_kqueue\n___fd_op_lock(); dev_gen;\n#endif\n")
        , ("lib/other.c", "// close (fd) in comment is ignored\nint ok() { return safe_close(fd); }\n#ifdef USE_kqueue\n___fd_op_lock(); dev_gen;\n#endif\n")
        , ("lib/io.scm", "; (set! ##ignored 1)\n(set! ##known-global 1)\n(let ((t (port-rtimeout p)))\n  (mutex-unlock! p)\n  (wait-io! t)\n  (mutex-lock! p)\n  (port-rtimeout p))\n")
        ]
      let rep : PremiseSuiteReport := { results := m.rules.map fun r => evalPremiseRuleOnFiles r cleanFiles }
      let v := VerificationFeature.toVerdict rep
      (m.rules.length == 4) && rep.blockingPassed && rep.allPassed && v.soundPassed &&
      ((rep.toProbeObservations "dig-clean").all fun o => o.executed && !o.observedRejected)
  | .error _ => false

#guard
  match parsePremiseManifestProtoE samplePremiseManifestJson with
  | .ok m =>
      match m.rules with
      | [r1, r2, r3, r4] =>
          -- Negative mutants: each of the 4 rules must independently fail closed!
          let m1 := evalPremiseRuleOnFiles r1 [("lib/bad.c", "void f() { close (fd); }\n")]
          let m2 := evalPremiseRuleOnFiles r2 [("lib/bad.scm", "(set! ##rogue-global 42)\n")]
          let m3 := evalPremiseRuleOnFiles r3 [("lib/bad.c", "#ifdef USE_kqueue\n___fd_op_lock();\n#endif\n")]
          let m4 := evalPremiseRuleOnFiles r4 [("lib/bad.scm", "(mutex-unlock! p)\n(port-rtimeout p)\n(mutex-lock! p)\n")]
          let vac := evalPremiseRuleOnFiles r1 [("lib/unrelated.py", "pass\n")]
          let badRep : PremiseSuiteReport := { results := [m1, m2, m3, m4] }
          (!m1.passed) && (!m2.passed) && (!m3.passed) && (!m4.passed) && (!vac.passed) &&
          (!badRep.blockingPassed) && (!(VerificationFeature.toVerdict badRep).soundPassed)
      | _ => false
  | .error _ => false

-- Declarative POO overlay test: `ruleOverrides` (`allowlist+`, `windowLines`), `select`, `strictAdvisory`
#guard
  match parsePremiseManifestProtoE
    ("{" ++
     "\"select\":{\"domains\":[\"io\"]}," ++
     "\"strictAdvisory\":true," ++
     "\"ruleOverrides\":{\"p1-no-raw-close\":{\"allowlist+\":[\"lib/extra.inc\"]}}," ++
     "\"premiseRules\":[" ++
       "{\"name\":\"p1-no-raw-close\",\"domain\":\"io\",\"roots\":[\"lib\"],\"kind\":\"forbidPattern\",\"pattern\":\"close (\",\"allowlist\":[\"lib/posix.inc\"]}," ++
       "{\"name\":\"p2-other\",\"domain\":\"smp\",\"roots\":[\"lib\"],\"kind\":\"forbidPattern\",\"pattern\":\"bad\"}" ++
     "]}") with
  | .ok m =>
      match selectPremiseRulesE m.select.rules m.select.domains m.rules with
      | .ok [r] =>
          let okExtra := evalPremiseRuleOnFiles r [("lib/extra.inc", "close (fd);\n")]
          m.strictAdvisory && (r.name == "p1-no-raw-close") && okExtra.passed
      | _ => false
  | .error _ => false

-- Fail-closed on unknown `ruleOverrides` target name
#guard
  (parsePremiseManifestProtoE
    "{\"ruleOverrides\":{\"ghost\":{\"tier\":\"advisory\"}},\"premiseRules\":[{\"name\":\"r1\",\"roots\":[\"lib\"],\"kind\":\"forbidPattern\",\"pattern\":\"x\"}]}").isOk == false

#guard
  match parsePremiseManifestProtoE samplePremiseManifestJson with
  | .ok m =>
      (selectPremiseRulesE ["ghost-rule"] [] m.rules).isOk == false &&
      (selectPremiseRulesE [] ["ghost-domain"] m.rules).isOk == false &&
      match selectPremiseRulesE [] ["io"] m.rules with
      | .ok sel => sel.length == 2
      | .error _ => false
  | .error _ => false

#guard (parsePremiseManifestProtoE "{\"premiseRules\":[]}").isOk == false
#guard (parsePremiseManifestProtoE "{\"premiseRules\":[{\"name\":\"a\",\"roots\":[\"x\"],\"kind\":\"forbidPattern\",\"pattern\":\"p\"},{\"name\":\"a\",\"roots\":[\"x\"],\"kind\":\"forbidPattern\",\"pattern\":\"q\"}]}").isOk == false

/-! ## POO Prototype JSON Engine (`JsonProto`): C3 Diamond, `super`, `$variants`, `$sealed`, `$appendOnly` -/

-- Diamond dedup + `${super.<path>}` + nested `${self.a.b}` + `$variants` + `$appendOnly` extension
#guard
  match parsePremiseManifestProtoE
    ("{" ++
     "\"ruleTemplates\":{" ++
       "\"base\":{\"roots\":[\"lib\"],\"requiredTokens\":[\"lock\"],\"$sealed\":[\"tier\"],\"$appendOnly\":[\"requiredTokens\"],\"tier\":\"blocking\"}," ++
       "\"mixA\":{\"extends\":\"base\",\"requiredTokens+\":[\"genA\"]}," ++
       "\"mixB\":{\"extends\":\"base\",\"requiredTokens+\":[\"genB\"]}," ++
       "\"diamond\":{\"extends\":[\"mixA\",\"mixB\"],\"meta\":{\"pfx\":\"USE_\"}}" ++
     "}," ++
     "\"premiseRules\":[{" ++
       "\"extends\":\"diamond\"," ++
       "\"name\":\"p-${self.backend}\"," ++
       "\"kind\":\"requireAllTokens\"," ++
       "\"startMarker\":\"#ifdef ${self.meta.pfx}${self.backend}\"," ++
       "\"requiredTokens+\":[\"${self.delOp}\"]," ++
       "\"$variants\":[" ++
         "{\"backend\":\"kqueue\",\"delOp\":\"EV_DELETE\"}," ++
         "{\"backend\":\"epoll\",\"delOp\":\"EPOLL_CTL_DEL\"}" ++
       "]" ++
     "}]}") with
  | .ok m =>
      match m.rules with
      | [r1, r2] =>
          (r1.name == "p-kqueue") && (r2.name == "p-epoll") &&
          -- Diamond deduplication: "lock" appears ONCE, not twice!
          (r1.kind == .requireAllTokens "#ifdef USE_kqueue" "" ["lock", "genA", "genB", "EV_DELETE"]) &&
          (r2.kind == .requireAllTokens "#ifdef USE_epoll" "" ["lock", "genA", "genB", "EPOLL_CTL_DEL"])
      | _ => false
  | .error _ => false

-- `${super.<path>}` delegation in child prototype
#guard
  match parsePremiseManifestProtoE
    ("{" ++
     "\"ruleTemplates\":{\"base\":{\"roots\":[\"lib\"],\"pattern\":\"close\",\"kind\":\"forbidPattern\"}}," ++
     "\"premiseRules\":[{\"name\":\"r\",\"extends\":\"base\",\"pattern\":\" ${super.pattern} (\"}]}") with
  | .ok m =>
      match m.rules with
      | [r] => r.kind == .forbidPattern " close (" [] []
      | _ => false
  | .error _ => false

-- Fail-closed: child/overlay attempting to overwrite `$sealed` slot `"tier"` is REJECTED
#guard
  (parsePremiseManifestProtoE
    ("{" ++
     "\"ruleTemplates\":{\"locked\":{\"roots\":[\"lib\"],\"tier\":\"blocking\",\"$sealed\":[\"tier\"]}}," ++
     "\"ruleOverrides\":{\"r\":{\"tier\":\"advisory\"}}," ++
     "\"premiseRules\":[{\"name\":\"r\",\"extends\":\"locked\",\"kind\":\"forbidPattern\",\"pattern\":\"x\"}]}")).isOk == false

-- Fail-closed: overlay attempting destructive replace of `$appendOnly` slot `"requiredTokens"` is REJECTED
#guard
  (parsePremiseManifestProtoE
    ("{" ++
     "\"ruleTemplates\":{\"mono\":{\"roots\":[\"lib\"],\"$appendOnly\":[\"requiredTokens\"],\"requiredTokens\":[\"lock\"]}}," ++
     "\"ruleOverrides\":{\"r\":{\"requiredTokens\":[]}}," ++
     "\"premiseRules\":[{\"name\":\"r\",\"extends\":\"mono\",\"kind\":\"requireAllTokens\"}]}")).isOk == false

end Tests.Verification
