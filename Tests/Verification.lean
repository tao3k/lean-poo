import LeanPoo.Verification.Feature
import LeanPoo.Verification.Manifest
import LeanPoo.Verification.SourceMutation
import LeanPoo.Verification.Discovery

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

-- Axiom cleanliness checks across all top-level `LeanPoo.Verification` theorems.
#print axioms LeanPoo.Verification.verificationVerdict_rejects_finding
#print axioms LeanPoo.Verification.verificationVerdict_rejects_failure
#print axioms LeanPoo.Verification.verificationVerdict_rejects_surviving_mutant
#print axioms LeanPoo.Verification.verificationCampaign_rejects_empty
#print axioms LeanPoo.Verification.verificationCampaign_sound_rejects_any_failure
#print axioms LeanPoo.Verification.discoverUniqueSourceMutants_all_unique
#print axioms LeanPoo.Verification.sourceMutationCampaign_sound_rejects_survivor
#print axioms LeanPoo.Verification.sourceMutationCache_invalidated_by_source_change
#print axioms LeanPoo.Verification.sourceMutationCache_invalidated_by_oracle_change
#print axioms LeanPoo.Verification.extractPackageImports_all_nonempty
#print axioms LeanPoo.Verification.buildProductionOracleGraph_no_empty_oracles
#print axioms LeanPoo.Verification.compiledArtifactPath_nonempty
#print axioms LeanPoo.Verification.validateRefuteSuiteEntry_rejects_identity_fault
#print axioms LeanPoo.Verification.validateRefuteSuiteEntry_rejects_empty_sources

end Tests.Verification
