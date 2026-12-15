import LeanPoo.Verification.JsonProto
import LeanPoo.Verification.ManifestProto
import LeanPoo.Verification.RefinementPremises

/-!
  Kernel-checked Red-Team / Blue-Team tests for the POO Prototype JSON Engine
  (`LeanPoo.Verification.JsonProto`) and Unified Suite + Premise Contract:
  - Structured value splicing (`$ref`: arrays/objects from `self`/`super`)
  - Prototype broadcast onto array elements (`$each`)
  - Monotonic numeric floors (`$min`, fail-closed on violation, monotonic `max`)
  - Structural slot contracts (`$required`, fail-closed on missing/empty)
  - Unified `RefuteSuiteManifest` carrying BOTH `targets` AND `premiseRules`
    with sealed `"requirePremises": true` fail-closed enforcement
  - Axiom hygiene (`0 sorryAx`, `0 native_decide`).
-/

namespace Tests.JsonProtoAndPremises

open LeanPoo.Verification

-- 1. `$each` array prototype broadcast + `$min` + `$sealed` + `$ref` structured splice
private def sampleUnifiedSuiteJson : String :=
  "{" ++
  "\"requirePremises\":true," ++
  "\"premiseRoot\":\".data/worktrees/gambit\"," ++
  "\"$sealed\":[\"requirePremises\",\"premiseRoot\"]," ++
  "\"targetTemplates\":{" ++
    "\"base\":{" ++
      "\"kind\":\"native-test\"," ++
      "\"implCmd\":\"/bin/sh\"," ++
      "\"implArgs\":[\"-c\",\"true\"]," ++
      "\"sharedSources\":[\"lib/a.c\",\"lib/b.c\"]," ++
      "\"$required\":[\"name\",\"spec\",\"sources\"]," ++
      "\"$each\":{" ++
        "\"adversarialGoals\":{" ++
          "\"step\":\"step\"," ++
          "\"maxSamples\":600," ++
          "\"maxSteps\":20," ++
          "\"tier\":\"blocking\"," ++
          "\"$sealed\":[\"tier\"]," ++
          "\"$min\":{\"maxSamples\":200}" ++
        "}" ++
      "}" ++
    "}" ++
  "}," ++
  "\"ruleTemplates\":{" ++
    "\"c-blocking\":{\"tier\":\"blocking\",\"$sealed\":[\"tier\"],\"roots\":[\"lib\"],\"$appendOnly\":[\"requiredTokens\"]}" ++
  "}," ++
  "\"targets\":[{" ++
    "\"name\":\"t-each\"," ++
    "\"extends\":\"base\"," ++
    "\"spec\":\"s.qnt\"," ++
    "\"sources\":{\"$ref\":\"self.sharedSources\"}," ++
    "\"adversarialGoals\":[" ++
      "{\"name\":\"g1\",\"predicate\":\"invAll\",\"mode\":\"refute\"}," ++
      "{\"name\":\"g2\",\"predicate\":\"reached\",\"mode\":\"reach\",\"maxSamples\":800}" ++
    "]" ++
  "}]," ++
  "\"premiseRules\":[{" ++
    "\"extends\":\"c-blocking\"," ++
    "\"name\":\"p-${self.be}\"," ++
    "\"kind\":\"requireAllTokens\"," ++
    "\"requiredTokens\":[\"lock\"]," ++
    "\"requiredTokens+\":[\"${self.op}\"]," ++
    "\"$variants\":[{\"be\":\"kqueue\",\"op\":\"EV_DELETE\"},{\"be\":\"epoll\",\"op\":\"EPOLL_CTL_DEL\"}]" ++
  "}]" ++
  "}"

#guard
  match parseRefuteSuiteManifestProtoE sampleUnifiedSuiteJson with
  | .ok m =>
      let goalsOk :=
        match m.entries with
        | [e] =>
            (e.sourceFiles == ["lib/a.c", "lib/b.c"]) &&
            match e.adversarialGoals with
            | [g1, g2] =>
                (g1.step == some "step") && (g1.maxSamples == 600) && (g1.tier == .blocking) &&
                (g2.step == some "step") && (g2.maxSamples == 800) && (g2.tier == .blocking)
            | _ => false
        | _ => false
      let premisesOk :=
        m.requirePremises &&
        (m.premiseRoot? == some ".data/worktrees/gambit") &&
        (m.premiseRules.length == 2) &&
        ((m.premiseRules.map PremiseRuleSpec.name) == ["p-kqueue", "p-epoll"])
      let inspectOk :=
        match inspectRefuteSuiteJsonE m none [] [] with
        | .ok j =>
            ((j.getObjValAs? Bool "requirePremises").toOption == some true) &&
            ((j.getObjValAs? Nat "premiseRulesCount").toOption == some 2)
        | .error _ => false
      goalsOk && premisesOk && inspectOk
  | .error _ => false

-- 2. Red-team: `$min` floor violation inside `$each` element MUST fail closed!
#guard
  (parseRefuteSuiteManifestProtoE
    ("{" ++
     "\"targetTemplates\":{\"base\":{\"kind\":\"native-test\",\"implCmd\":\"/bin/sh\",\"implArgs\":[\"-c\",\"true\"]," ++
       "\"$each\":{\"adversarialGoals\":{\"step\":\"step\",\"maxSamples\":600,\"tier\":\"blocking\",\"$min\":{\"maxSamples\":200}}}}}," ++
     "\"targets\":[{\"name\":\"bad-min\",\"extends\":\"base\",\"spec\":\"s.qnt\",\"sources\":[\"a.c\"]," ++
       "\"adversarialGoals\":[{\"name\":\"g\",\"predicate\":\"inv\",\"mode\":\"refute\",\"maxSamples\":50}]}]" ++
     "}")).isOk == false

-- 3. Red-team: `$sealed` tier downgrade inside `$each` element MUST fail closed!
#guard
  (parseRefuteSuiteManifestProtoE
    ("{" ++
     "\"targetTemplates\":{\"base\":{\"kind\":\"native-test\",\"implCmd\":\"/bin/sh\",\"implArgs\":[\"-c\",\"true\"]," ++
       "\"$each\":{\"adversarialGoals\":{\"step\":\"step\",\"maxSamples\":600,\"tier\":\"blocking\",\"$sealed\":[\"tier\"]}}}}," ++
     "\"targets\":[{\"name\":\"bad-seal\",\"extends\":\"base\",\"spec\":\"s.qnt\",\"sources\":[\"a.c\"]," ++
       "\"adversarialGoals\":[{\"name\":\"g\",\"predicate\":\"inv\",\"mode\":\"refute\",\"tier\":\"exploratory\"}]}]" ++
     "}")).isOk == false

-- 4. Red-team: missing `$required` slot MUST fail closed!
#guard
  (parseRefuteSuiteManifestProtoE
    ("{" ++
     "\"targetTemplates\":{\"base\":{\"kind\":\"native-test\",\"implCmd\":\"/bin/sh\",\"implArgs\":[\"-c\",\"true\"],\"$required\":[\"oracleFile\"]}}," ++
     "\"targets\":[{\"name\":\"missing-req\",\"extends\":\"base\",\"spec\":\"s.qnt\",\"sources\":[\"a.c\"]}]" ++
     "}")).isOk == false

-- 5. Red-team: `requirePremises: true` with empty `premiseRules` MUST fail closed!
#guard
  (parseRefuteSuiteManifestProtoE
    "{\"requirePremises\":true,\"targets\":[{\"name\":\"t\",\"kind\":\"native-test\",\"spec\":\"s.qnt\",\"sources\":[\"a.c\"],\"implCmd\":\"/bin/sh\",\"implArgs\":[]}]}").isOk == false

-- 6. Cross-file `$import` projection + `<slot>+` accumulation onto `$import` + fail-closed missing path
#guard
  let doc := Lean.Json.mkObj
    [ ("scan_files", Lean.Json.arr #[Lean.Json.str "lib/a.c", Lean.Json.str "lib/b.c"])
    , ("symbol_patterns", Lean.Json.arr #[Lean.Json.str "sym_a", Lean.Json.str "sym_b"])
    ]
  let base := Lean.Json.mkObj
    [ ("$appendOnly", Lean.Json.arr #[Lean.Json.str "sources"])
    , ("sources", Lean.Json.mkObj
        [ ("$import", Lean.Json.str "domain/manifest.json#scan_files")
        , ("prefix", Lean.Json.str "src/")
        , ("dedup", Lean.Json.bool true)
        ])
    ]
  let childAdd := Lean.Json.mkObj
    [ ("sources+", Lean.Json.arr #[Lean.Json.str "src/lib/c.c", Lean.Json.str "src/lib/a.c"]) ]
  let childBad := Lean.Json.mkObj
    [ ("sources", Lean.Json.arr #[Lean.Json.str "src/only.c"]) ]
  let addOk :=
    match jsonCheckedMergeE base childAdd "test" with
    | .ok merged =>
        match merged.getObjVal? "sources" with
        | .ok srcObj =>
            match parseJsonImportSpec? srcObj "test.sources" with
            | some (.ok spec) =>
                match applyJsonImportProjectionE spec doc "test.sources" with
                | .ok (.arr xs) =>
                    xs.toList == [Lean.Json.str "src/lib/a.c", Lean.Json.str "src/lib/b.c", Lean.Json.str "src/lib/c.c"]
                | _ => false
            | _ => false
        | _ => false
    | .error _ => false
  let replaceBlocked := (jsonCheckedMergeE base childBad "test").isOk == false
  let missingBlocked :=
    (applyJsonImportProjectionE { filePath := "m.json", dottedPath? := some "nope" } doc "test").isOk == false
  addOk && replaceBlocked && missingBlocked

-- 7. Multi-file `requireAllTokens` with `"scope": "acrossFiles"` passes when split across files, fails when absent
#guard
  let rule : PremiseRuleSpec :=
    { name := "across-binding", domain := "io", roots := ["lib"],
      suffixes := [".c"], tier := .blocking,
      kind := .requireAllTokens "" "" ["sym_one", "sym_two"] true }
  let rrPass := evalPremiseRuleOnFiles rule
    [("lib/a.c", "void sym_one(void) {}"), ("lib/b.c", "void sym_two(void) {}")]
  let rrFail := evalPremiseRuleOnFiles rule
    [("lib/a.c", "void sym_one(void) {}"), ("lib/b.c", "void other(void) {}")]
  rrPass.passed && !rrFail.passed

-- 8. Axiom hygiene audit for all JsonProto & RefinementPremises kernel theorems (0 sorryAx, 0 native_decide)
#print axioms LeanPoo.Verification.jsonCheckedMergeE_rejects_sealed_override
#print axioms LeanPoo.Verification.jsonCheckedMergeE_rejects_appendOnly_replace
#print axioms LeanPoo.Verification.jsonCheckedMergeE_rejects_below_min
#print axioms LeanPoo.Verification.validateRequiredSlotsListE_rejects_missing
#print axioms LeanPoo.Verification.linearizeProtoOrderE_rejects_cycle
#print axioms LeanPoo.Verification.linearizeProtoOrderE_rejects_unknown
#print axioms LeanPoo.Verification.applyJsonImportProjectionE_rejects_missing_path
#print axioms LeanPoo.Verification.applyJsonImportProjectionE_preserves_prefix_str
#print axioms LeanPoo.Verification.checkRequiredTokensAcrossRegions_rejects_missing

end Tests.JsonProtoAndPremises
