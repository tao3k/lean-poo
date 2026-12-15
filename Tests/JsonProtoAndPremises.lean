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

-- 8. Static `lockOrderDag` catches BOTH lock-order inversion AND blocking-under-lock while accepting valid DAG order
#guard
  let spec : LockHierarchySpec :=
    { locks :=
        [ { name := "condvar", rank := 3, acquireTokens := ["lock_cv("], releaseTokens := ["unlock_cv("], noBlock := true }
        , { name := "thread", rank := 4, acquireTokens := ["lock_th("], releaseTokens := ["unlock_th("], noBlock := true }
        , { name := "proc", rank := 5, acquireTokens := ["lock_proc("], releaseTokens := ["unlock_proc("], noBlock := true }
        ]
      blockingTokens := ["kevent("]
      scopeResetTokens := ["void fn_"]
      commentPrefixes := ["//"] }
  let rule : PremiseRuleSpec :=
    { name := "lo-test", domain := "lock", roots := ["lib"],
      suffixes := [".c"], tier := .blocking, kind := .lockOrderDag spec }
  let goodSrc := "void fn_ok() {\n  lock_cv(c);\n  lock_th(t);\n  unlock_th(t);\n  unlock_cv(c);\n  kevent(kq);\n}\n"
  let invSrc := "void fn_bad_inv() {\n  lock_proc(p);\n  lock_th(t);\n  unlock_th(t);\n  unlock_proc(p);\n}\n"
  let blkSrc := "void fn_bad_blk() {\n  lock_proc(p);\n  kevent(kq);\n  unlock_proc(p);\n}\n"
  let rrOk := evalPremiseRuleOnFiles rule [("lib/ok.c", goodSrc)]
  let rrInv := evalPremiseRuleOnFiles rule [("lib/inv.c", invSrc)]
  let rrBlk := evalPremiseRuleOnFiles rule [("lib/blk.c", blkSrc)]
  rrOk.passed && !rrInv.passed && !rrBlk.passed

-- 9. C3 diamond multi-mixin `extends` + additive `<slot>+` composition + `${parent.*}` & `${self.*}` inside `$each`
#guard
  let suiteJson :=
    "{" ++
    "\"targetTemplates\":{" ++
      "\"base\":{\"kind\":\"native-test\",\"implCmd\":\"/bin/sh\",\"implArgs\":[\"-c\",\"true\"]," ++
        "\"domains\":[\"safety\"],\"$sealed\":[\"kind\"],\"$appendOnly\":[\"domains\"]," ++
        "\"$each\":{\"attackReplays\":{\"expectRejected\":true,\"traceFile\":\"attacks/${parent.name}/${self.name}.json\"}}}," ++
      "\"m-opt\":{\"extends\":\"base\",\"domains+\":[\"optimization-refinement\"]}," ++
      "\"m-alg\":{\"extends\":\"base\",\"domains+\":[\"algebraic-law\"]}" ++
    "}," ++
    "\"targets\":[{" ++
      "\"name\":\"diamond-target\"," ++
      "\"extends\":[\"m-opt\",\"m-alg\"]," ++
      "\"spec\":\"s.qnt\"," ++
      "\"sources\":[\"a.c\"]," ++
      "\"attackReplays\":[{\"name\":\"witness-1\"}]" ++
    "}]" ++
    "}"
  match parseRefuteSuiteManifestProtoE suiteJson with
  | .ok m =>
      match m.entries with
      | [e] =>
          (e.domains == ["safety", "optimization-refinement", "algebraic-law"]) &&
          match e.attackReplays with
          | [a] => (a.traceFile == "attacks/diamond-target/witness-1.json") && a.expectRejected
          | _ => false
      | _ => false
  | .error _ => false

-- 10. Axiom hygiene audit for all JsonProto, RefinementPremises, & LockOrderModel kernel theorems (0 sorryAx, 0 native_decide)
#print axioms LeanPoo.Verification.jsonCheckedMergeE_rejects_sealed_override
#print axioms LeanPoo.Verification.jsonCheckedMergeE_rejects_appendOnly_replace
#print axioms LeanPoo.Verification.jsonCheckedMergeE_rejects_below_min
#print axioms LeanPoo.Verification.validateRequiredSlotsListE_rejects_missing
#print axioms LeanPoo.Verification.linearizeProtoOrderE_rejects_cycle
#print axioms LeanPoo.Verification.linearizeProtoOrderE_rejects_unknown
#print axioms LeanPoo.Verification.applyJsonImportProjectionE_rejects_missing_path
#print axioms LeanPoo.Verification.applyJsonImportProjectionE_preserves_prefix_str
#print axioms LeanPoo.Verification.checkRequiredTokensAcrossRegions_rejects_missing
#print axioms LeanPoo.Verification.lockGraph_strict_rank_acyclic
#print axioms LeanPoo.Verification.checkAcquireAgainstHeld_rejects_inversion
#print axioms LeanPoo.Verification.checkBlockingAgainstHeld_rejects_noBlock

end Tests.JsonProtoAndPremises
