/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Kernel-verified tests for `LeanPoo.Challenge.JsonHyperReplay`:
  - Open JSON hydration of `"replayProbes"` (3-valued selective adjudication:
    `.evidenceSupported`, `.refuted`, and `.abstain` anti-vacuity).
  - Open JSON hydration of `"nonInterferenceProbes"` in both 2-trace pair mode
    and comment-stripped source-order precedence mode.
  - End-to-end `runJsonScheduledWithE` execution through `builtinRegistry` and
    `builtinHydrators` with zero custom Lean glue.
  - Axiom hygiene audit (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`).
-/

import LeanPoo.Challenge.JsonSchedule

namespace Tests.ChallengeJsonHyperReplay

open Lean (Json)
open LeanPoo.Challenge

private def baseTarget : Target :=
  { name := "json-hyper-replay-demo"
    positiveWitnesses := [("demo-ok", true)]
    backwardProbes := [{ name := "demo-bwd", search := fun _ _ => .exhausted 4 }]
    mutants := [{ name := "demo-mut", killed := true }] }

private def passingScheduleJson : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "non-interference", .str "witness-replay"]),
      ("nonInterferenceProbes", .arr #[
        Json.mkObj
          [ ("label", .str "trace-pair-clean"),
            ("pairs", .arr #[
              Json.mkObj
                [ ("leftState", .str "pre-async"),
                  ("rightState", .str "post-async"),
                  ("leftObs", .str "digest-aaa"),
                  ("rightObs", .str "digest-aaa"),
                  ("lowEquiv", .bool true) ] ]) ],
        Json.mkObj
          [ ("label", .str "source-order-clean"),
            ("filePath", .str "demo.scm"),
            ("functionAnchor", .str "(define (resolve-key)"),
            ("preferredToken", .str "(file-exists? scm-p)"),
            ("deferredToken", .str "(file-exists? o1-p)"),
            ("sourceText", .str
              ";; comment mentioning (file-exists? o1-p) must be ignored\n\
               (define (resolve-key)\n\
                 (cond\n\
                   ((file-exists? scm-p) (hash scm-p))\n\
                   ((file-exists? o1-p) (hash o1-p))))") ] ]),
      ("replayProbes", .arr #[
        Json.mkObj
          [ ("label", .str "differential-clean"),
            ("minHeldOut", .num 2),
            ("observations", .arr #[
              Json.mkObj [("input", .str "m1"), ("expectedOut", .str "42"), ("hostOut", .str "42")],
              Json.mkObj [("input", .str "m2"), ("expectedOut", .str "99"), ("hostOut", .str "99")] ]) ] ]) ]

private def leakTraceScheduleJson : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "non-interference"]),
      ("nonInterferenceProbes", .arr #[
        Json.mkObj
          [ ("label", .str "trace-pair-leak"),
            ("pairs", .arr #[
              Json.mkObj
                [ ("leftState", .str "pre-async"),
                  ("rightState", .str "post-async"),
                  ("leftObs", .str "digest-scm"),
                  ("rightObs", .str "digest-o1"),
                  ("lowEquiv", .bool true) ] ]) ] ]) ]

private def invertedSourceOrderJson : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "non-interference"]),
      ("nonInterferenceProbes", .arr #[
        Json.mkObj
          [ ("label", .str "source-order-inverted"),
            ("filePath", .str "buggy.scm"),
            ("functionAnchor", .str "(define (resolve-key)"),
            ("preferredToken", .str "(file-exists? scm-p)"),
            ("deferredToken", .str "(file-exists? o1-p)"),
            ("sourceText", .str
              "(define (resolve-key)\n\
                 (cond\n\
                   ((file-exists? o1-p) (hash o1-p))\n\
                   ((file-exists? scm-p) (hash scm-p))))") ] ]) ]

private def replayMismatchScheduleJson : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "witness-replay"]),
      ("replayProbes", .arr #[
        Json.mkObj
          [ ("label", .str "differential-mismatch"),
            ("minHeldOut", .num 2),
            ("observations", .arr #[
              Json.mkObj [("input", .str "m1"), ("expectedOut", .str "42"), ("hostOut", .str "42")],
              Json.mkObj [("input", .str "m2"), ("expectedOut", .str "99"), ("hostOut", .str "0")] ]) ] ]) ]

private def replayUnderSampledScheduleJson : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "witness-replay"]),
      ("replayProbes", .arr #[
        Json.mkObj
          [ ("label", .str "differential-undersampled"),
            ("minHeldOut", .num 3),
            ("observations", .arr #[
              Json.mkObj [("input", .str "m1"), ("expectedOut", .str "42"), ("hostOut", .str "42")] ]) ] ]) ]

private def stagePassed (j : Json) (stageName : String) : Bool :=
  match runJsonPrototypeChain defaultPipeline baseTarget [j] with
  | .ok rep =>
      match rep.results.find? fun r => r.name == stageName with
      | some sr => sr.verdict.isPassed
      | none => false
  | .error _ => false

#guard
  match runJsonPrototypeChain defaultPipeline baseTarget [passingScheduleJson] with
  | .ok rep => rep.overallPassed && rep.results.length == 5
  | .error _ => false
#guard stagePassed passingScheduleJson "non-interference" == true
#guard stagePassed passingScheduleJson "witness-replay" == true
#guard stagePassed leakTraceScheduleJson "non-interference" == false
#guard stagePassed invertedSourceOrderJson "non-interference" == false
#guard stagePassed replayMismatchScheduleJson "witness-replay" == false
#guard stagePassed replayUnderSampledScheduleJson "witness-replay" == false

#guard
  match (capabilitiesJson).getObjVal? "hydrators" with
  | .ok (.arr xs) =>
      xs.contains (.str "nonInterferenceProbes") &&
      xs.contains (.str "replayProbes")
  | _ => false

-- Kernel theorems directly exercised
theorem empty_replay_abstains_checked :
    (replayProbeOfEntries "empty" 2 []).verdict = .abstain :=
  replayProbeOfEntries_empty_abstains "empty" 2

theorem mismatch_replay_refuted_checked :
    (replayProbeOfEntries "bad" 1
      [{ input := "x", expectedOut := "1", hostOut := "2" }]).verdict = .refuted :=
  replayProbeOfEntries_refutes_mismatch "bad" 1
    [{ input := "x", expectedOut := "1", hostOut := "2" }]
    { input := "x", expectedOut := "1", hostOut := "2" }
    List.mem_cons_self rfl (by decide)

#print axioms LeanPoo.Challenge.replayProbeOfEntries_refutes_mismatch
#print axioms LeanPoo.Challenge.replayProbeOfEntries_empty_abstains
#print axioms LeanPoo.Challenge.evalSourceOrderNonInterference_missing_anchor_refutes
#print axioms LeanPoo.Challenge.evalSourceOrderNonInterference_inverted_refutes
#print axioms LeanPoo.Challenge.hydrateTargetWith_builtin_preserves_core
#print axioms Tests.ChallengeJsonHyperReplay.empty_replay_abstains_checked
#print axioms Tests.ChallengeJsonHyperReplay.mismatch_replay_refuted_checked

end Tests.ChallengeJsonHyperReplay
