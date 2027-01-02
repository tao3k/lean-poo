/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Regression & Soundness Tests for `LeanPoo.Business.SharedBitfield` and
  `LeanPoo.Challenge.JsonFieldDiscipline` (`"atomicFieldProbes"`).
-/

import LeanPoo.Business.SharedBitfield
import LeanPoo.Challenge.JsonSchedule

namespace Tests.ChallengeJsonFieldDiscipline

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Challenge
open LeanPoo.Verification

/-! ## 1. Kernel Theorem Instantiations for SharedBitfield -/

example :
    ((0#64 ||| 0x02#64) ||| 0x08#64) = ((0#64 ||| 0x08#64) ||| 0x02#64) :=
  atomicFetchOr_comm 0#64 0x02#64 0x08#64

example :
    ((0x0204#64 &&& ~~~0x04#64) &&& 0x0200#64) = (0x0204#64 &&& 0x0200#64) :=
  atomicClear_preserves_disjoint 0x0204#64 0x04#64 0x0200#64 rfl

example :
    (execInterleaved 0x04#64 (.plainRmwClear 0x04#64) (fun s => s ||| 0x0200#64) &&& 0x0200#64) = 0#64 ∧
      (((0x04#64 ||| 0x0200#64) &&& 0x0200#64) ≠ 0#64) :=
  plainRmwClear_clobbers_concurrent_peer_set 0x04#64 0x04#64 0x0200#64 rfl (by decide) rfl

example : guardedUntagAddr 1 2 16 = none :=
  guardedUntagAddr_rejects_raw_tag_word 1 2 16 (by decide) (by decide)

example : guardedUntagAddr 3 2 16 = none :=
  guardedUntagAddr_rejects_raw_tag_word 3 2 16 (by decide) (by decide)

/-! ## 2. Scheme-MOP & Quint Mutant Compilation Checks -/

private def sampleSafeSpec : SharedBitfieldSpec :=
  { name := "shared_flags_word"
    localUsesAtomic := true
    peerUsesAtomic := true
    readerUsesAcquire := true
    rawUntagMinAddr := 16 }

#guard sampleSafeSpec.isDisciplineSafe == true
#guard (sampleSafeSpec.toQntSpec.actions.length == 4)
#guard (sampleSafeSpec.toQntSpec.invariants.length == 3)
#guard (sampleSafeSpec.deriveFieldMutants.length == 3)

/-! ## 3. Open JSON Hydrator `"atomicFieldProbes"` Positive & Refutation Checks -/

private def cleanHostC : String :=
  "// sec->gc_flags |= ___GC_SEC_HAS_WEAK; (comment ignored)\n" ++
  "___GC_SEC_FLAGS_SET(sec, ___GC_SEC_HAS_WEAK);\n" ++
  "if ((___GC_SEC_FLAGS_LOAD(sec) & ___GC_SEC_HAS_PTRS) != 0) return 1;\n"

private def buggyHostC : String :=
  "___GC_SEC_FLAGS_SET(sec, ___GC_SEC_HAS_WEAK);\n" ++
  "sec->gc_flags |= ___GC_SEC_HAS_PTRS;\n"

private def vacuousHostC : String :=
  "int unrelated_helper(int x) { return x + 1; }\n"

private def makeSchedule (src : String) : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "non-interference"]),
      ("atomicFieldProbes", .arr
        #[ Json.mkObj
            [ ("label", .str "shared-flags-atomic"),
              ("filePath", .str "sample.c"),
              ("sourceText", .str src),
              ("fieldToken", .str "->gc_flags"),
              ("allowedWrappers", .arr
                #[.str "___GC_SEC_FLAGS_LOAD", .str "___GC_SEC_FLAGS_SET"]),
              ("requireWrapperHit", .bool true) ] ]) ]

private def minimalTarget : Target :=
  { name := "field-discipline-test"
    positiveWitnesses := [("ok", true)]
    backwardProbes := [{ name := "safe", search := fun _ _ => .exhausted 1 }]
    mutants := [{ name := "m1", killed := true }] }

private def runSched (src : String) : Bool :=
  match runJsonPrototypeChain defaultPipeline minimalTarget [makeSchedule src] with
  | .ok rep => rep.overallPassed
  | .error _ => false

#guard runSched cleanHostC == true
#guard runSched buggyHostC == false
#guard runSched vacuousHostC == false

/-! ## 4. Forbidden-Token Mode (Scheme Macro Non-Atomic RMW Clobber Detection) -/

private def cleanScheme : String :=
  ";; (macro-gc-hash-table-flags-set! gcht 0) comment ignored\n" ++
  "(let ((flags (macro-gc-hash-table-flags-acquire gcht)))\n" ++
  "  (macro-gc-hash-table-flags-clear-bits! gcht 4))\n"

private def buggyScheme : String :=
  "(let ((flags (macro-gc-hash-table-flags gcht)))\n" ++
  "  (macro-gc-hash-table-flags-set! gcht (##fxand flags 251)))\n"

private def makeSchemeSchedule (src : String) : Json :=
  Json.mkObj
    [ ("prototypes+", .arr #[.str "non-interference"]),
      ("atomicFieldProbes", .arr
        #[ Json.mkObj
            [ ("label", .str "gcht-flags-atomic"),
              ("filePath", .str "sample.scm"),
              ("sourceText", .str src),
              ("allowedWrappers", .arr
                #[.str "macro-gc-hash-table-flags-acquire",
                  .str "macro-gc-hash-table-flags-clear-bits!"]),
              ("forbiddenTokens", .arr
                #[.str "(macro-gc-hash-table-flags ",
                  .str "(macro-gc-hash-table-flags-set!"]),
              ("requireWrapperHit", .bool true) ] ]) ]

private def runSchemeSched (src : String) : Bool :=
  match runJsonPrototypeChain defaultPipeline minimalTarget [makeSchemeSchedule src] with
  | .ok rep => rep.overallPassed
  | .error _ => false

#guard runSchemeSched cleanScheme == true
#guard runSchemeSched buggyScheme == false
#guard
  match capabilitiesJson.getObjVal? "hydrators" with
  | .ok (.arr xs) => xs.contains (.str "atomicFieldProbes")
  | _ => false

/-! ## 5. Axiom Hygiene Verification (`0 sorryAx`, `0 native_decide`, `0 ofReduceBool`) -/

#print axioms LeanPoo.Business.atomicFetchOr_comm
#print axioms LeanPoo.Business.casUpdate_preserves_peer_after_interleaving
#print axioms LeanPoo.Business.atomicCasUpdate_comm_of_disjoint
#print axioms LeanPoo.Business.plainRmwClear_clobbers_concurrent_peer_set
#print axioms LeanPoo.Business.guardedUntagAddr_bounds
#print axioms LeanPoo.Challenge.evalAtomicFieldDiscipline_violation_refutes
#print axioms LeanPoo.Challenge.evalAtomicFieldDiscipline_missing_wrapper_refutes
#print axioms LeanPoo.Challenge.hydrateTargetWith_builtin_preserves_core

end Tests.ChallengeJsonFieldDiscipline
