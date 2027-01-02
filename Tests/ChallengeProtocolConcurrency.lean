/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Kernel-checked tests for `LeanPoo.Business.ProtocolConcurrency` and
  `LeanPoo.Challenge.ProtocolConcurrency` (`0 sorryAx`, `0 native_decide`).
-/

import LeanPoo.Business.ProtocolConcurrency
import LeanPoo.Challenge.ProtocolConcurrency
import LeanPoo.Challenge.JsonSchedule

namespace Tests.ChallengeProtocolConcurrency

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Challenge

private def minimalPassTarget : Target :=
  { name := "protocol-concurrency-target"
    positiveWitnesses := [("valid", true)]
    backwardProbes := [{ name := "safe", search := fun _ _ => .exhausted 4 }]
    mutants := [{ name := "m1", killed := true }] }

/-! ## 1. Lock-Free Slot Pool Protocol & Auto Red-Team Mutants -/

private def safeSlotCfg : LockFreeSlotConfig :=
  { name := "chunked_slot_pool", maxChunks := 3 }

#guard safeSlotCfg.toQntSpec.vars.length == 14
#guard safeSlotCfg.toQntSpec.invariants.length == 6
#guard safeSlotCfg.deriveProtocolMutants.length == 3
#guard (safeSlotCfg.toQntSpec.emitModule.splitOn "no_aba_or_mid_init_tear").length > 1

theorem slot_mutants_keep_oracle :
    ∀ ms ∈ safeSlotCfg.deriveProtocolMutants,
      ms.invariants.map LeanPoo.Quint.QntInv.name =
      safeSlotCfg.toQntSpec.invariants.map LeanPoo.Quint.QntInv.name := by
  intro ms hMem
  simp only [LockFreeSlotConfig.deriveProtocolMutants, List.mem_cons, List.not_mem_nil,
    or_false] at hMem
  rcases hMem with rfl | rfl | rfl <;>
    rw [LockFreeSlotConfig.toQntSpec_invariant_names_eq,
        LockFreeSlotConfig.toQntSpec_invariant_names_eq]

/-! ## 2. In-Place Buffer Compaction & Phase-Order Host Audit -/

private def safeCompactionProto : InPlaceCompactionProtocol :=
  { name := "hint_in_place_compaction"
    maxInputLen := 3
    phases :=
      [ { name := "local_hint_scan", kind := .inPlaceScanCompact },
        { name := "hoisted_giant_append", kind := .externalAppend } ] }

private def buggyCompactionProto : InPlaceCompactionProtocol :=
  { safeCompactionProto with phases := safeCompactionProto.phases.reverse }

#guard safeCompactionProto.orderValid == true
#guard buggyCompactionProto.orderValid == false
#guard safeCompactionProto.toQntSpec.invariants.length == 2
#guard safeCompactionProto.deriveSwapPhaseMutants.length == 1

private def phaseOrderCleanSrc : String :=
  "void run_hints() {\n  scan_local_hints();\n  scan_hoisted_giants();\n}\n"

private def phaseOrderBuggySrc : String :=
  "void run_hints() {\n  scan_hoisted_giants();\n  scan_local_hints();\n}\n"

private def phaseOrderCleanProbe : PhaseOrderSourceProbe :=
  { label := "local-before-hoisted"
    sourceText := phaseOrderCleanSrc
    functionAnchor := "void run_hints"
    windowLines := 10
    firstToken := "scan_local_hints"
    secondToken := "scan_hoisted_giants" }

#guard (evalPhaseOrderProbes "order" [phaseOrderCleanProbe]).isPassed == true
#guard (evalPhaseOrderProbes "order" [{ phaseOrderCleanProbe with sourceText := phaseOrderBuggySrc }]).isPassed == false
#guard (evalPhaseOrderProbes "order" [{ phaseOrderCleanProbe with functionAnchor := "missing_fn" }]).isPassed == false

/-! ## 3. Scheme-MOP Mode-Inheritance Capability Matrix -/

private def sampleModeMatrixClean : ModeCapabilityMatrix :=
  { name := "mode_cap_matrix"
    modes := ["BASE_MODE", "DERIVED_MODE"]
    capabilities := ["bloom_filter", "dirty_card_scan", "global_hints"]
    inheritance := [{ parentMode := "BASE_MODE", childMode := "DERIVED_MODE" }]
    supported :=
      [ ("BASE_MODE", "bloom_filter"),
        ("BASE_MODE", "dirty_card_scan"),
        ("BASE_MODE", "global_hints"),
        ("DERIVED_MODE", "bloom_filter"),
        ("DERIVED_MODE", "dirty_card_scan"),
        ("DERIVED_MODE", "global_hints") ] }

private def sampleModeMatrixMissing : ModeCapabilityMatrix :=
  ModeCapabilityMatrix.stack
    [ModeCapabilityMatrix.dropSupport "DERIVED_MODE" "dirty_card_scan"]
    sampleModeMatrixClean

#guard sampleModeMatrixClean.missingInherited.isEmpty == true
#guard sampleModeMatrixMissing.missingInherited.length == 1
#guard (evalModeCapabilityMatrix { matrix := sampleModeMatrixClean }).isPassed == true
#guard (evalModeCapabilityMatrix { matrix := sampleModeMatrixMissing }).isPassed == false
#guard evalModeCapabilityMop sampleModeMatrixClean.toMopMethods
    { parentMode := "BASE_MODE", childMode := "DERIVED_MODE" } "dirty_card_scan" == true
#guard evalModeCapabilityMop sampleModeMatrixMissing.toMopMethods
    { parentMode := "BASE_MODE", childMode := "DERIVED_MODE" } "dirty_card_scan" == false
#guard sampleModeMatrixClean.deriveDropCapabilityMutants.length == 3

/-! ## 4. Positional Callsite Arg-Order Probes (Scheme S-expr & C) -/

private def sexprCasCleanSrc : String :=
  "(define (f ext)\n  (vec-cas! ext 0 %ABSENT %ABSENT)\n  (vec-cas! ext 1 '() e1))\n"

private def sexprCasSwappedSrc : String :=
  "(define (f ext)\n  (vec-cas! ext %ABSENT %ABSENT 0))\n"

private def sexprCasProbe : CallsiteArgOrderProbe :=
  { label := "vec-cas-index-arg1"
    syntaxKind := .sexpr
    callee := "vec-cas!"
    sourceText := sexprCasCleanSrc
    minArity := 4
    argIndex := 1
    allowedArgExact := ["0", "1", "2", "3", "4"]
    forbiddenArgSubstrings := ["%ABSENT", "'()", "#f"] }

#guard (evalCallsiteArgOrderProbes "cas-args" [sexprCasProbe]).isPassed == true
#guard (evalCallsiteArgOrderProbes "cas-args" [{ sexprCasProbe with sourceText := sexprCasSwappedSrc }]).isPassed == false

private def cCallBarrierCleanSrc : String :=
  "void clear_win() {\n  slot_clear(ps, wv, &sb[0]);\n  raw_store(&tcf[14], FIX(0));\n}\n"

private def cCallBarrierBuggySrc : String :=
  "void clear_win() {\n  raw_store(&sb[0], FAL);\n  raw_store(&tcf[14], FIX(0));\n}\n"

private def cCallRawStoreProbe : CallsiteArgOrderProbe :=
  { label := "raw-store-forbids-sb"
    syntaxKind := .cCall
    callee := "raw_store"
    sourceText := cCallBarrierCleanSrc
    minArity := 2
    argIndex := 0
    forbiddenArgSubstrings := ["&sb[", "&msb["] }

#guard (evalCallsiteArgOrderProbes "c-raw-store" [cCallRawStoreProbe]).isPassed == true
#guard (evalCallsiteArgOrderProbes "c-raw-store" [{ cCallRawStoreProbe with sourceText := cCallBarrierBuggySrc }]).isPassed == false

/-! ## 5. Open Zero-Hardcoding JSON-POO Self-Scheduling Integration -/

private def jsonExtendedProtosPass : Json :=
  Json.mkObj
    [ ("prototypes+", Json.arr
        #[.str "phase-order-audit", .str "mode-capability-matrix", .str "callsite-arg-order"]),
      ("phaseOrderProbes", Json.arr #[Json.mkObj
        [ ("label", .str "local-before-hoisted"),
          ("sourceText", .str phaseOrderCleanSrc),
          ("functionAnchor", .str "void run_hints"),
          ("firstToken", .str "scan_local_hints"),
          ("secondToken", .str "scan_hoisted_giants") ]]),
      ("modeCapabilityMatrix", Json.mkObj
        [ ("name", .str "json-mode-caps"),
          ("modes", Json.arr #[.str "BASE_MODE", .str "DERIVED_MODE"]),
          ("capabilities", Json.arr #[.str "dirty_card_scan"]),
          ("inheritance", Json.arr #[Json.mkObj
            [ ("parentMode", .str "BASE_MODE"), ("childMode", .str "DERIVED_MODE") ]]),
          ("supported", Json.arr
            #[Json.arr #[.str "BASE_MODE", .str "dirty_card_scan"],
              Json.arr #[.str "DERIVED_MODE", .str "dirty_card_scan"]]) ]),
      ("callsiteArgOrderProbes", Json.arr #[Json.mkObj
        [ ("label", .str "vec-cas-idx"),
          ("syntaxKind", .str "sexpr"),
          ("callee", .str "vec-cas!"),
          ("sourceText", .str sexprCasCleanSrc),
          ("minArity", Lean.toJson (4 : Nat)),
          ("argIndex", Lean.toJson (1 : Nat)),
          ("allowedArgExact", Json.arr #[.str "0", .str "1"]) ]]) ]

#guard match runJsonPrototypeChain defaultPipeline minimalPassTarget [jsonExtendedProtosPass] with
  | .ok rep => rep.overallPassed && rep.results.length == 6
  | .error _ => false

#guard match (capabilitiesJson).getObjVal? "prototypes" with
  | .ok (.arr xs) =>
      xs.contains (.str "phase-order-audit") &&
      xs.contains (.str "mode-capability-matrix") &&
      xs.contains (.str "callsite-arg-order")
  | _ => false

/-! ## 6. Kernel Axiom Hygiene Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms LeanPoo.Business.LockFreeSlotState.beginInit_preserves_safeInv
#print axioms LeanPoo.Business.LockFreeSlotState.publishSlot_preserves_safeInv
#print axioms LeanPoo.Business.LockFreeSlotState.pinReader_preserves_safeInv
#print axioms LeanPoo.Business.LockFreeSlotState.unpinReader_preserves_safeInv
#print axioms LeanPoo.Business.LockFreeSlotState.completeChunk_preserves_safeInv
#print axioms LeanPoo.Business.LockFreeSlotState.quiescence_zero_implies_drained
#print axioms LeanPoo.Business.LockFreeSlotState.unpinned_aba_premature_zero_witness
#print axioms LeanPoo.Business.InPlaceCompactionState.stepScanOne_preserves_safeInv
#print axioms LeanPoo.Business.InPlaceCompactionState.stepExternalAppend_after_read_complete_safe
#print axioms LeanPoo.Business.InPlaceCompactionState.early_externalAppend_clobbers_witness
#print axioms LeanPoo.Business.ModeCapabilityMatrix.evalMop_eq_admitsEdgeCap
#print axioms LeanPoo.Business.ModeCapabilityMatrix.missingInherited_nil_iff
#print axioms LeanPoo.Challenge.evalPhaseOrderProbes_passed_implies_all_ok
#print axioms LeanPoo.Challenge.evalModeCapabilityMatrix_passed_implies_complete
#print axioms LeanPoo.Challenge.evalCallsiteArgOrderProbes_passed_implies_all_ok

end Tests.ChallengeProtocolConcurrency
