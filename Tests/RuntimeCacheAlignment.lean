-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

import LeanPoo.Proof.Gerbil.RuntimeCacheAlignment

/-!
Red-Team / Blue-Team checks and axiom hygiene audit for `gerbil-poo` runtime
cache, layout guard, and dispatch alignment proofs
(`LeanPoo.Proof.Gerbil.RuntimeCacheAlignment`).
-/

namespace Tests.RuntimeCacheAlignment

open LeanPoo.Proof.Gerbil.RuntimeCacheAlignment

-- 1. Slot cache-miss revocation: stale-revision observer skipped, current hit cleared, other slot framed
#guard
  let misses : MissTable String String := fun s =>
    if s == "host" then
      [⟨"svcA", 3⟩, ⟨"svcB", 1⟩]
    else if s == "port" then
      [⟨"svcC", 5⟩]
    else []
  let currentRev : String → Nat := fun o =>
    if o == "svcA" then 3 else if o == "svcB" then 2 else 5
  let (roots, nextMisses) := applySlotPopulation misses currentRev "host"
  roots == ["svcA"] && (nextMisses "host").isEmpty && nextMisses "port" == [⟨"svcC", 5⟩]

-- 2. Live-layout mutation guard refuses live layout, admits detached layout
#guard
  let live : LayoutCells String Nat := ⟨fun _ => 0, some "obj1"⟩
  let detached : LayoutCells String Nat := ⟨fun _ => 0, none⟩
  (match writeDetachedLayout live 0 42 with | .error _ => true | .ok _ => false) &&
  (match writeDetachedLayout detached 0 42 with
   | .ok next => next.cells 0 == 42 && next.cells 1 == 0
   | .error _ => false)

-- 3. Gambit weak-values sentinel & ##table-access post-test slot re-validation
#guard
  guardWeakLookup (α := String) .deletedSentinel == none &&
  internWeakShape .deletedSentinel "fresh-shape" == "fresh-shape" &&
  internWeakShape (.live "cached-shape") "fresh-shape" == "cached-shape" &&
  tableAccessPostTest (V := Nat) true "k" .deleted == .reinspectSlot &&
  tableAccessPostTest (V := Nat) false "k" (.live "k" 7) == .restartTable &&
  tableAccessPostTest (V := Nat) true "k" (.live "k" 7) == .invokeFound 7 &&
  tableAccessPostTest (V := Nat) true "k" (.live "other" 7) == .reinspectSlot

-- 4. CLOS pure-dispatch-cache: upgrade at threshold 8 preserves lookup & revocation falls back
#guard
  let b0 : PureBucket Nat := .alist [] 0
  let b8 := (List.range 8).foldl (fun acc i => pureBucketPut acc i (i + 10)) b0
  let b9 := pureBucketPut b8 8 18
  pureBucketHit b9 0 10 &&
  pureBucketHit b9 7 17 &&
  pureBucketHit b9 8 18 &&
  !pureBucketHit b9 8 99 &&
  (pureDispatchCheck false true true b9 8 18 false == false) &&
  (pureDispatchCheck true false true b9 8 18 false == false) &&
  (pureDispatchCheck true true false b9 8 18 false == false) &&
  (pureDispatchCheck true true true b9 8 18 false == true)

-- 5. Recursive O(1) active-set push/pop parity
#guard
  let s0 := ActiveSetState.empty String
  let s1 := enterActive s0 "reqA"
  let s2 := enterActive s1 "reqB"
  let s3 := exitActive s2 "reqB"
  s2.activeSet "reqA" && s2.activeSet "reqB" &&
  s3.activeSet "reqA" && !s3.activeSet "reqB" &&
  s3.activeList == ["reqA"]

-- 6. Sealed property iterators, delay-allowance relay, and deletion count parity
#guard
  (relayPull (some 0) (some 1) none == (some 0, ⟨none⟩)) &&
  (relayPull (some 2) (some 1) (some 5) == (some 1, ⟨none⟩)) &&
  (chainDrain ⟨[1, 2], [3, 4], true⟩ == [1, 2, 3, 4]) &&
  (chainStep (⟨[1], [], false⟩ : ChainState Nat) == (none, ⟨[1], [], false⟩)) &&
  (deletionIterYielded 5 5 == listDeletionCount 5 0) &&
  (deletionIterYielded 7 5 == listDeletionCount 7 2)

-- 7. Single-lookup override sentinel non-aliasing (absent table vs stored #f)
#guard
  (singleLookupOverrideMatch (K := String) (V := Bool) none "x" false == false) &&
  (singleLookupOverrideMatch (some fun k => if k == "x" then some false else none) "x" false == true) &&
  (singleLookupOverrideMatch (some fun k => if k == "x" then some false else none) "y" false == false)

-- 8. Packed-graph direction bitmask contract (< 4 & bit monotonicity)
#guard
  (foldDirectionMask [(3, 2), (2, 1), (1, 1)] == 1) &&
  (foldDirectionMask [(1, 2), (2, 3)] == 2) &&
  (foldDirectionMask [(1, 2), (2, 1)] == 0) &&
  (foldDirectionMask [(2, 2)] == 3)

-- 9. Parametric template nominal class preservation & defspecializer agreement
#guard
  let d : NominalDict String Nat Nat := { tag := "PriceDict", entries := [(1, 50)] }
  let d1 := nominalDictPut (· == ·) d 2 150
  let d2 := nominalDictRemove (· == ·) d1 1
  d1.tag == "PriceDict" && d2.tag == "PriceDict" && d2.tag != "rationaldict" &&
  genericOptionRef (OptionCarrier.some "IntOpt" 41) == specializedOptionRef 41 &&
  genericMapOption "Some" (· + 1) (OptionCarrier.some "IntOpt" 41) ==
    specializedMapOption "Some" (· + 1) 41

-- 9b. SMP-locked weak caches, big-endian uint16 codec, and continuation-free loops
#guard
  let (ok1, c1) := lockedAdmit (fun n : Nat => n > 0) [] 7
  let (ok2, c2) := lockedAdmit (fun n : Nat => n > 0) c1 7
  let (ok3, c3) := lockedAdmit (fun n : Nat => n > 0) c2 0
  ok1 && ok2 && !ok3 && c1 == [7] && c2 == [7] && c3 == [7] &&
  decodeU16 (encodeU16 0) == 0 &&
  decodeU16 (encodeU16 255) == 255 &&
  decodeU16 (encodeU16 256) == 256 &&
  decodeU16 (encodeU16 65535) == 65535 &&
  vectorIndexRightLoop (· > 0) [0, 3, 0, 0] 4 == some 1 &&
  vectorIndexRightLoop (· > 0) [0, 0, 0] 3 == none &&
  firstMatchIdx (· == 2) [1, 2, 3] 0 == some 1 &&
  firstMatchIdx (· == 9) [1, 2, 3] 0 == none

-- 9c. Sentinel table lookups, structural trie removal, and SCC backward spill budget
#guard
  tableSentinelKey (.val false) == true &&
  tableSentinelRefOpt (.val false) == some false &&
  tableSentinelKey (SentinelProbe.absent : SentinelProbe Bool) == false &&
  tableSentinelRefOpt (SentinelProbe.absent : SentinelProbe Bool) == none &&
  trieRemoveStructural (MiniTrie.branch (.leaf true) (.leaf false)) [false] ==
    MiniTrie.branch .empty (.leaf false) &&
  trieRemoveStructural (MiniTrie.branch (.leaf true) .empty) [true] ==
    MiniTrie.branch (.leaf true) .empty &&
  sparseBackwardScan 2 [false, true, false, true] == true &&
  sparseBackwardScan 1 [false, true, true] == false

-- 9d. 3-phase SCC return certification, hash-find missing ref, append-map, and prep guard
#guard
  certifyReturnPhases true true true == true &&
  certifyReturnPhases true false true == false &&
  stdAppendMap (fun n : Nat => [n, n + 10]) [1, 2, 3] == [1, 11, 2, 12, 3, 13] &&
  prepFailureGuard (Except.error "bad" : Except String Nat) (fun _ => 99) (· + 1) == 99 &&
  prepFailureGuard (Except.ok 41 : Except String Nat) (fun _ => 99) (· + 1) == 42

-- 9e. Staged StructRecord isomorphism, contract projection, struct-copy lens, and row projection
#guard
  objectToStruct ["x", "y"] (structToObject ["x", "y"] [3, 4]) == some [3, 4] &&
  satisfiesGerbilCarrier (projectGerbilCarrier (.nullable .uint)) (.bool false) &&
  satisfiesGerbilCarrier (projectGerbilCarrier (.nullable .uint)) (.int 7) &&
  structLensGet 1 (structLensSet 1 99 [10, 20, 30]) 0 == 99 &&
  (projectRecordRow [⟨"x", "Integer", false⟩, ⟨"label", "String", true⟩] true).closed == true

-- 9f. Staged StructSum isomorphism, Prism laws (including false payload), SkewLens, and match-sum
#guard
  let schema : String → Option (List String) := fun
    | "Circle" => some ["radius"]
    | "Rect" => some ["w", "h"]
    | _ => none
  let v : TaggedSumVal String (List Nat) := ⟨"Rect", [3, 4]⟩
  ((structSumToObject schema v).bind (objectToStructSum schema) == some v) &&
  ((variantPrism (Tag := String) (Payload := Bool) "Flag").preview
    ((variantPrism "Flag").review false) == some false) &&
  ((variantPrism (Tag := String) (Payload := Bool) "Flag").preview ⟨"Other", false⟩ == none) &&
  checkMatchSumExhaustive ["Circle", "Rect", "Origin"] ["Origin", "Circle", "Rect"] false &&
  !checkMatchSumExhaustive ["Circle", "Rect", "Origin"] ["Circle", "Rect"] false &&
  checkMatchSumExhaustive ["Circle", "Rect", "Origin"] ["Circle"] true &&
  (projectSumRow [⟨"Circle", [⟨"radius", "Integer", false⟩], true⟩,
                  ⟨"Origin", [], true⟩]).map Prod.fst == ["Circle", "Origin"]

-- 9g. LTUO Ch. 9 method combinations, monadic effective methods, and prepared combiner cache
#guard
  let cs : List (StdContrib Nat) :=
    [⟨.around, 1⟩, ⟨.before, 2⟩, ⟨.primary, 3⟩, ⟨.after, 4⟩, ⟨.after, 5⟩]
  partitionStandard cs == ([1], [2], [3], [5, 4]) &&
  flattenReversedChunks ([[1, 2], [3], [4, 5]] : List (List Nat)).reverse == [1, 2, 3, 4, 5] &&
  runSimpleValues productReducer .mostSpecificFirst [2, 3, 4] == 24 &&
  runSimpleValues (prognReducer Nat) .mostSpecificFirst [10, 20, 30] == some 30 &&
  runSimpleValues (prognReducer Nat) .mostSpecificLast [10, 20, 30] == some 10 &&
  runSimpleWithIdentityOne productReducer true .mostSpecificFirst [7] == 7 &&
  shapeEqual [[1, 2], [3]] [[1, 2], [3]] == true &&
  shapeEqual [[1, 2], [3]] [[1, 2], [4]] == false

-- 10. Axiom hygiene audit (0 sorryAx, 0 native_decide)
#print axioms prepareSlotPopulationRoots_mem_iff
#print axioms prepareSlotPopulationRoots_skips_stale
#print axioms applySlotPopulation_clears_slot
#print axioms applySlotPopulation_frame_other_slot
#print axioms writeDetachedLayout_refuses_live
#print axioms writeDetachedLayout_detached_updates
#print axioms guardWeakLookup_rejects_deleted
#print axioms internWeakShape_deleted_rebuilds
#print axioms internWeakShape_preserves_valid
#print axioms tableAccessPostTest_never_founds_deleted
#print axioms tableAccessPostTest_found_implies_live
#print axioms alistToTable_eq_alistLookup
#print axioms pureBucketPut_hit_same
#print axioms pureBucketPut_hit_other
#print axioms pureDispatchCheck_revoked_uses_reference
#print axioms pureDispatchCheck_nonquiet_or_nonstock_uses_reference
#print axioms ActiveSetState.empty_parity
#print axioms enterActive_preserves_parity
#print axioms exitActive_after_enter_restores
#print axioms relayPull_enforces_incoming_budget
#print axioms relayPull_clears_after_return
#print axioms chainDrain_eq_append
#print axioms chainStep_eof_idempotent
#print axioms deletionIter_yielded_eq_count
#print axioms singleLookupOverrideMatch_eq_twoStep
#print axioms singleLookupOverrideMatch_none_false
#print axioms singleLookupOverrideMatch_present_false
#print axioms foldDirectionMask_lt_four
#print axioms foldDirectionMask_bit0_decreasing
#print axioms foldDirectionMask_bit1_increasing
#print axioms nominalDictPut_preserves_tag
#print axioms nominalDictRemove_preserves_tag
#print axioms nominalDictTag_distinct_refuses_foreign
#print axioms optionRef_specializer_agrees
#print axioms mapOption_specializer_agrees
#print axioms specializer_agrees_on_admitted
#print axioms specializer_compose_chain
#print axioms lockedAdmit_second_call_hits_cache
#print axioms uint16_bigEndian_roundtrip
#print axioms vectorIndexRight_matches_tail_loop
#print axioms mapAllEntries_eq_not_anyInvalid
#print axioms firstMatchIdx_none_iff_all_false
#print axioms tableSentinelLookup_preserves_stored_false
#print axioms tableSentinelKey_iff_refOpt_isSome
#print axioms trieRemoveDirect_eq_structuralRemove
#print axioms trieRemoveUnchanged_preserves_root
#print axioms sparseBackwardScan_agrees_with_abort
#print axioms certifyReturnPhases_iff_all_pass
#print axioms hashFindMissing_iff_exists_absent
#print axioms appendMap_eq_flatten_map
#print axioms prepFailureGuard_agrees_with_abort
#print axioms structRecord_object_roundtrip
#print axioms structRecord_validate_preserves_valid
#print axioms gerbilCarrierProjection_sound
#print axioms structRecordLens_getPut
#print axioms structRecordLens_putGet
#print axioms structRecordLens_putPut
#print axioms recordRowProjection_preserves_fields_and_closure
#print axioms structSum_object_roundtrip
#print axioms structSum_validate_preserves_valid
#print axioms variantPrism_review_preview
#print axioms variantPrism_preview_review
#print axioms prism_compose_review_preview
#print axioms prism_compose_preview_review
#print axioms skewLens_compose_assoc
#print axioms skewLens_compose_id
#print axioms matchSum_exhaustive_covers_all
#print axioms sumRowProjection_preserves_variants
#print axioms partitionStandard_eq_four_passes
#print axioms emptyLayerStandard_eq_full
#print axioms linearAppendPolicy_eq_flatten
#print axioms productPolicy_eq_foldl
#print axioms prognPolicy_eq_getLast
#print axioms simpleOrder_mostSpecificLast_eq_reverse
#print axioms simpleIdentityOneArg_single_eq_direct
#print axioms qualifiedPartition_firstMatch_sound
#print axioms monadicEffective_option_shortCircuits_before
#print axioms monadicEffective_option_shortCircuits_primary
#print axioms monadicEffective_state_preserves_order
#print axioms preparedCombinerCache_hit_sound
#print axioms shapeEqual_iff_eq

-- §15 Subjective dispatch, delimited-control effects, orthogonal protocols, and epoch caches
#guard subjectivePath .first "Ctx" ["Item"] == ["Ctx", "Item"]
#guard subjectivePath .last "Ctx" ["Item"] == ["Item", "Ctx"]
#guard firstYield [none, some 15, some 25] 0 == 15
#guard allYield [none, some 15, some 25] == [15, 25]
#guard firstYieldInvocations [some 15, some 25] == 1
#guard runAbortableBefore [("b1", some 99)] ("p", 1) ["a1"] == (99, ["b1"])
#guard nondetCombine [0, 10] [1, 2] (· + ·) == [1, 2, 11, 12]
#guard curriedInvoker 3 (curriedAccepter 3 (fun xs => xs.foldl (· + ·) 0)) [10, 20, 12] == some 42
#guard partitionShortSingle "around" "+"
         [⟨"around", "a1"⟩, ⟨"+", "s1"⟩, ⟨"+", "s2"⟩] == (["a1"], ["s1", "s2"])
#guard pureCacheUsable ⟨true, true, true, 5, true, true⟩ 5 false == false
#guard pureCacheUsable ⟨true, true, true, 5, true, true⟩ 5 true == true
#guard pureCacheUsable ⟨true, true, true, 5, true, true⟩ 6 true == false
#guard pureCacheUsable ⟨true, true, false, 5, true, true⟩ 5 true == false
#guard applyCachedValidator false 3 3 true (fun x => x + 1) (fun x => x) 42 == 42
#guard applyCachedValidator false 3 4 true (fun x => x + 1) (fun x => x + 10) 42 == 52

#print axioms subjectivePath_length
#print axioms subjectivePriority_reverses_first_vs_last
#print axioms subjectiveScope_withSubject_restores_and_keeps_cache
#print axioms firstYield_eq_head_of_allYield
#print axioms firstYield_shortCircuits_suffix
#print axioms abortableStandard_before_skips_primary_and_after
#print axioms nondetChoice_flatMap_sound
#print axioms stdMonadBridge_preserves_laws
#print axioms protocolExtension_updates_only_target
#print axioms composeProtocols_disjoint_lookup
#print axioms protocolSatisfied_iff_all_required_nonempty
#print axioms curriedConvention_roundtrip
#print axioms closPartitionShort_eq_two_passes
#print axioms mutationEpoch_advances_on_any_edit
#print axioms postBodyCache_hit_sound
#print axioms singleParentConstantSlots_eq_assemble
#print axioms cachedValidator_hit_sound

-- §16 Generalized specializers, direct-style algebraic CallNext, calling conventions, and plain-chain assembly
#guard compareSpec (.eql 0 .any) (.predicate (.prototype "Dog") ["pos"]) ["Dog", "Animal"] == -1
#guard compareSpec (.predicate (.prototype "Dog") ["p1"]) (.predicate (.prototype "Animal") ["p1"]) ["Dog", "Animal"] == -1
#guard compareSpec (.predicate (.prototype "Dog") ["p2", "p1"]) (.predicate (.prototype "Dog") ["p1"]) ["Dog", "Animal"] == -1
#guard specBaseKey (.predicate (.prototype "Dog") ["pos"]) == some "Dog"
#guard runDirectStandard (some 10) none (· + 1) 1 == ⟨11, 10, 10⟩
#guard runDirectStandard none (some 10) (· + 1) 1 == ⟨11, 1, 1⟩
#guard tailReplacementAllowed (fun n : Nat => if n > 0 then ["m2"] else ["m3"]) ["m2"] 5 == true
#guard tailReplacementAllowed (fun n : Nat => if n > 0 then ["m2"] else ["m3"]) ["m2"] 0 == false
#guard fillOptionals [10, 20] [7] == [7, 20]
#guard resolveKeywords [("color", "black"), ("bold", "no")] [("color", "red")] == [("color", "red"), ("bold", "no")]
#guard curriedPrefixAccept 2 (fun req tail => req ++ tail) [] [1, 2, 3, 4] == [1, 2, 3, 4]
#guard assemblePlainChainDirect (· * 2) [[("a", 1), ("b", 2)], [("b", 5), ("c", 3)]] ==
         assembleTwoPass (· * 2) [[("a", 1), ("b", 2)], [("b", 5), ("c", 3)]]
#guard lookupEvidence false 2 2 7 7 "fast" "live" == "fast"
#guard lookupEvidence true 2 2 7 7 "fast" "live" == "live"
#guard updateProtocolEntries [("draw", 1), ("bounds", 2)] "draw" 1 == [("draw", 1), ("bounds", 2)]

#print axioms specRank_strict_hierarchy
#print axioms compareNat_antiSymmetric
#print axioms comparePredLists_antiSymmetric
#print axioms compareSpec_antiSymmetric
#print axioms eql_strictly_precedes_nonEql
#print axioms predicate_inherits_base_precedence
#print axioms predicate_conjunction_strictly_more_specific
#print axioms sparseBaseKey_soundness
#print axioms nextMethodP_iff_tail_nonempty
#print axioms directCallNext_none_preserves_args
#print axioms directCallNext_around_replaces_core_args
#print axioms directCallNext_primary_preserves_after_args
#print axioms tailValidator_iff_equal_tail
#print axioms fillOptionals_missing_uses_defaults
#print axioms resolveKeywords_prefers_supplied
#print axioms curriedRequired_optKw_eq_uncurried
#print axioms plainChainSlots_eq_assemble
#print axioms evidenceCache_hit_sound
#print axioms protocolWarmCall_preserves_identity

end Tests.RuntimeCacheAlignment
