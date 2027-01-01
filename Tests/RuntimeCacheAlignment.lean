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

-- 6. Axiom hygiene audit (0 sorryAx, 0 native_decide)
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

end Tests.RuntimeCacheAlignment
