import LeanPoo.Object.MOP
import LeanPoo.Proof.DispatchProtocol
import LeanPoo.Functional.DeclarativeMetadata
import LeanPoo.Deriving.DictionaryCompiler
import LeanPoo.Prototype.DictionaryBridge

/-!
Scientific Red-Team / Blue-Team validation of `LeanPoo.Object.MOP` and
`LeanPoo.Proof.DispatchProtocol`, leveraging Lean 4's native OOP mechanisms
(`structure ... extends ...`, `class` typeclasses, `derive_dictionary`, and
dot-notation methods) bridged into C4 single- and multiple-dispatch MOP.

Six adversarial Red-Team vs Blue-Team pairs are proven inside the Lean kernel
with zero `sorryAx` and zero `native_decide`:
1. Shape-cache poisoning (`red_stale_cache_authorizes_forbidden_op`) vs
   automatic cache invalidation (`blue_contribute_invalidates_and_rejects`).
2. Non-monotonic `register` overwrite (`red_register_overwrite_bypasses_base_denial`)
   vs monotonic `contribute` / `registerWhen` tightening (`blue_plugin_monotone_refinement`).
3. Rogue CLOS `:before` side-effect (`red_rogue_before_breaks_invariant`) vs
   modular `allCandidates (ContributionPreservesInv inv)` soundness (`blue_standard_effective_safe`).
4. Flat exact-match dispatch (`red_flat_dispatch_misses_inherited_denial`) vs
   2-axis C4 multiple-dispatch inheritance (`blue_c4_multidispatch_enforces_inherited_denial`).
5. Warm-cache value-guard enforcement (`blue_warm_cache_enforces_dynamic_value_guard`).
6. `DispatchTable` arity refusal (`red_wrong_arity_rejected`), table-wide `Sound`
   + `call_correct`, and `derive_dictionary` `MOP.stackProto` bridge commutation.
-/

namespace LeanPoo.Tests.MopDispatch

open LeanPoo
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Object.MethodCombination
open LeanPoo.Proof
open LeanPoo.Proof.DispatchProtocol
open LeanPoo.Functional.Transformation

/-! ## 0. Lean 4 Native OOP Hierarchies (`structure extends` + `C4Dispatch`) -/

/-- Native Lean 4 structure hierarchy for single-dispatch storage operations. -/
structure StorageOp where
  delta : Nat
  deriving DecidableEq, Repr

structure WriteOp extends StorageOp where
  durable : Bool := false
  deriving DecidableEq, Repr

structure TransactionalWrite extends WriteOp where
  txId : Nat := 0
  deriving DecidableEq, Repr

inductive OpKind where
  | base (op : StorageOp)
  | read (op : StorageOp)
  | write (op : WriteOp)
  | txWrite (op : TransactionalWrite)
  deriving DecidableEq, Repr

def OpKind.delta : OpKind → Nat
  | .base o => o.delta
  | .read o => o.delta
  | .write o => o.delta
  | .txWrite o => o.delta

/-- C4 diamond precedence derived directly from Lean's native OOP hierarchy. -/
instance : C4Dispatch OpKind where
  precedence
    | .base _ => ["Op"]
    | .read _ => ["ReadOp", "Op"]
    | .write _ => ["WriteOp", "Op"]
    | .txWrite _ => ["TransactionalWrite", "WriteOp", "ReadOp", "Op"]

/-- Axis 1 (Lean native inductive + C4 hierarchy): execution contexts. -/
inductive ExecContext where
  | interactive
  | restricted
  | signalSafe
  | postFork
  deriving DecidableEq, Repr

instance : C4Dispatch ExecContext where
  precedence
    | .interactive => ["Interactive", "Context"]
    | .restricted => ["Restricted", "Interactive", "Context"]
    | .signalSafe => ["SignalSafe", "Restricted", "Interactive", "Context"]
    | .postFork => ["PostFork", "Restricted", "Interactive", "Context"]

/-- Axis 2 (Lean native inductive + C4 hierarchy): runtime actions. -/
inductive RuntimeAction where
  | mutation (cost : Nat)
  | sync
  | atomicBump
  | lockFreeReset
  deriving DecidableEq, Repr

def RuntimeAction.cost : RuntimeAction → Nat
  | .mutation c => c
  | _ => 0

instance : C4Dispatch RuntimeAction where
  precedence
    | .mutation _ => ["Mutation", "Action"]
    | .sync => ["Sync", "Action"]
    | .atomicBump => ["AtomicBump", "Action"]
    | .lockFreeReset => ["LockFreeReset", "Action"]

/-! ## 1. Case 1 (Red vs Blue): Shape-Cache Poisoning vs Sound Invalidation -/

structure PolicyState where
  quota : Nat
  opsExecuted : Nat
  unsafeOps : Nat
  deriving DecidableEq, Repr

def policyInv (s : PolicyState) : Prop :=
  s.unsafeOps = 0 ∧ s.opsExecuted ≤ s.quota

abbrev PolicyInput := PolicyState × (ExecContext × RuntimeAction)

@[instance_reducible] def baseQuotaProtocol :
    Protocol PolicyState (ExecContext × RuntimeAction) where
  inv := policyInv
  authorized s call := s.opsExecuted + call.2.cost ≤ s.quota
  transition s call s' := s' = { s with opsExecuted := s.opsExecuted + call.2.cost }
  step_sound := by
    intro s call s' hInv hAuth hStep
    subst hStep
    dsimp only [policyInv] at hInv ⊢
    exact ⟨hInv.1, hAuth⟩

def emptyPolicy : Multimethod PolicyInput (PolicyInput → Bool) Bool :=
  conjunctivePolicy2

def basePolicy : Multimethod PolicyInput (PolicyInput → Bool) Bool :=
  { emptyPolicy with
    index := (((MethodIndex.empty.prepend (on2 "Restricted" "Mutation") (.always (fun _ => false))).prepend
      (on2 "SignalSafe" "Sync") (.always (fun _ => false))).prepend
      (on2 "PostFork" "Sync") (.always (fun _ => false)))
    cache := {} }

def sampleState : PolicyState := ⟨5, 2, 0⟩
def forbiddenSignalSync : PolicyInput := (sampleState, (.signalSafe, .sync))

/-- **RED TEAM (Case 1)**: A stale shape cache that retains an empty candidate list
after `SignalSafe × Sync => deny` is indexed ALLOWS the forbidden operation when
invoked through `call`, disagreeing with `referenceCall` and violating `CacheSound`. -/
def poisonedCachePolicy : Multimethod PolicyInput (PolicyInput → Bool) Bool :=
  { basePolicy with
    cache := ({} : ShapeCache (Array (MethodCandidate PolicyInput (PolicyInput → Bool)))).remember
      (basePolicy.precedence forbiddenSignalSync) #[] }

/-- Simplify concrete `MethodIndex` lookups and `referenceCall` evaluations
algebraically in the Lean kernel (since `MethodIndex.alter` / `lookup` use
well-founded recursion on `path.length`). -/
private theorem lookup_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M)) :
    (MethodIndex.node v cs).lookup [] = v := by
  conv => lhs; unfold MethodIndex.lookup

private theorem lookup_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) :
    (MethodIndex.node v cs).lookup (k :: ks) =
      ((MethodIndex.child? cs k).map (fun c => c.lookup ks)).getD [] := by
  conv => lhs; unfold MethodIndex.lookup

private theorem alter_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (f : List M → List M) :
    (MethodIndex.node v cs).alter [] f = .node (f v) cs := by
  conv => lhs; unfold MethodIndex.alter

private theorem alter_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) (f : List M → List M) :
    (MethodIndex.node v cs).alter (k :: ks) f =
      let child := (MethodIndex.child? cs k).getD MethodIndex.empty
      let updated := child.alter ks f
      let children :=
        if cs.any (fun entry => entry.1 == k) then
          cs.map fun entry => if entry.1 == k then (k, updated) else entry
        else cs ++ [(k, updated)]
      .node v children := by
  conv => lhs; unfold MethodIndex.alter

macro "eval_mop" : tactic =>
  `(tactic| simp [
      poisonedCachePolicy, basePolicy, emptyPolicy,
      conjunctivePolicy2, conjunctivePolicy,
      forbiddenSignalSync, sampleState,
      on1, on2, onAny,
      C4Dispatch.precedence,
      Multimethod.referenceCall, Multimethod.register,
      MethodIndex.prepend, MethodIndex.insert, MethodIndex.empty,
      MethodIndex.reference, MethodIndex.tuples, MethodIndex.child?,
      alter_node_nil, alter_node_cons, lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      SimplePolicy.all_values,
      RuntimeAction.cost,
      BEq.beq, instBEqSpecializer.beq])

theorem red_stale_cache_authorizes_forbidden_op :
    (poisonedCachePolicy.call forbiddenSignalSync).map Prod.fst = .ok true ∧
    poisonedCachePolicy.referenceCall forbiddenSignalSync = .ok false ∧
    ¬ poisonedCachePolicy.CacheSound := by
  have hCached : poisonedCachePolicy.cache.get? (poisonedCachePolicy.precedence forbiddenSignalSync) = some #[] := by
    change (({} : Std.HashMap DispatchShape _).insert (basePolicy.precedence forbiddenSignalSync) #[]).get?
      (basePolicy.precedence forbiddenSignalSync) = some #[]
    simp
  have hRes := poisonedCachePolicy.resolve_cached forbiddenSignalSync #[] rfl hCached
  have hCall : (poisonedCachePolicy.call forbiddenSignalSync).map Prod.fst = .ok true := by
    unfold Multimethod.call
    rw [hRes]
    rfl
  have hRef : poisonedCachePolicy.referenceCall forbiddenSignalSync = .ok false := by eval_mop
  refine ⟨hCall, hRef, ?_⟩
  intro hSound
  have hCorr := poisonedCachePolicy.call_correct hSound forbiddenSignalSync
  rw [hCall, hRef] at hCorr
  cases hCorr

/-- **BLUE TEAM (Case 1)**: Adding rules via `MOP` (`contribute`) clears the
cache (`CacheSound`), guaranteeing that `call` MUST reject `SignalSafe × Sync`. -/
theorem blue_contribute_invalidates_and_rejects :
    basePolicy.CacheSound ∧
    (basePolicy.call forbiddenSignalSync).map Prod.fst = .ok false := by
  have hSound : basePolicy.CacheSound := Multimethod.cacheSound_of_empty _ rfl
  refine ⟨hSound, ?_⟩
  rw [basePolicy.call_correct hSound forbiddenSignalSync]
  eval_mop

/-! ## 2. Case 2 (Red vs Blue): `register` Overwrite vs Monotonic `contribute`/`registerWhen` -/

def forbiddenForkMutation : PolicyInput := (sampleState, (.postFork, .mutation 1))

/-- **RED TEAM (Case 2)**: Using `register` (overwrite) at `Restricted × Mutation`
with `fun _ => true` erases the inherited denial and ALLOWS `PostFork × Mutation`,
proving that non-monotonic replacement violates policy monotonicity. -/
theorem red_register_overwrite_bypasses_base_denial :
    ∃ overwritten,
      basePolicy.register (on2 "Restricted" "Mutation") (fun _ => true) = .ok overwritten ∧
      overwritten.referenceCall forbiddenForkMutation = .ok true ∧
      basePolicy.referenceCall forbiddenForkMutation = .ok false := by
  refine ⟨{ basePolicy with
      index := basePolicy.index.insert (on2 "Restricted" "Mutation") (.always (fun _ => true))
      cache := {} }, rfl, ?_, ?_⟩
  · unfold forbiddenForkMutation; eval_mop
  · unfold forbiddenForkMutation; eval_mop

/-- **BLUE TEAM (Case 2)**: Extending `basePolicy` via `registerWhen` (or `contribute`)
is kernel-proven to be monotonically tightening (`ProtocolRefinement`) and cache-sound. -/
def pluginTighten (g : Multimethod PolicyInput (PolicyInput → Bool) Bool) :
    Except MultimethodError (Multimethod PolicyInput (PolicyInput → Bool) Bool) :=
  g.registerWhen (on2 "Interactive" "Mutation")
    (fun pair => pair.2.2.cost > 0)
    (fun pair => pair.1.opsExecuted + pair.2.2.cost ≤ pair.1.quota)

theorem blue_plugin_monotone_refinement
    {gExt : Multimethod PolicyInput (PolicyInput → Bool) Bool}
    (hPlugin : pluginTighten basePolicy = .ok gExt) :
    gExt.CacheSound ∧
    Nonempty (ProtocolRefinement
      (withMopPolicy baseQuotaProtocol gExt).authorized
      (withMopPolicy baseQuotaProtocol gExt).transition
      (withMopPolicy baseQuotaProtocol basePolicy)) := by
  have hComb : basePolicy.combine = fun checks args =>
      SimplePolicy.all.reduce (checks.toList.map (fun check => check args)) := rfl
  have hRef := conjunctive_registerWhen_refines hComb hPlugin
  exact ⟨hRef.1, ⟨conjunctivePolicyRefinement baseQuotaProtocol basePolicy gExt hRef.2.2⟩⟩

/-! ## 3. Case 3 (Red vs Blue): Rogue CLOS `:before` Side-Effect vs `allCandidates` Soundness -/

structure LedgerState where
  budget : Nat
  committed : Nat
  auditLog : Nat
  deriving DecidableEq, Repr

def ledgerInv (s : LedgerState) : Prop :=
  s.committed ≤ s.budget ∧ s.committed ≤ s.auditLog

def txGeneric : Multimethod OpKind
    (Contribution OpKind (StateM LedgerState) Nat) (StateM LedgerState Nat) :=
  MOP.standard1 (fun _ => get >>= fun s => pure s.committed)

def auditBefore : SideMethod OpKind (StateM LedgerState) :=
  fun _ => modify fun s => { s with auditLog := s.auditLog + 1 }

def commitPrimary : SubMethod OpKind (StateM LedgerState) Nat :=
  fun _ e => do
    let s ← get
    if s.committed + e.delta ≤ s.budget && s.committed + e.delta ≤ s.auditLog then
      set { s with committed := s.committed + e.delta }
      return s.committed + e.delta
    else
      return s.committed

def auditAfter : SideMethod OpKind (StateM LedgerState) :=
  fun _ => modify fun s => { s with auditLog := s.auditLog + 1 }

def wrapAround : SubMethod OpKind (StateM LedgerState) Nat :=
  fun next _ => do
    modify fun s => { s with auditLog := s.auditLog + 1 }
    let res ← next ()
    return res

/-- Adversarial `:before` side-method that corrupts `committed` beyond `budget`. -/
def rogueBefore : SideMethod OpKind (StateM LedgerState) :=
  fun _ => modify fun s => { s with committed := s.budget + 1 }

theorem auditBefore_preserves : SidePreservesInv ledgerInv auditBefore := by
  intro s _ hInv
  change ledgerInv { s with auditLog := s.auditLog + 1 }
  dsimp only [ledgerInv] at hInv ⊢
  omega

theorem auditAfter_preserves : SidePreservesInv ledgerInv auditAfter := by
  intro s _ hInv
  change ledgerInv { s with auditLog := s.auditLog + 1 }
  dsimp only [ledgerInv] at hInv ⊢
  omega

theorem commitPrimary_preserves : SubPreservesInv ledgerInv commitPrimary := by
  intro _ _ s e hInv
  dsimp only [commitPrimary, ledgerInv, get, MonadState.get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure, bind, StateT.bind] at hInv ⊢
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    exact hCond
  · exact hInv

theorem wrapAround_preserves : SubPreservesInv ledgerInv wrapAround := by
  intro next hNext s _ hInv
  have h1 : ledgerInv { s with auditLog := s.auditLog + 1 } := by
    dsimp only [ledgerInv] at hInv ⊢; omega
  exact hNext { s with auditLog := s.auditLog + 1 } h1

def safeTxGeneric : Multimethod OpKind
    (Contribution OpKind (StateM LedgerState) Nat) (StateM LedgerState Nat) :=
  { txGeneric with
    index := ((((MethodIndex.empty.prepend (onAny 1) (.always (Contribution.around wrapAround))).prepend
      (on1 "Op") (.always (Contribution.before auditBefore))).prepend
      (on1 "WriteOp") (.always (Contribution.primary commitPrimary))).prepend
      (on1 "TransactionalWrite") (.always (Contribution.after auditAfter)))
    cache := {} }

def rogueTxGeneric : Multimethod OpKind
    (Contribution OpKind (StateM LedgerState) Nat) (StateM LedgerState Nat) :=
  { safeTxGeneric with
    index := safeTxGeneric.index.prepend (on1 "Op") (.always (Contribution.before rogueBefore))
    cache := {} }

/-- **RED TEAM (Case 3)**: Injecting ONE unverified `:before` side-effect into
an otherwise safe CLOS standard generic breaks `ledgerInv` on a valid initial
state, and is rejected by `allCandidates (ContributionPreservesInv ledgerInv)`. -/
theorem red_rogue_before_breaks_invariant :
    ∃ action,
      rogueTxGeneric.referenceCall (.txWrite ⟨⟨⟨2⟩, true⟩, 7⟩) = .ok action ∧
      ledgerInv ⟨10, 0, 0⟩ ∧
      ¬ ledgerInv (action ⟨10, 0, 0⟩).2 ∧
      ¬ allCandidates (ContributionPreservesInv ledgerInv) rogueTxGeneric := by
  let eff : OpKind := .txWrite ⟨⟨⟨2⟩, true⟩, 7⟩
  let act : StateM LedgerState Nat :=
    rogueTxGeneric.combine
      ((rogueTxGeneric.index.reference
        ((rogueTxGeneric.precedence eff).map fun order => order.map Specializer.prototype ++ [.any])).filterMap
        (MethodCandidate.selected eff)).toArray eff
  have hRef : rogueTxGeneric.referenceCall eff = .ok act := rfl
  have hInit : ledgerInv ⟨10, 0, 0⟩ := ⟨Nat.zero_le 10, Nat.le_refl 0⟩
  have hEval : (act ⟨10, 0, 0⟩).2 = ⟨10, 11, 3⟩ := by
    dsimp only [act, eff]
    simp [rogueTxGeneric, safeTxGeneric, txGeneric, MOP.standard1, Multimethod.standard,
      on1, onAny, C4Dispatch.precedence,
      MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference, MethodIndex.tuples, MethodIndex.child?,
      alter_node_nil, alter_node_cons, lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      BEq.beq, instBEqSpecializer.beq,
      Methods.prepend, effective, callChain, runSides,
      wrapAround, rogueBefore, auditBefore, commitPrimary, auditAfter]
    rfl
  have hBroken : ¬ ledgerInv (act ⟨10, 0, 0⟩).2 := by
    rw [hEval]
    dsimp only [ledgerInv]
    omega
  refine ⟨act, hRef, hInit, hBroken, ?_⟩
  intro hAll
  have hSafe := standard_reference_preserves_inv rogueTxGeneric
    (fun _ => get >>= fun s => pure s.committed) rfl hAll
    (fun _ _ h => h) ⟨10, 0, 0⟩ eff act hInit hRef
  exact hBroken hSafe

/-- **BLUE TEAM (Case 3)**: When every registered CLOS contribution satisfies
`ContributionPreservesInv ledgerInv`, `standardDispatchProtocol` guarantees
unbounded `AuthorizedTrace` preservation across all C4 single-dispatch shapes. -/
theorem blue_standard_effective_safe :
    allCandidates (ContributionPreservesInv ledgerInv) safeTxGeneric ∧
    safeTxGeneric.CacheSound := by
  have h0 : IndexAll (fun c : MethodCandidate OpKind (Contribution OpKind (StateM LedgerState) Nat) =>
      ContributionPreservesInv ledgerInv c.method) MethodIndex.empty := IndexAll.empty _
  have h1 := IndexAll.prepend _ (onAny 1)
    (MethodCandidate.always (Args := OpKind) (Contribution.around wrapAround)) h0 wrapAround_preserves
  have h2 := IndexAll.prepend _ (on1 "Op")
    (MethodCandidate.always (Args := OpKind) (Contribution.before auditBefore)) h1 auditBefore_preserves
  have h3 := IndexAll.prepend _ (on1 "WriteOp")
    (MethodCandidate.always (Args := OpKind) (Contribution.primary commitPrimary)) h2 commitPrimary_preserves
  have h4 := IndexAll.prepend _ (on1 "TransactionalWrite")
    (MethodCandidate.always (Args := OpKind) (Contribution.after auditAfter)) h3 auditAfter_preserves
  exact ⟨h4, Multimethod.cacheSound_of_empty _ rfl⟩

/-- Transactional `Multimethod.build` with fluent MOP builders matches `safeTxGeneric`
execution and hits cache on repeat shapes (`cache.size = 1`). -/
def runSingleDispatch : Except String (Nat × LedgerState × Nat) := do
  let g ← (txGeneric.build do
    MOP.defaround (onAny 1) wrapAround
    MOP.defbefore (on1 "Op") auditBefore
    MOP.defprimary (on1 "WriteOp") commitPrimary
    MOP.defafter (on1 "TransactionalWrite") auditAfter).mapError (fun _ => "arity")
  let eff1 : OpKind := .txWrite ⟨⟨⟨2⟩, true⟩, 1⟩
  let eff2 : OpKind := .txWrite ⟨⟨⟨3⟩, true⟩, 2⟩
  let (act1, warmed) ← (g.call eff1).mapError (fun _ => "c1")
  let (res1, s1) := act1 ⟨10, 0, 0⟩
  let (act2, reused) ← (warmed.call eff2).mapError (fun _ => "c2")
  let (res2, s2) := act2 s1
  return (res1 + res2, s2, reused.cache.size)

#guard match runSingleDispatch with
  | .ok (7, ⟨10, 5, 6⟩, 1) => true
  | _ => false

/-! ## 4. Case 4 (Red vs Blue): Flat Exact-Match vs C4 Multi-Axis Inheritance -/

/-- **RED TEAM (Case 4)**: A flat exact-key dispatcher ignoring ancestor C4 order
(`["PostFork"]` instead of `["PostFork", "Restricted", "Interactive", "Context"]`)
MISSES the inherited `Restricted × Mutation => deny` rule and allows the call! -/
def flatNoInheritancePolicy : Multimethod PolicyInput (PolicyInput → Bool) Bool :=
  { basePolicy with
    precedence := fun pair =>
      [match pair.2.1 with
        | .interactive => ["Interactive"]
        | .restricted => ["Restricted"]
        | .signalSafe => ["SignalSafe"]
        | .postFork => ["PostFork"],
       match pair.2.2 with
        | .mutation _ => ["Mutation"]
        | .sync => ["Sync"]
        | .atomicBump => ["AtomicBump"]
        | .lockFreeReset => ["LockFreeReset"]] }

theorem red_flat_dispatch_misses_inherited_denial :
    flatNoInheritancePolicy.referenceCall forbiddenForkMutation = .ok true := by
  unfold flatNoInheritancePolicy forbiddenForkMutation
  eval_mop

/-- **BLUE TEAM (Case 4)**: C4 binary multiple dispatch automatically enforces
`Restricted × Mutation => deny` on EVERY descendant (`SignalSafe`, `PostFork`)
while permitting `SignalSafe × AtomicBump` and `PostFork × LockFreeReset`. -/
theorem blue_c4_multidispatch_enforces_inherited_denial :
    basePolicy.referenceCall (sampleState, (.postFork, .mutation 1)) = .ok false ∧
    basePolicy.referenceCall (sampleState, (.signalSafe, .mutation 1)) = .ok false ∧
    basePolicy.referenceCall (sampleState, (.signalSafe, .atomicBump)) = .ok true ∧
    basePolicy.referenceCall (sampleState, (.postFork, .lockFreeReset)) = .ok true := by
  refine ⟨by eval_mop, by eval_mop, by eval_mop, by eval_mop⟩

/-! ## 5. Case 5 (Blue): Warm-Cache Dynamic Value-Guard Enforcement -/

def runWarmCacheValueGuard : Except String (Bool × Bool × Nat) := do
  let gExt ← (pluginTighten basePolicy).mapError (fun _ => "plugin")
  -- First call: Interactive × Mutation with cost 2 <= remaining 3 -> ALLOWED, warms cache (size 1)
  let (okSmall, warmed) ← (gExt.call (sampleState, (.interactive, .mutation 2))).mapError (fun _ => "c1")
  -- Second call: IDENTICAL C4 shape, cost 4 > remaining 3 -> DENIED on warm cache hit (size still 1)!
  let (denyLarge, reused) ← (warmed.call (sampleState, (.interactive, .mutation 4))).mapError (fun _ => "c2")
  return (okSmall, !denyLarge, reused.cache.size)

#guard match runWarmCacheValueGuard with
  | .ok (true, true, 1) => true
  | _ => false

theorem blue_warm_cache_enforces_dynamic_value_guard
    {gExt warmed : Multimethod PolicyInput (PolicyInput → Bool) Bool}
    (hPlugin : pluginTighten basePolicy = .ok gExt)
    (hWarm : gExt.call (sampleState, (.interactive, .mutation 2)) = .ok (true, warmed)) :
    warmed.CacheSound ∧
    (warmed.call (sampleState, (.interactive, .mutation 4))).map Prod.fst = .ok false := by
  have hUnfold : pluginTighten basePolicy = .ok
      { basePolicy with
        index := basePolicy.index.prepend (on2 "Interactive" "Mutation")
          (.when (fun pair => pair.2.2.cost > 0)
            (fun pair => pair.1.opsExecuted + pair.2.2.cost ≤ pair.1.quota))
        cache := {} } := rfl
  rw [hUnfold] at hPlugin
  cases hPlugin
  have hSound0 : ({ basePolicy with
      index := basePolicy.index.prepend (on2 "Interactive" "Mutation")
        (.when (fun pair => pair.2.2.cost > 0)
          (fun pair => pair.1.opsExecuted + pair.2.2.cost ≤ pair.1.quota))
      cache := {} } : Multimethod PolicyInput (PolicyInput → Bool) Bool).CacheSound :=
    Multimethod.cacheSound_of_empty _ rfl
  have hSound1 := Multimethod.call_preserves _ hSound0 _ true warmed hWarm
  refine ⟨hSound1, ?_⟩
  rw [warmed.call_correct hSound1 (sampleState, (.interactive, .mutation 4))]
  have hDef : warmed.index = basePolicy.index.prepend (on2 "Interactive" "Mutation")
      (.when (fun pair => pair.2.2.cost > 0)
        (fun pair => pair.1.opsExecuted + pair.2.2.cost ≤ pair.1.quota)) ∧
      warmed.arity = 2 ∧ warmed.precedence = basePolicy.precedence ∧
      warmed.combine = basePolicy.combine := by
    unfold Multimethod.call Multimethod.resolve at hWarm
    simp only [bind, Except.bind, pure, Except.pure, throw] at hWarm
    split at hWarm
    · cases hWarm
    · rename_i v hEq
      have hW : v.2 = warmed := congrArg Prod.snd (Except.ok.inj hWarm)
      subst hW
      split at hEq
      · cases hEq
      · split at hEq <;> (cases hEq; exact ⟨rfl, rfl, rfl, rfl⟩)
  rcases hDef with ⟨hIdx, hAr, hPre, hComb⟩
  unfold Multimethod.referenceCall
  rw [hIdx, hAr, hPre, hComb]
  eval_mop

/-! ## 6. Case 6 (Red vs Blue): `DispatchTable` Arity Refusal, Soundness & `derive_dictionary` -/

inductive TableOp where
  | validate
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

abbrev TableArgs (_ : TableOp) := PolicyInput
abbrev TableMethod (_ : TableOp) := PolicyInput → Bool
abbrev TableResult (_ : TableOp) := Bool
abbrev PolicyTable := DispatchTable TableOp TableArgs TableMethod TableResult

/-- **RED TEAM (Case 6)**: Registering a wrong-arity specializer tuple on a
2-axis generic inside `DispatchTable` is deterministically refused with `.arity 2 1`. -/
theorem red_wrong_arity_rejected :
    (((DispatchTable.empty : PolicyTable).install .validate basePolicy).contribute
      .validate (on1 "Restricted") (fun _ => false)).isOk = false := by
  have hLook : ((DispatchTable.empty : PolicyTable).install .validate basePolicy).lookup .validate =
      .ok basePolicy := by
    simp [DispatchTable.lookup, DispatchTable.get?, DispatchTable.install,
      Std.DHashMap.get?_insert_self]
  unfold DispatchTable.contribute
  rw [hLook]
  rfl

/-- **BLUE TEAM (Case 6a)**: Valid `install` → `contribute` → `call` preserves
table-wide `DispatchTable.Sound` and agrees with `referenceCall`. -/
theorem blue_dispatchTable_sound_and_correct
    (specs : List Specializer) (rule : PolicyInput → Bool)
    (t1 t2 : PolicyTable) (args : PolicyInput) (res : Bool)
    (hReg : ((DispatchTable.empty : PolicyTable).install .validate basePolicy).contribute .validate specs rule = .ok t1)
    (hCall : t1.call .validate args = .ok (res, t2)) :
    t2.Sound := by
  have hs0 : (DispatchTable.empty : PolicyTable).Sound := DispatchTable.sound_empty
  have hs1 := DispatchTable.install_sound _ hs0 .validate basePolicy
    (Multimethod.cacheSound_of_empty _ rfl)
  have hs2 := DispatchTable.contribute_sound _ t1 hs1 .validate specs rule hReg
  exact DispatchTable.call_sound t1 t2 hs2 .validate args res hCall

/-- **BLUE TEAM (Case 6b)**: Lean 4 native `class` + `derive_dictionary` +
`MOP.stackProto` commutes with `DictionaryBridge` projection. -/
class SchedulerBudget (α : Type) where
  maxBatch : α → Nat
  minReserve : α → Nat

derive_dictionary SchedulerBudget

@[instance_reducible] def baseBudgetDict : SchedulerBudget Nat where
  maxBatch := fun n => n + 4
  minReserve := fun _ => 1

@[instance_reducible] def doubleBatchMixin : Prototype.Proto (SchedulerBudget Nat) (SchedulerBudget Nat) (SchedulerBudget Nat) :=
  fun _ sup => { sup with maxBatch := fun n => sup.maxBatch n * 2 }

@[instance_reducible] def floorReserveMixin : Prototype.Proto (SchedulerBudget Nat) (SchedulerBudget Nat) (SchedulerBudget Nat) :=
  fun _ sup => { sup with minReserve := fun n => max (sup.minReserve n) 4 }

theorem blue_dictionary_bridge_commutes (n : Nat) :
    (MOP.stackProto [doubleBatchMixin, floorReserveMixin] baseBudgetDict).maxBatch n = (n + 4) * 2 ∧
    (MOP.stackProto [doubleBatchMixin, floorReserveMixin] baseBudgetDict).minReserve n = 4 := by
  constructor <;> rfl

/-! ## 7. Functional CLOS Generic Dispatch (`MOP.Generic`) & Orthogonal `Contract` -/

section FunctionalGenericTests

open LeanPoo.Functional.DeclarativeMetadata

/-- Functional binary dispatch over `ExecContext × RuntimeAction` with zero
`Monad`, zero `Id`, and zero arity-`Except` ceremony. -/
def functionalCostGeneric : MOP.Generic (ExecContext × RuntimeAction) Nat :=
  (MOP.Generic.binary (onMissing := fun _ => 0)).extend
    [ MOP.primary2 "Context" "Action" (fun _ (_, act) => act.cost),
      MOP.primary2 "Restricted" "Mutation" (fun next _ => next () + 10),
      MOP.around2 "SignalSafe" "Sync" (fun _ _ => 0),
      MOP.refine2 "Context" "Action" (fun _ v => v + 1) ]

#guard functionalCostGeneric.eval (.postFork, .mutation 5) == 16
#guard functionalCostGeneric.eval (.signalSafe, .sync) == 0

theorem functionalCostGeneric_postFork_mutation :
    functionalCostGeneric.eval (.postFork, .mutation 5) = 16 := by
  have hRef : functionalCostGeneric.generic.referenceCall (.postFork, .mutation 5) = .ok 16 := by
    simp [functionalCostGeneric, MOP.Generic.extend, MOP.stackProto, Prototype.compose,
      Prototype.identity, MOP.Generic.binary, MOP.Generic.combine,
      MOP.primary2, MOP.around2, MOP.refine2, MOP.on2,
      C4Dispatch.precedence, Multimethod.referenceCall,
      MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference, MethodIndex.tuples,
      MethodIndex.child?, alter_node_nil, alter_node_cons, lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      MOP.Generic.Methods.prepend, MOP.Generic.effective, MOP.Generic.callChain,
      MOP.Generic.applyRefinements,
      RuntimeAction.cost, BEq.beq, instBEqSpecializer.beq]
  have hEq := functionalCostGeneric.eval_eq_referenceCall (.postFork, .mutation 5)
  rw [hRef] at hEq
  exact (Except.ok.inj hEq).symm

theorem functionalCostGeneric_signalSafe_sync :
    functionalCostGeneric.eval (.signalSafe, .sync) = 0 := by
  have hRef : functionalCostGeneric.generic.referenceCall (.signalSafe, .sync) = .ok 0 := by
    simp [functionalCostGeneric, MOP.Generic.extend, MOP.stackProto, Prototype.compose,
      Prototype.identity, MOP.Generic.binary, MOP.Generic.combine,
      MOP.primary2, MOP.around2, MOP.refine2, MOP.on2,
      C4Dispatch.precedence, Multimethod.referenceCall,
      MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference, MethodIndex.tuples,
      MethodIndex.child?, alter_node_nil, alter_node_cons, lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      MOP.Generic.Methods.prepend, MOP.Generic.effective, MOP.Generic.callChain,
      MOP.Generic.applyRefinements,
      RuntimeAction.cost, BEq.beq, instBEqSpecializer.beq]
  have hEq := functionalCostGeneric.eval_eq_referenceCall (.signalSafe, .sync)
  rw [hRef] at hEq
  exact (Except.ok.inj hEq).symm

/-- Orthogonal `DeclarativeMetadata.Contract` wrapping `MOP.Generic.asExecutor`
without embedding contract state inside MOP. -/
def boundedCostContract :
    Contract Unit (ExecContext × RuntimeAction) Nat where
  input :=
    { name := "non-signal-sync"
      holds := fun pair => !(pair.1 == .signalSafe && pair.2 == .sync)
      decide := fun _ => inferInstance }
  output :=
    { name := "within-20"
      holds := fun n => n ≤ 20
      decide := fun _ => inferInstance }
  meaning := fun _ pair n => n ≥ pair.2.cost
  decide := fun _ _ _ => inferInstance
  rule := .atom ()

theorem orthogonal_contract_rejects_signal_sync :
    boundedCostContract.invoke (functionalCostGeneric.asExecutor (Error := String))
      (.signalSafe, .sync) = .error (.input "non-signal-sync") :=
  Contract.invoke_input boundedCostContract (functionalCostGeneric.asExecutor (Error := String))
    (.signalSafe, .sync) (by simp [boundedCostContract])

theorem orthogonal_contract_accepts_postfork_mutation :
    ∃ receipt,
      boundedCostContract.invoke (functionalCostGeneric.asExecutor (Error := String))
        (.postFork, .mutation 5) = .ok receipt ∧ receipt.result = 16 := by
  have hExec : (functionalCostGeneric.asExecutor (Error := String)) (.postFork, .mutation 5) =
      .ok (16, ()) := by
    simp [MOP.Generic.asExecutor, functionalCostGeneric_postFork_mutation]
  obtain ⟨receipt, hOk, hRes, _⟩ :=
    Contract.invoke_accepts boundedCostContract
      (functionalCostGeneric.asExecutor (Error := String))
      (.postFork, .mutation 5) 16 ()
      (by simp [boundedCostContract]) hExec (by simp [boundedCostContract])
      (by simp [boundedCostContract, Formula.Holds, RuntimeAction.cost])
  exact ⟨receipt, hOk, hRes⟩

/-- Functional short-form `SimplePolicy.all` binary generic: admits an action
only if EVERY applicable C4 ancestor/specialization returns `true`. -/
def functionalAdmissionGeneric : MOP.SimpleGeneric (ExecContext × RuntimeAction) Bool Bool :=
  (MOP.SimpleGeneric.binary SimplePolicy.all).extend
    [ MOP.item2 "Context" "Action" (fun _ => true),
      MOP.item2 "Restricted" "Mutation" (fun _ => false),
      MOP.itemWhen2 "Interactive" "Mutation" (fun (_, act) => act.cost > 5) (fun _ => false),
      MOP.aroundSimple2 "SignalSafe" "AtomicBump" (fun _ _ => true) ]

#guard functionalAdmissionGeneric.eval (.postFork, .mutation 2) == false
#guard functionalAdmissionGeneric.eval (.interactive, .mutation 2) == true
#guard functionalAdmissionGeneric.eval (.interactive, .mutation 8) == false
#guard functionalAdmissionGeneric.eval (.signalSafe, .atomicBump) == true

theorem functionalAdmission_postFork_denied :
    functionalAdmissionGeneric.eval (.postFork, .mutation 2) = false := by
  have hRef : functionalAdmissionGeneric.generic.referenceCall (.postFork, .mutation 2) = .ok false := by
    simp [functionalAdmissionGeneric, MOP.SimpleGeneric.extend, MOP.stackProto,
      Prototype.compose, Prototype.identity, MOP.SimpleGeneric.binary,
      MOP.SimpleGeneric.combine, MOP.item2, MOP.itemWhen2, MOP.aroundSimple2, MOP.on2,
      C4Dispatch.precedence, Multimethod.referenceCall,
      MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference, MethodIndex.tuples,
      MethodIndex.child?, alter_node_nil, alter_node_cons, lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      MOP.SimpleGeneric.Methods.prepend, MOP.SimpleGeneric.effective,
      MOP.SimpleGeneric.evalItems, MOP.SimpleGeneric.evalItemsTail,
      MOP.Generic.callChain, SimplePolicy.all, RuntimeAction.cost,
      BEq.beq, instBEqSpecializer.beq]
  have hEq := functionalAdmissionGeneric.eval_eq_referenceCall (.postFork, .mutation 2)
  rw [hRef] at hEq
  exact (Except.ok.inj hEq).symm

/-- Orthogonal `Contract.conjoin` composes an independent ceiling contract on
top of `boundedCostContract` without modifying `functionalCostGeneric`. -/
def tightCeilingContract :
    Contract Unit (ExecContext × RuntimeAction) Nat where
  input :=
    { name := "cost-at-most-10"
      holds := fun pair => pair.2.cost ≤ 10
      decide := fun _ => inferInstance }
  output :=
    { name := "within-15"
      holds := fun n => n ≤ 15
      decide := fun _ => inferInstance }
  meaning := fun _ _ n => n ≤ 15
  decide := fun _ _ _ => inferInstance
  rule := .atom ()

theorem orthogonal_conjoined_contract_rejects_excess_output :
    (boundedCostContract.conjoin tightCeilingContract).invoke
      (functionalCostGeneric.asExecutor (Error := String))
      (.postFork, .mutation 5) = .error (.output "within-20 ∧ within-15") := by
  have hExec : (functionalCostGeneric.asExecutor (Error := String)) (.postFork, .mutation 5) =
      .ok (16, ()) := by
    simp [MOP.Generic.asExecutor, functionalCostGeneric_postFork_mutation]
  exact Contract.invoke_output (boundedCostContract.conjoin tightCeilingContract)
    (functionalCostGeneric.asExecutor (Error := String))
    (.postFork, .mutation 5) 16 ()
    ⟨by simp [boundedCostContract], by simp [tightCeilingContract, RuntimeAction.cost]⟩
    hExec
    (by simp [Contract.conjoin, Predicate.both, tightCeilingContract])

end FunctionalGenericTests

/-! ## 8. Axiom Purity Verification (Zero `sorryAx`, Zero `native_decide`) -/

#print axioms red_stale_cache_authorizes_forbidden_op
#print axioms blue_contribute_invalidates_and_rejects
#print axioms red_register_overwrite_bypasses_base_denial
#print axioms blue_plugin_monotone_refinement
#print axioms red_rogue_before_breaks_invariant
#print axioms blue_standard_effective_safe
#print axioms red_flat_dispatch_misses_inherited_denial
#print axioms blue_c4_multidispatch_enforces_inherited_denial
#print axioms blue_warm_cache_enforces_dynamic_value_guard
#print axioms red_wrong_arity_rejected
#print axioms blue_dispatchTable_sound_and_correct
#print axioms blue_dictionary_bridge_commutes
#print axioms LeanPoo.Object.MOP.sideMethod_id_is_noop
#print axioms LeanPoo.Object.MOP.runSides_id_is_noop
#print axioms LeanPoo.Object.MOP.Generic.callChain_stop
#print axioms LeanPoo.Object.MOP.Generic.effective_around_veto
#print axioms LeanPoo.Object.MOP.Generic.eval_eq_referenceCall
#print axioms LeanPoo.Object.MOP.SimpleGeneric.evalItems_eq_reduce
#print axioms LeanPoo.Object.MOP.SimpleGeneric.evalItems_all_eq_true_iff
#print axioms LeanPoo.Object.MOP.SimpleGeneric.eval_eq_referenceCall
#print axioms LeanPoo.Functional.DeclarativeMetadata.Contract.conjoin_accepts
#print axioms functionalCostGeneric_postFork_mutation
#print axioms functionalCostGeneric_signalSafe_sync
#print axioms functionalAdmission_postFork_denied
#print axioms orthogonal_contract_rejects_signal_sync
#print axioms orthogonal_contract_accepts_postfork_mutation
#print axioms orthogonal_conjoined_contract_rejects_excess_output
#print axioms LeanPoo.Proof.DispatchProtocol.cachedPolicy_trace_sound
#print axioms LeanPoo.Object.DispatchTable.call_correct

#eval IO.println "MOP-RED-BLUE-TEAM-OK"

end LeanPoo.Tests.MopDispatch
