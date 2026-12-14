import LeanPoo.Proof.Protocol
import LeanPoo.Proof.Refinement
import LeanPoo.Proof.Registry

/-!
Complex real-world concurrency & systems verification scenarios exercising:
- `LeanPoo.Proof.Protocol` (record-style `derive_dictionary` protocols,
  guard/invariant mixins, `DictionaryBridge` commutation, independent products).
- `LeanPoo.Proof.Refinement` (stuttering-or-step forward simulations, concrete
  resource handle and full-duplex channel refinements, transitive 2-hop
  refinement `TrackedHandle → Handle → OwnershipTransfer`, and product refinements).
- `LeanPoo.Proof.Registry` (4-subsystem certified `ProofObject` single-key
  `Patch.set` and multi-key batch `Patch.setMany` certificate reuse).
-/

namespace LeanPoo.Tests.ProtocolRefinement

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Prototype

/-! ## 1. Reusable Abstract Architectural Protocols -/

structure OwnershipState where
  live : Bool
  owner : Option Nat
  releases : Nat
  doubleRelease : Bool
  deriving DecidableEq, Repr

inductive OwnershipEffect where
  | claim (actor : Nat)
  | release (actor : Nat)
  deriving DecidableEq, Repr

def ownershipStep (s : OwnershipState) : OwnershipEffect → OwnershipState
  | .claim actor =>
      if s.live && s.owner.isNone then
        { s with owner := some actor }
      else s
  | .release actor =>
      if s.live && s.owner == some actor then
        { s with live := false, owner := none, releases := s.releases + 1 }
      else s

def ownershipInv (s : OwnershipState) : Prop :=
  (s.live = true → s.releases = 0) ∧
  (s.live = false → s.releases = 1 ∧ s.owner = none) ∧
  s.releases ≤ 1 ∧ s.doubleRelease = false

@[instance_reducible] def ownershipProtocol : Protocol OwnershipState OwnershipEffect where
  inv := ownershipInv
  authorized := fun s e =>
    match e with
    | .claim _ => s.live = true ∧ s.owner = none
    | .release actor => s.live = true ∧ s.owner = some actor
  transition := fun s e s' => s' = ownershipStep s e
  step_sound := by
    intro s e s' ⟨hLive, hDead, hRel, hNoDbl⟩ hAuth hTr
    subst hTr
    cases e with
    | claim actor =>
        rcases hAuth with ⟨hL, hNone⟩
        simp only [ownershipStep, hL, hNone, Option.isNone_none, Bool.and_self, ite_true]
        refine ⟨fun _ => hLive hL, (fun h => by cases h), hRel, hNoDbl⟩
    | release actor =>
        rcases hAuth with ⟨hL, hOwn⟩
        have hZero : s.releases = 0 := hLive hL
        simp only [ownershipStep, hL, hOwn, beq_self_eq_true, Bool.and_self, ite_true]
        dsimp only [ownershipInv]
        refine ⟨(fun h => by cases h), (fun _ => ⟨by omega, rfl⟩), by omega, hNoDbl⟩

/-- Negative control: once released (`live = false`), a second release is never authorized. -/
theorem released_cannot_authorize_second_release (s : OwnershipState) (actor : Nat)
    (hDead : s.live = false) :
    ¬ ownershipProtocol.authorized s (.release actor) := by
  intro ⟨hLive, _⟩
  cases hDead.symm.trans hLive

structure RefcountState where
  refs : Nat
  freed : Bool
  useAfterFree : Bool
  doubleFree : Bool
  deriving DecidableEq, Repr

inductive RefcountEffect where
  | acquire
  | release
  | use
  deriving DecidableEq, Repr

def refcountStep (s : RefcountState) : RefcountEffect → RefcountState
  | .acquire =>
      if !s.freed && s.refs > 0 then { s with refs := s.refs + 1 } else s
  | .release =>
      if !s.freed && s.refs > 0 then
        if s.refs == 1 then { s with refs := 0, freed := true }
        else { s with refs := s.refs - 1 }
      else s
  | .use => s

def refcountInv (s : RefcountState) : Prop :=
  s.useAfterFree = false ∧
  s.doubleFree = false ∧
  (s.freed = true ↔ s.refs = 0)

@[instance_reducible] def refcountProtocol : Protocol RefcountState RefcountEffect where
  inv := refcountInv
  authorized := fun s e =>
    match e with
    | .acquire | .release | .use => s.freed = false ∧ s.refs > 0
  transition := fun s e s' => s' = refcountStep s e
  step_sound := by
    intro s e s' ⟨hUaf, hDbl, hIff⟩ hAuth hTr
    subst hTr
    cases e with
    | acquire =>
        rcases hAuth with ⟨hF, hPos⟩
        have hGt : decide (0 < s.refs) = true := decide_eq_true hPos
        simp only [refcountStep, hF, Bool.not_false, Bool.true_and, gt_iff_lt, hGt, ite_true]
        refine ⟨hUaf, hDbl, ?_⟩
        constructor
        · intro h; cases h
        · intro h; dsimp only at h; omega
    | release =>
        rcases hAuth with ⟨hF, hPos⟩
        have hGt : decide (0 < s.refs) = true := decide_eq_true hPos
        simp only [refcountStep, hF, Bool.not_false, Bool.true_and, gt_iff_lt, hGt, ite_true]
        by_cases hOne : s.refs = 1
        · simp [refcountInv, hOne, hUaf, hDbl]
        · have hNe : (s.refs == 1) = false := beq_false_of_ne hOne
          simp only [hNe, Bool.false_eq_true, ite_false]
          refine ⟨hUaf, hDbl, ?_⟩
          constructor
          · intro h; cases h
          · intro h; dsimp only at h; omega
    | use =>
        exact ⟨hUaf, hDbl, hIff⟩

inductive PubPhase where
  | uninit | initializing | ready
  deriving DecidableEq, Repr

structure PublicationState where
  phase : PubPhase
  wasReady : Bool
  deriving DecidableEq, Repr

inductive PublicationEffect where
  | beginInit | commitReady | rollbackInit
  deriving DecidableEq, Repr

def publicationStep (s : PublicationState) : PublicationEffect → PublicationState
  | .beginInit =>
      if s.phase == .uninit then { s with phase := .initializing } else s
  | .commitReady =>
      if s.phase == .initializing then { phase := .ready, wasReady := true } else s
  | .rollbackInit =>
      if s.phase == .initializing then { s with phase := .uninit } else s

def publicationInv (s : PublicationState) : Prop :=
  s.wasReady = true → s.phase = .ready

@[instance_reducible] def publicationProtocol : Protocol PublicationState PublicationEffect where
  inv := publicationInv
  authorized := fun s e =>
    match e with
    | .beginInit => s.phase = .uninit
    | .commitReady | .rollbackInit => s.phase = .initializing
  transition := fun s e s' => s' = publicationStep s e
  step_sound := by
    intro s e s' hInv hAuth hTr
    subst hTr
    cases e with
    | beginInit =>
        simp only [publicationStep, hAuth, beq_self_eq_true, ite_true]
        intro hW
        have := hInv hW
        rw [hAuth] at this; cases this
    | commitReady =>
        simp [publicationStep, hAuth, publicationInv]
    | rollbackInit =>
        simp only [publicationStep, hAuth, beq_self_eq_true, ite_true]
        intro hW
        have := hInv hW
        rw [hAuth] at this; cases this

/-! ## 2. Concrete Multi-Step Refinements (with Stuttering) -/

structure HandleState where
  active : Bool
  holder : Option Nat
  releaseCount : Nat
  auditReads : Nat
  deriving DecidableEq, Repr

inductive HandleOp where
  | inspect
  | acquireLock (tid : Nat)
  | finalize (tid : Nat)
  deriving DecidableEq, Repr

def handleAuth (s : HandleState) : HandleOp → Prop
  | .inspect => True
  | .acquireLock _ => s.active = true ∧ s.holder = none
  | .finalize tid => s.active = true ∧ s.holder = some tid

def handleStep (s : HandleState) : HandleOp → HandleState
  | .inspect => { s with auditReads := s.auditReads + 1 }
  | .acquireLock tid => { s with holder := some tid }
  | .finalize _ => { s with active := false, holder := none, releaseCount := s.releaseCount + 1 }

def handleRefinement :
    ProtocolRefinement handleAuth (fun s op s' => s' = handleStep s op) ownershipProtocol where
  project := fun s =>
    { live := s.active, owner := s.holder, releases := s.releaseCount, doubleRelease := false }
  sim := by
    intro s op s' _ hAuth hTr
    subst hTr
    cases op with
    | inspect =>
        left; rfl
    | acquireLock tid =>
        right
        rcases hAuth with ⟨hA, hH⟩
        refine ⟨.claim tid, ?_, ?_⟩
        · dsimp [Protocol.authorized, ownershipProtocol]; exact ⟨hA, hH⟩
        · dsimp [Protocol.transition, ownershipProtocol, ownershipStep]
          simp [handleStep, hA, hH]
    | finalize tid =>
        right
        rcases hAuth with ⟨hA, hH⟩
        refine ⟨.release tid, ?_, ?_⟩
        · dsimp [Protocol.authorized, ownershipProtocol]; exact ⟨hA, hH⟩
        · dsimp [Protocol.transition, ownershipProtocol, ownershipStep]
          simp [handleStep, hA, hH]

theorem handle_trace_never_double_releases
    {s0 s1 : HandleState} {tr : List HandleOp}
    (hInit : ownershipInv (handleRefinement.project s0))
    (hTr : AuthorizedTrace handleRefinement.toProtocol.toEffectSystem s0 tr s1) :
    s1.releaseCount ≤ 1 :=
  (handleRefinement.trace_sound hInit hTr).2.2.1

/-! ## 3. Transitive 2-Hop Refinement (`TrackedHandle → Handle → OwnershipTransfer`) -/

structure TrackedHandle where
  inner : HandleState
  seqNo : Nat
  deriving DecidableEq, Repr

inductive TrackedOp where
  | bumpSeq
  | run (op : HandleOp)
  deriving DecidableEq, Repr

def trackedAuth (t : TrackedHandle) : TrackedOp → Prop
  | .bumpSeq => True
  | .run op => handleAuth t.inner op

def trackedStep (t : TrackedHandle) : TrackedOp → TrackedHandle
  | .bumpSeq => { t with seqNo := t.seqNo + 1 }
  | .run op => { inner := handleStep t.inner op, seqNo := t.seqNo + 1 }

def trackedToHandle :
    ProtocolRefinement trackedAuth (fun t op t' => t' = trackedStep t op)
      handleRefinement.toProtocol where
  project := TrackedHandle.inner
  sim := by
    intro t op t' _ hAuth hTr
    subst hTr
    cases op with
    | bumpSeq => left; rfl
    | run op => right; exact ⟨op, hAuth, rfl⟩

def trackedToOwnership :
    ProtocolRefinement trackedAuth (fun t op t' => t' = trackedStep t op) ownershipProtocol :=
  handleRefinement.compose trackedToHandle

theorem tracked_handle_trace_sound
    {t0 t1 : TrackedHandle} {tr : List TrackedOp}
    (hInit : ownershipInv (trackedToOwnership.project t0))
    (hTr : AuthorizedTrace trackedToOwnership.toProtocol.toEffectSystem t0 tr t1) :
    t1.inner.releaseCount ≤ 1 :=
  (trackedToOwnership.trace_sound hInit hTr).2.2.1

/-! ## 4. Full-Duplex Channel Split Refining `refcountProtocol` & Product Refinement -/

structure DuplexState where
  rxOpen : Bool
  txOpen : Bool
  closedCount : Nat
  deriving DecidableEq, Repr

inductive DuplexOp where
  | closeRx
  | closeTx
  | ioActive
  deriving DecidableEq, Repr

def duplexRefs (d : DuplexState) : Nat :=
  (if d.rxOpen then 1 else 0) + (if d.txOpen then 1 else 0)

def duplexAuth (d : DuplexState) : DuplexOp → Prop
  | .closeRx => d.rxOpen = true
  | .closeTx => d.txOpen = true
  | .ioActive => d.rxOpen = true ∨ d.txOpen = true

def duplexStep (d : DuplexState) : DuplexOp → DuplexState
  | .closeRx => { d with rxOpen := false, closedCount := d.closedCount + 1 }
  | .closeTx => { d with txOpen := false, closedCount := d.closedCount + 1 }
  | .ioActive => d

def duplexRefinement :
    ProtocolRefinement duplexAuth (fun d op d' => d' = duplexStep d op) refcountProtocol where
  project := fun d =>
    { refs := duplexRefs d
      freed := (!d.rxOpen) && (!d.txOpen)
      useAfterFree := false
      doubleFree := false }
  sim := by
    intro d op d' _ hAuth hTr
    subst hTr
    cases op with
    | closeRx =>
        dsimp only [duplexAuth] at hAuth
        right
        refine ⟨.release, ?_, ?_⟩
        · dsimp [Protocol.authorized, refcountProtocol, duplexRefs]
          cases d.txOpen <;> simp [hAuth]
        · dsimp [Protocol.transition, refcountProtocol, refcountStep, duplexStep, duplexRefs]
          cases d.txOpen <;> simp [hAuth]
    | closeTx =>
        dsimp only [duplexAuth] at hAuth
        right
        refine ⟨.release, ?_, ?_⟩
        · dsimp [Protocol.authorized, refcountProtocol, duplexRefs]
          cases d.rxOpen <;> simp [hAuth]
        · dsimp [Protocol.transition, refcountProtocol, refcountStep, duplexStep, duplexRefs]
          cases d.rxOpen <;> simp [hAuth]
    | ioActive =>
        left; rfl

/-- Product refinement jointly certifies interleaved `(HandleOp ⊕ DuplexOp)` traces. -/
theorem joint_handle_and_duplex_trace_sound
    {s0 s1 : HandleState × DuplexState} {tr : List (HandleOp ⊕ DuplexOp)}
    (hInit : ownershipInv (handleRefinement.project s0.1) ∧
             refcountInv (duplexRefinement.project s0.2))
    (hTr : AuthorizedTrace
      (handleRefinement.product duplexRefinement).toProtocol.toEffectSystem s0 tr s1) :
    s1.1.releaseCount ≤ 1 ∧
      ((!s1.2.rxOpen && !s1.2.txOpen) = true ↔ duplexRefs s1.2 = 0) := by
  have hEnd := ProtocolRefinement.product_trace_sound handleRefinement duplexRefinement hInit hTr
  exact ⟨hEnd.1.2.2.1, hEnd.2.2.2⟩

/-! ## 5. Composable Protocol Mixins & Dictionary Commutation -/

def boundedActorGuard (maxTid : Nat) : OwnershipState → OwnershipEffect → Prop
  | _, .claim tid => tid < maxTid
  | _, .release tid => tid < maxTid

def noOwnerJumpFilter : OwnershipState → OwnershipEffect → OwnershipState → Prop
  | s, _, s' => s.releases ≤ s'.releases

theorem ownership_mixins_dictionary_commute (m1 m2 : Nat) :
    let bridge := Protocol.dictionaryBridge (State := OwnershipState) (Effect := OwnershipEffect)
    bridge.toPrototype bridge bridge
      (compose (Protocol.guardMixin (boundedActorGuard m2))
               (Protocol.guardMixin (boundedActorGuard m1))) =
      compose
        (bridge.toPrototype bridge bridge (Protocol.guardMixin (boundedActorGuard m2)))
        (bridge.toPrototype bridge bridge (Protocol.guardMixin (boundedActorGuard m1))) :=
  Protocol.guard_mixin_dictionary_commutes (boundedActorGuard m1) (boundedActorGuard m2)

theorem stacked_guard_protocol_trace_sound
    {s0 s1 : OwnershipState} {tr : List OwnershipEffect}
    (hInit : ownershipInv s0)
    (hTr : AuthorizedTrace
      (Protocol.stackMixins
        [Protocol.guardMixin (boundedActorGuard 64),
         Protocol.guardMixin (boundedActorGuard 128)]
        ownershipProtocol).toEffectSystem s0 tr s1) :
    ownershipInv s1 :=
  Protocol.guard_mixin_compose_trace_sound ownershipProtocol
    (boundedActorGuard 128) (boundedActorGuard 64) hInit hTr

/-! ## 6. 4-Subsystem Certified `ProofObject` Registry (Single-Key & Multi-Key Batch Patching) -/

inductive SubsystemKey where
  | ownership
  | publication
  | refcount
  | duplex
  deriving DecidableEq, Repr

abbrev SubsystemValue : SubsystemKey → Type
  | .ownership => OwnershipState
  | .publication => PublicationState
  | .refcount => RefcountState
  | .duplex => DuplexState

def subsystemInv : (k : SubsystemKey) → SubsystemValue k → Prop
  | .ownership, s => ownershipInv s
  | .publication, s => publicationInv s
  | .refcount, s => refcountInv s
  | .duplex, d => refcountInv (duplexRefinement.project d)

def allSubsystemKeys : List SubsystemKey :=
  [.ownership, .publication, .refcount, .duplex]

def initialRegistry : ProofObject SubsystemKey SubsystemValue where
  state := fun
    | .ownership => { live := true, owner := none, releases := 0, doubleRelease := false }
    | .publication => { phase := .uninit, wasReady := false }
    | .refcount => { refs := 2, freed := false, useAfterFree := false, doubleFree := false }
    | .duplex => { rxOpen := true, txOpen := true, closedCount := 0 }
  obligations := registryObligations allSubsystemKeys subsystemInv

theorem initialRegistry_certified : Certificate initialRegistry := by
  intro obl hMem
  simp only [initialRegistry, registryObligations, allSubsystemKeys, List.map,
    List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl <;>
    simp [singleKeyObligation, initialRegistry, subsystemInv, ownershipInv,
      publicationInv, refcountInv, duplexRefinement, duplexRefs]

/-- Single-key patch reuses the 3 untouched subsystem proofs automatically. -/
theorem single_key_patch_certified :
    Certificate (append initialRegistry
      (Patch.set SubsystemKey.publication { phase := .ready, wasReady := true })) :=
  registry_patch_preserves_certificate
    allSubsystemKeys subsystemInv initialRegistry rfl initialRegistry_certified
    .publication { phase := .ready, wasReady := true } (fun _ => rfl)

/-- Multi-key batch patch updates 2 subsystems at once while reusing the other 2 untouched proofs. -/
theorem batch_patch_certified :
    Certificate (append initialRegistry
      (Patch.setMany
        [⟨SubsystemKey.ownership,
          { live := false, owner := none, releases := 1, doubleRelease := false }⟩,
         ⟨SubsystemKey.duplex,
          { rxOpen := false, txOpen := true, closedCount := 1 }⟩])) := by
  apply registry_batch_preserves_certificate
    allSubsystemKeys subsystemInv initialRegistry rfl initialRegistry_certified
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu'
  · simp [subsystemInv, ownershipInv]
  · rcases List.mem_cons.mp hu' with rfl | hNil
    · simp [subsystemInv, refcountInv, duplexRefinement, duplexRefs]
    · cases hNil

#guard ownershipStep { live := true, owner := some 1, releases := 0, doubleRelease := false }
  (.release 1) == { live := false, owner := none, releases := 1, doubleRelease := false }
#guard duplexRefs { rxOpen := true, txOpen := false, closedCount := 1 } == 1

#print axioms handle_trace_never_double_releases
#print axioms tracked_handle_trace_sound
#print axioms joint_handle_and_duplex_trace_sound
#print axioms ownership_mixins_dictionary_commute
#print axioms stacked_guard_protocol_trace_sound
#print axioms single_key_patch_certified
#print axioms batch_patch_certified
#print axioms released_cannot_authorize_second_release

#eval IO.println "PROTOCOL-REFINEMENT-OK"

end LeanPoo.Tests.ProtocolRefinement
