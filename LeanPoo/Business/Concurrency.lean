/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Concurrent Ownership Discipline, Cross-Subsystem Interference Matrices,
  Split-Responsibility Partition Coverage & Multi-Objective Pareto SLA Algebra
  (`LeanPoo.Business.Concurrency`).

  Closes four structural blind spots exposed when auditing concurrent
  generational GC, SMP runtimes, and multi-actor stateful services:
  1. `OwnershipDiscipline`: classifies every shared state resource
     (`.stwOnly`, `.ownerThreadOnly`, `.atomicRmwOnly`, `.lockGuarded`,
     `.immutable`), forbids non-STW writes to sibling-owned fields and
     non-atomic RMWs on shared atomic fields, and compiles into a monotonic
     `SealedGuard` (`ownershipGuard`, `withOwnershipDiscipline`).
  2. `InterferenceMatrix`: audits the full Cartesian cross-product
     `(OpA × OpB × Resource)` of operations that can run concurrently in the
     same protocol phase and touch a common resource (with at least one writer),
     proving `missingSyncConflicts = [] ↔ ∀ conflicting pairs carry an explicit
     synchronization protocol`.
  3. `PartitionCoverageLaw`: certifies split-responsibility coverage over a
     bounded index universe `[0, totalLen)` shared between two concurrent actors
     (e.g. a concurrent scanner covering `[0, actorAEnd)` and a mutator barrier
     saving `[actorBStart, totalLen)`), constructively returning the exact
     lowest uncovered witness `w` whenever `actorAEnd < min totalLen actorBStart`.
  4. `ParetoEnvelopeLaw`: algebraic multi-objective throughput / pause-latency /
     memory / anti-storm SLA envelope with a reflexive, transitive Pareto
     dominance partial order and fail-closed non-regression bounds.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Business.Quantitative
import LeanPoo.Object.MOP
import LeanPoo.Quint.Spec

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Object.MethodCombination
open LeanPoo.Quint

/-! ## 1. Field & Resource Ownership Discipline -/

/-- Access-discipline classification for a shared runtime or service resource. -/
inductive ResourceAccessClass where
  | stwOnly
  | ownerThreadOnly
  | atomicRmwOnly
  | lockGuarded (lockName : String)
  | immutable
  deriving DecidableEq, Repr

/-- Calling context in which a resource access executes. -/
inductive CallingContext where
  | exclusiveStw
  | concurrent
  deriving DecidableEq, Repr

/-- Access operation performed on a resource. -/
inductive AccessOp where
  | read
  | write
  | rmw
  deriving DecidableEq, Repr

/-- One concrete access site recorded against a named resource. -/
structure ResourceAccessSite where
  siteName : String
  resource : String
  context : CallingContext
  op : AccessOp
  isOwnerThread : Bool
  usesAtomic : Bool
  heldLocks : List String := []
  deriving DecidableEq, Repr

/-- Decidable admissibility predicate for a single access site under its
resource's declared `ResourceAccessClass`.
- Reads are always allowed except non-atomic reads racing with writes when
  `.atomicRmwOnly` is enforced on mutating sites;
- In `.exclusiveStw` context, `.stwOnly`, `.ownerThreadOnly`, `.atomicRmwOnly`,
  and `.lockGuarded` mutations are all admissible (exclusive barrier).
- In `.concurrent` context:
  * `.immutable` forbids all writes/RMWs;
  * `.stwOnly` forbids all writes/RMWs;
  * `.ownerThreadOnly` requires `isOwnerThread = true` for writes/RMWs;
  * `.atomicRmwOnly` requires `usesAtomic = true` for writes/RMWs;
  * `.lockGuarded l` requires `l ∈ heldLocks` for writes/RMWs. -/
def ResourceAccessClass.admitsSite (cls : ResourceAccessClass)
    (site : ResourceAccessSite) : Bool :=
  match site.op with
  | .read =>
      match cls, site.context with
      | .atomicRmwOnly, .concurrent => site.usesAtomic
      | .lockGuarded l, .concurrent => site.heldLocks.contains l
      | _, _ => true
  | .write | .rmw =>
      match cls with
      | .immutable => false
      | .stwOnly => site.context == .exclusiveStw
      | .ownerThreadOnly => site.context == .exclusiveStw || site.isOwnerThread
      | .atomicRmwOnly => site.context == .exclusiveStw || site.usesAtomic
      | .lockGuarded l => site.context == .exclusiveStw || site.heldLocks.contains l

/-- Ownership discipline policy mapping resources to access classes. -/
structure OwnershipDiscipline where
  name : String
  rules : List (String × ResourceAccessClass)
  deriving DecidableEq, Repr

/-- Look up the declared access class for `resource`. -/
def OwnershipDiscipline.classOf? (d : OwnershipDiscipline) (resource : String) :
    Option ResourceAccessClass :=
  (d.rules.find? fun kv => kv.1 == resource).map Prod.snd

/-- Fail-closed site admissibility: any access to an undeclared resource is
rejected, and declared resources must satisfy `ResourceAccessClass.admitsSite`. -/
def OwnershipDiscipline.admitsSite (d : OwnershipDiscipline)
    (site : ResourceAccessSite) : Bool :=
  match d.classOf? site.resource with
  | none => false
  | some cls => cls.admitsSite site

/-- Collect all sites violating `d`. -/
def OwnershipDiscipline.violations (d : OwnershipDiscipline)
    (sites : List ResourceAccessSite) : List ResourceAccessSite :=
  sites.filter fun s => !d.admitsSite s

/-- Kernel completeness theorem: `violations = []` iff every site is declared
and admissible under `d`. -/
theorem OwnershipDiscipline.violations_nil_iff (d : OwnershipDiscipline)
    (sites : List ResourceAccessSite) :
    d.violations sites = [] ↔ ∀ s ∈ sites, d.admitsSite s = true := by
  unfold OwnershipDiscipline.violations
  rw [List.filter_eq_nil_iff]
  constructor
  · intro h s hs
    have hNot := h s hs
    cases hA : d.admitsSite s
    · simp [hA] at hNot
    · rfl
  · intro h s hs
    simp [h s hs]

/-- A non-STW write to a sibling thread's `.ownerThreadOnly` resource is
provably rejected. -/
theorem ResourceAccessClass.ownerThreadOnly_rejects_concurrent_foreign_write
    (site : ResourceAccessSite)
    (hCtx : site.context = .concurrent)
    (hOp : site.op = .write ∨ site.op = .rmw)
    (hForeign : site.isOwnerThread = false) :
    ResourceAccessClass.ownerThreadOnly.admitsSite site = false := by
  rcases hOp with hW | hR
  · simp [ResourceAccessClass.admitsSite, hCtx, hW, hForeign]
  · simp [ResourceAccessClass.admitsSite, hCtx, hR, hForeign]

/-- A non-STW non-atomic RMW/write on an `.atomicRmwOnly` resource is provably
rejected. -/
theorem ResourceAccessClass.atomicRmwOnly_rejects_concurrent_non_atomic
    (site : ResourceAccessSite)
    (hCtx : site.context = .concurrent)
    (hOp : site.op = .write ∨ site.op = .rmw)
    (hNoAtomic : site.usesAtomic = false) :
    ResourceAccessClass.atomicRmwOnly.admitsSite site = false := by
  rcases hOp with hW | hR
  · simp [ResourceAccessClass.admitsSite, hCtx, hW, hNoAtomic]
  · simp [ResourceAccessClass.admitsSite, hCtx, hR, hNoAtomic]

/-- Compile an `OwnershipDiscipline` into a non-bypassable `SealedGuard` over
any `BusinessSpec` whose effects project to `ResourceAccessSite`s. -/
def ownershipGuard {State Effect : Type}
    (d : OwnershipDiscipline) (extractSites : Effect → List ResourceAccessSite) :
    SealedGuard State Effect where
  name := s!"ownership-discipline:{d.name}"
  admits := fun _ e => ∀ s ∈ extractSites e, d.admitsSite s = true
  reason := s!"enforce resource ownership discipline '{d.name}'"

/-- Monotonic POO mixin enforcing `OwnershipDiscipline` while preserving
`BusinessRefines`. -/
@[instance_reducible] def withOwnershipDiscipline {State Effect : Type}
    (d : OwnershipDiscipline) (extractSites : Effect → List ResourceAccessSite) :
    BusinessMixin State Effect :=
  withSealedGuard (ownershipGuard d extractSites)

theorem withOwnershipDiscipline_refines {State Effect : Type}
    (base : BusinessSpec State Effect)
    (d : OwnershipDiscipline) (extractSites : Effect → List ResourceAccessSite) :
    LeanPoo.Business.Metatheory.BusinessRefines
      (applyBusinessMixin (withOwnershipDiscipline d extractSites) base) base :=
  ⟨fun _ h => h, fun _ _ h => h.1, fun _ _ _ h => h, fun _ h => h⟩

/-- Scheme-MOP / CLOS short-form generic function (`SimplePolicy.all`) for
composable ownership-discipline evaluation:
- `:around` wrapper short-circuits `.exclusiveStw` accesses on declared
  non-immutable resources (exclusive barrier dominance), while preserving veto
  power for user-prepended `:around` wrappers.
- `:item` method checks `d.admitsSite` under conjunctive `SimplePolicy.all`
  (downward-closed as child prototypes prepend stricter rules). -/
def OwnershipDiscipline.toMopMethods (d : OwnershipDiscipline) :
    SimpleGeneric.Methods ResourceAccessSite Bool Bool :=
  { around :=
      [ fun callNext site =>
          match d.classOf? site.resource with
          | none => false
          | some .immutable => callNext ()
          | some _ =>
              if site.context == .exclusiveStw then true else callNext () ]
    items := [fun site => d.admitsSite site] }

/-- Evaluate a CLOS `SimpleGeneric.Methods` ownership policy via `SimplePolicy.all`. -/
def evalOwnershipMop (methods : SimpleGeneric.Methods ResourceAccessSite Bool Bool)
    (site : ResourceAccessSite) : Bool :=
  SimpleGeneric.effective SimplePolicy.all methods site

/-- Kernel equivalence: the base CLOS/MOP `SimplePolicy.all` ownership generic
function agrees identically with `OwnershipDiscipline.admitsSite` on every site. -/
theorem OwnershipDiscipline.evalMop_eq_admitsSite (d : OwnershipDiscipline)
    (site : ResourceAccessSite) :
    evalOwnershipMop d.toMopMethods site = d.admitsSite site := by
  unfold evalOwnershipMop OwnershipDiscipline.toMopMethods OwnershipDiscipline.admitsSite
  unfold SimpleGeneric.effective Generic.callChain SimpleGeneric.evalItems
  simp only [SimplePolicy.all, SimpleGeneric.evalItemsTail]
  cases hCls : d.classOf? site.resource with
  | none => simp [hCls]
  | some cls =>
      cases cls <;> cases hCtx : site.context <;> cases hOp : site.op <;>
        simp [hCls, hCtx, hOp, ResourceAccessClass.admitsSite]

/-! ## 2. Cross-Subsystem Concurrent Interference Matrix -/

/-- One concurrent operation participating in a protocol phase, declaring the
shared resources it reads and writes. -/
structure ConcurrentOp where
  name : String
  phases : List String
  reads : List String
  writes : List String
  deriving DecidableEq, Repr

/-- Explicit synchronization protocol covering a concurrent conflict between
`opA` and `opB` on `resource` during `phase`. -/
structure SyncRule where
  opA : String
  opB : String
  resource : String
  phase : String
  protocol : String
  deriving DecidableEq, Repr

/-- One concrete unsynchronized concurrent conflict witness. -/
structure InterferenceConflict where
  opA : String
  opB : String
  resource : String
  phase : String
  deriving DecidableEq, Repr

/-- Cross-subsystem concurrent interference matrix `(OpA × OpB × Resource × Phase)`. -/
structure InterferenceMatrix where
  name : String
  ops : List ConcurrentOp
  resources : List String
  phases : List String
  syncRules : List SyncRule
  deriving DecidableEq, Repr

/-- True iff `a` and `b` can both execute in `ph` and access `r` with at least
one writer (RW, WR, or WW hazard). -/
def ConcurrentOp.conflictsWith (a b : ConcurrentOp) (r ph : String) : Bool :=
  a.name != b.name &&
  a.phases.contains ph &&
  b.phases.contains ph &&
  ((a.writes.contains r && (b.reads.contains r || b.writes.contains r)) ||
   (b.writes.contains r && (a.reads.contains r || a.writes.contains r)))

/-- Symmetric lookup checking whether `syncRules` explicitly documents a
non-empty synchronization protocol for `(a, b, r, ph)`. -/
def InterferenceMatrix.hasSyncRule (m : InterferenceMatrix)
    (opA opB r ph : String) : Bool :=
  m.syncRules.any fun rule =>
    !rule.protocol.isEmpty &&
    rule.resource == r &&
    rule.phase == ph &&
    ((rule.opA == opA && rule.opB == opB) ||
     (rule.opA == opB && rule.opB == opA))

/-- Enumerate every unsynchronized `(opA, opB, resource, phase)` conflict in
the Cartesian product of `m.ops × m.ops × m.resources × m.phases`. -/
def InterferenceMatrix.missingSyncConflicts (m : InterferenceMatrix) :
    List InterferenceConflict :=
  m.ops.flatMap fun a =>
    m.ops.flatMap fun b =>
      m.resources.flatMap fun r =>
        m.phases.filterMap fun ph =>
          if a.conflictsWith b r ph && !m.hasSyncRule a.name b.name r ph then
            some { opA := a.name, opB := b.name, resource := r, phase := ph }
          else
            none

/-- Kernel completeness theorem: `missingSyncConflicts = []` iff EVERY
concurrent conflicting `(a, b, r, ph)` quadruple carries a non-empty explicit
synchronization protocol in `m.syncRules`. -/
theorem InterferenceMatrix.missingSyncConflicts_nil_iff (m : InterferenceMatrix) :
    m.missingSyncConflicts = [] ↔
      (∀ a ∈ m.ops, ∀ b ∈ m.ops, ∀ r ∈ m.resources, ∀ ph ∈ m.phases,
        a.conflictsWith b r ph = true → m.hasSyncRule a.name b.name r ph = true) := by
  unfold InterferenceMatrix.missingSyncConflicts
  constructor
  · intro hNil a hA b hB r hR ph hPh hConf
    cases hSync : m.hasSyncRule a.name b.name r ph with
    | true => rfl
    | false =>
      have hMem :
          ({ opA := a.name, opB := b.name, resource := r, phase := ph } : InterferenceConflict) ∈
          m.ops.flatMap (fun a =>
            m.ops.flatMap fun b =>
              m.resources.flatMap fun r =>
                m.phases.filterMap fun ph =>
                  if a.conflictsWith b r ph && !m.hasSyncRule a.name b.name r ph then
                    some { opA := a.name, opB := b.name, resource := r, phase := ph }
                  else none) := by
        rw [List.mem_flatMap]; refine ⟨a, hA, ?_⟩
        rw [List.mem_flatMap]; refine ⟨b, hB, ?_⟩
        rw [List.mem_flatMap]; refine ⟨r, hR, ?_⟩
        rw [List.mem_filterMap]; refine ⟨ph, hPh, ?_⟩
        simp [hConf, hSync]
      rw [hNil] at hMem
      cases hMem
  · intro hAll
    rw [List.eq_nil_iff_forall_not_mem]
    intro c hMem
    rw [List.mem_flatMap] at hMem; rcases hMem with ⟨a, hA, h1⟩
    rw [List.mem_flatMap] at h1; rcases h1 with ⟨b, hB, h2⟩
    rw [List.mem_flatMap] at h2; rcases h2 with ⟨r, hR, h3⟩
    rw [List.mem_filterMap] at h3; rcases h3 with ⟨ph, hPh, hSome⟩
    split at hSome
    · rename_i hCond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      have hS := hAll a hA b hB r hR ph hPh hCond.1
      rw [hCond.2] at hS
      cases hS
    · cases hSome

/-! ### 2a. Scheme-MOP Prototype Mixin Algebra (`MOP.stackProto`) -/

namespace InterferenceMatrix

/-- Composable MOP prototype mixin on `InterferenceMatrix` (mirroring
`QntSpec.Mixin`). -/
abbrev Mixin := Proto InterferenceMatrix InterferenceMatrix InterferenceMatrix

def empty (name : String) : InterferenceMatrix :=
  { name := name, ops := [], resources := [], phases := [], syncRules := [] }

@[instance_reducible] def stack (mixins : List Mixin) (base : InterferenceMatrix) :
    InterferenceMatrix :=
  MOP.stackProto mixins base

@[instance_reducible] def addOps (ops : List ConcurrentOp) : Mixin :=
  fun _ inh => { inh with ops := inh.ops ++ ops }

@[instance_reducible] def addResources (rs : List String) : Mixin :=
  fun _ inh => { inh with resources := inh.resources ++ rs }

@[instance_reducible] def addPhases (phs : List String) : Mixin :=
  fun _ inh => { inh with phases := inh.phases ++ phs }

@[instance_reducible] def addSyncRules (rules : List SyncRule) : Mixin :=
  fun _ inh => { inh with syncRules := inh.syncRules ++ rules }

/-- Red-team mutant mixin removing one synchronization rule while preserving
the matrix's ops, resources, and phases. -/
@[instance_reducible] def dropSyncRule (rule : SyncRule) : Mixin :=
  fun _ inh => { inh with syncRules := inh.syncRules.filter (· != rule) }

end InterferenceMatrix

/-! ### 2b. First-Class Quint (`QntSpec`) Multi-Actor Interleaving Compilers -/

/-- Sanitize arbitrary identifiers into valid Quint module/variable/action names. -/
def sanitizeQntIdent (s : String) : String :=
  let chars := s.toList.map fun c =>
    if c.isAlphanum || c == '_' then c else '_'
  let raw := String.ofList chars
  if raw.isEmpty then "id" else raw

private def qntDisjOrFalse : List QntExpr → QntExpr
  | [] => QntExpr.bool false
  | [e] => e
  | es => .disj es

/-- Compile an `InterferenceMatrix` directly into a runnable multi-actor Quint
interleaving state machine (`QntSpec`) via `QntSpec.stack` (`MOP.stackProto`):
- `phase : str` cycles over `m.phases` when quiescent;
- `active_<op> : bool` models multi-thread in-flight interleaving for every op;
- Synchronized conflicts (`m.hasSyncRule = true`) emit mutual-exclusion entry
  guards; unsynchronized conflicts (`m.hasSyncRule = false`) latch
  `raceDetected' = true` so Quint's Rust simulator discovers concrete
  interleaving counterexamples automatically. -/
def InterferenceMatrix.toQntSpec (m : InterferenceMatrix)
    (moduleNameOverride : Option String := none) : QntSpec :=
  let modName := sanitizeQntIdent (moduleNameOverride.getD m.name)
  let initPhase := m.phases.headD "IDLE"
  let activeVarName (op : ConcurrentOp) : String := s!"active_{sanitizeQntIdent op.name}"
  let allIdleGuard : QntExpr :=
    match m.ops with
    | [] => QntExpr.bool true
    | ops => .conj (ops.map fun op => QntExpr.not (.var (activeVarName op)))
  let stateVars : List QntVar :=
    { name := "phase", ty := .str, init := QntExpr.str initPhase } ::
    { name := "raceDetected", ty := .bool, init := QntExpr.bool false } ::
    m.ops.map fun op =>
      { name := activeVarName op, ty := .bool, init := QntExpr.bool false }
  let phaseActions : List QntAction :=
    m.phases.map fun ph =>
      { name := s!"set_phase_{sanitizeQntIdent ph}"
        guards := [allIdleGuard, QntExpr.ne (.var "phase") (QntExpr.str ph)]
        updates := [("phase", QntExpr.str ph)] }
  let opActions : List QntAction :=
    m.ops.flatMap fun op =>
      let myVar := activeVarName op
      let phaseMatch :=
        qntDisjOrFalse (op.phases.map fun ph => QntExpr.eq (.var "phase") (QntExpr.str ph))
      let syncGuards : List QntExpr :=
        m.ops.flatMap fun other =>
          m.resources.flatMap fun r =>
            m.phases.filterMap fun ph =>
              if op.conflictsWith other r ph && m.hasSyncRule op.name other.name r ph then
                some (QntExpr.not (QntExpr.and
                  (QntExpr.eq (.var "phase") (QntExpr.str ph))
                  (.var (activeVarName other))))
              else
                none
      let unsyncRaceTerms : List QntExpr :=
        m.ops.flatMap fun other =>
          m.resources.flatMap fun r =>
            m.phases.filterMap fun ph =>
              if op.conflictsWith other r ph && !m.hasSyncRule op.name other.name r ph then
                some (QntExpr.and
                  (QntExpr.eq (.var "phase") (QntExpr.str ph))
                  (.var (activeVarName other)))
              else
                none
      let raceExpr :=
        QntExpr.or (.var "raceDetected") (qntDisjOrFalse unsyncRaceTerms)
      let enterAct : QntAction :=
        { name := s!"enter_{sanitizeQntIdent op.name}"
          guards := [QntExpr.not (.var myVar), phaseMatch] ++ syncGuards
          updates := [(myVar, QntExpr.bool true), ("raceDetected", raceExpr)] }
      let exitAct : QntAction :=
        { name := s!"exit_{sanitizeQntIdent op.name}"
          guards := [.var myVar]
          updates := [(myVar, QntExpr.bool false)] }
      [enterAct, exitAct]
  let phaseValidExpr : QntExpr :=
    match m.phases with
    | [] => QntExpr.eq (.var "phase") (QntExpr.str initPhase)
    | phs => qntDisjOrFalse (phs.map fun ph => QntExpr.eq (.var "phase") (QntExpr.str ph))
  let opsPhaseExpr : QntExpr :=
    match m.ops with
    | [] => QntExpr.bool true
    | ops =>
        .conj (ops.map fun op =>
          QntExpr.or (QntExpr.not (.var (activeVarName op)))
            (qntDisjOrFalse (op.phases.map fun ph => QntExpr.eq (.var "phase") (QntExpr.str ph))))
  let invs : List QntInv :=
    [ { name := "no_concurrent_data_race", expr := QntExpr.not (.var "raceDetected") },
      { name := "phase_valid", expr := phaseValidExpr },
      { name := "ops_in_declared_phases", expr := opsPhaseExpr } ]
  QntSpec.stack
    [ QntSpec.addVars stateVars,
      QntSpec.addActions (phaseActions ++ opActions),
      QntSpec.addInvariants invs ]
    (QntSpec.empty modName)

/-- Automatically derive one red-team negative mutant `QntSpec` for every
`SyncRule` in `m.syncRules` by dropping that single rule via MOP prototype
derivation (`InterferenceMatrix.dropSyncRule`), preserving the exact `invAll`
oracle (`no_concurrent_data_race`, `phase_valid`, `ops_in_declared_phases`). -/
def InterferenceMatrix.deriveDropSyncMutants (m : InterferenceMatrix) : List QntSpec :=
  (List.range m.syncRules.length).zip m.syncRules |>.map fun (idx, rule) =>
    let mutMat := InterferenceMatrix.stack [InterferenceMatrix.dropSyncRule rule] m
    let mutMod :=
      s!"{sanitizeQntIdent m.name}_mutant_{idx}_drop_{sanitizeQntIdent rule.opA}_{sanitizeQntIdent rule.opB}_{sanitizeQntIdent rule.resource}"
    mutMat.toQntSpec (some mutMod)

/-- Kernel frame-coverage certificate: every compiled action in
`m.toQntSpec` automatically covers all declared Quint state variables. -/
theorem InterferenceMatrix.toQntSpec_frame_complete (m : InterferenceMatrix)
    (act : QntAction) (v : QntVar) (hv : v ∈ m.toQntSpec.vars) :
    v.name ∈ act.updatedVars ∨ v.name ∈ m.toQntSpec.frameVars act :=
  frameVars_cover_all_vars m.toQntSpec act v hv

/-- Kernel oracle-preservation certificate: every compiled `InterferenceMatrix`
exposes the exact canonical invariant name list covering all state variables. -/
theorem InterferenceMatrix.toQntSpec_invariant_names_eq (m : InterferenceMatrix)
    (ov : Option String) :
    (m.toQntSpec ov).invariants.map QntInv.name =
      ["no_concurrent_data_race", "phase_valid", "ops_in_declared_phases"] := by
  simp only [InterferenceMatrix.toQntSpec, QntSpec.stack,
    QntSpec.addVars, QntSpec.addActions, QntSpec.addInvariants, QntSpec.empty,
    List.foldr, LeanPoo.Prototype.compose, LeanPoo.Prototype.identity, List.nil_append,
    List.map]

theorem InterferenceMatrix.deriveDropSyncMutants_preserves_invariants
    (m : InterferenceMatrix) (mutSpec : QntSpec)
    (hMem : mutSpec ∈ m.deriveDropSyncMutants) :
    mutSpec.invariants.map QntInv.name = m.toQntSpec.invariants.map QntInv.name := by
  unfold InterferenceMatrix.deriveDropSyncMutants at hMem
  rw [List.mem_map] at hMem
  rcases hMem with ⟨⟨idx, rule⟩, _, rfl⟩
  rw [InterferenceMatrix.toQntSpec_invariant_names_eq,
      InterferenceMatrix.toQntSpec_invariant_names_eq]

/-- Compile an `OwnershipDiscipline` and its declared `ResourceAccessSite`s
into a runnable Quint state machine (`QntSpec`) via `QntSpec.stack`. -/
def OwnershipDiscipline.toQntSpec (d : OwnershipDiscipline)
    (sites : List ResourceAccessSite)
    (moduleNameOverride : Option String := none) : QntSpec :=
  let modName := sanitizeQntIdent (moduleNameOverride.getD d.name)
  let vars : List QntVar :=
    [ { name := "ctx", ty := .str, init := QntExpr.str "concurrent" },
      { name := "breached", ty := .bool, init := QntExpr.bool false },
      { name := "execCount", ty := .int, init := QntExpr.int 0 } ]
  let switchActions : List QntAction :=
    [ { name := "enter_stw"
        guards := [QntExpr.ne (.var "ctx") (QntExpr.str "exclusiveStw")]
        updates := [("ctx", QntExpr.str "exclusiveStw")] },
      { name := "enter_concurrent"
        guards := [QntExpr.ne (.var "ctx") (QntExpr.str "concurrent")]
        updates := [("ctx", QntExpr.str "concurrent")] } ]
  let siteActions : List QntAction :=
    sites.map fun s =>
      let ctxStr := match s.context with
        | .exclusiveStw => "exclusiveStw"
        | .concurrent => "concurrent"
      let isBreach := !d.admitsSite s
      { name := s!"exec_{sanitizeQntIdent s.siteName}"
        guards := [QntExpr.eq (.var "ctx") (QntExpr.str ctxStr)]
        updates :=
          [ ("breached", QntExpr.or (.var "breached") (QntExpr.bool isBreach)),
            ("execCount", QntExpr.add (.var "execCount") (QntExpr.int 1)) ] }
  let invs : List QntInv :=
    [ { name := "no_ownership_breach", expr := QntExpr.not (.var "breached") },
      { name := "ctx_valid",
        expr := QntExpr.or
          (QntExpr.eq (.var "ctx") (QntExpr.str "concurrent"))
          (QntExpr.eq (.var "ctx") (QntExpr.str "exclusiveStw")) },
      { name := "exec_count_nonneg", expr := QntExpr.ge (.var "execCount") (QntExpr.int 0) } ]
  QntSpec.stack
    [ QntSpec.addVars vars,
      QntSpec.addActions (switchActions ++ siteActions),
      QntSpec.addInvariants invs ]
    (QntSpec.empty modName)

theorem OwnershipDiscipline.toQntSpec_frame_complete (d : OwnershipDiscipline)
    (sites : List ResourceAccessSite) (act : QntAction) (v : QntVar)
    (hv : v ∈ (d.toQntSpec sites).vars) :
    v.name ∈ act.updatedVars ∨ v.name ∈ (d.toQntSpec sites).frameVars act :=
  frameVars_cover_all_vars (d.toQntSpec sites) act v hv

/-! ## 3. Split-Responsibility Partition Coverage Law -/

/-- Split-responsibility interval partition over `[0, totalLen)`:
- Actor A (e.g. concurrent marker) scans `[0, actorAEnd)`.
- Actor B (e.g. concurrent shrink SATB barrier) saves `[actorBStart, totalLen)`.
Every index `i < totalLen` MUST be covered by at least one actor. -/
structure IntervalPartition where
  label : String
  totalLen : Nat
  actorAEnd : Nat
  actorBStart : Nat
  deriving DecidableEq, Repr

/-- Compute the lowest uncovered index in `[0, p.totalLen)` if a coverage gap
exists (`actorAEnd < min totalLen actorBStart`). -/
def IntervalPartition.firstUncovered? (p : IntervalPartition) : Option Nat :=
  if p.actorAEnd < p.totalLen && p.actorAEnd < p.actorBStart then
    some p.actorAEnd
  else
    none

/-- Kernel witness soundness: whenever `firstUncovered? = some w`, `w` is
strictly inside `[0, totalLen)` and covered by NEITHER Actor A nor Actor B. -/
theorem IntervalPartition.gap_witness_uncovered (p : IntervalPartition) (w : Nat)
    (hSome : p.firstUncovered? = some w) :
    w < p.totalLen ∧ ¬ (w < p.actorAEnd) ∧ ¬ (p.actorBStart ≤ w) := by
  unfold IntervalPartition.firstUncovered? at hSome
  split at hSome
  · rename_i hCond
    injection hSome with hEq
    subst hEq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    exact ⟨hCond.1, Nat.lt_irrefl _, Nat.not_le_of_gt hCond.2⟩
  · cases hSome

/-- Kernel completeness theorem: `firstUncovered? = none` iff EVERY index
`i < p.totalLen` is covered by either Actor A (`i < actorAEnd`) or Actor B
(`actorBStart ≤ i`). -/
theorem IntervalPartition.firstUncovered_none_iff (p : IntervalPartition) :
    p.firstUncovered? = none ↔
      ∀ i, i < p.totalLen → i < p.actorAEnd ∨ p.actorBStart ≤ i := by
  unfold IntervalPartition.firstUncovered?
  constructor
  · intro hNone i hi
    by_cases hA : i < p.actorAEnd
    · exact Or.inl hA
    · right
      have hGeA : p.actorAEnd ≤ i := Nat.le_of_not_lt hA
      have hEndLt : p.actorAEnd < p.totalLen := Nat.lt_of_le_of_lt hGeA hi
      by_cases hB : p.actorAEnd < p.actorBStart
      · have hCond : (p.actorAEnd < p.totalLen && p.actorAEnd < p.actorBStart) = true := by
          simp [hEndLt, hB]
        simp [hCond] at hNone
      · exact Nat.le_trans (Nat.le_of_not_lt hB) hGeA
  · intro hAll
    by_cases hCond : p.actorAEnd < p.totalLen ∧ p.actorAEnd < p.actorBStart
    · have hCov := hAll p.actorAEnd hCond.1
      rcases hCov with hLt | hLe
      · exact False.elim (Nat.lt_irrefl _ hLt)
      · exact False.elim (Nat.not_le_of_gt hCond.2 hLe)
    · have hBool : (p.actorAEnd < p.totalLen && p.actorAEnd < p.actorBStart) = false := by
        cases h1 : decide (p.actorAEnd < p.totalLen) with
        | false => rfl
        | true =>
            cases h2 : decide (p.actorAEnd < p.actorBStart) with
            | false => rfl
            | true =>
                exact False.elim (hCond ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
      simp [hBool]

/-- Compile a suite of split-responsibility `IntervalPartition`s into a
runnable Quint nondeterministic index-probe state machine (`QntSpec`) via
`QntSpec.stack`, automatically searching `[0 .. totalLen - 1]` for any slot
uncovered by either actor. -/
def IntervalPartition.suiteToQntSpec (moduleName : String)
    (parts : List IntervalPartition) : QntSpec :=
  let modName := sanitizeQntIdent moduleName
  let vars : List QntVar :=
    [ { name := "gapFound", ty := .bool, init := QntExpr.bool false },
      { name := "witnessIdx", ty := .int, init := QntExpr.int (-1) } ]
  let actions : List QntAction :=
    parts.filterMap fun p =>
      if p.totalLen == 0 then none
      else
        let hi : Int := Int.ofNat (p.totalLen - 1)
        let covered :=
          QntExpr.or
            (QntExpr.lt (.var "idx") (QntExpr.int (Int.ofNat p.actorAEnd)))
            (QntExpr.le (QntExpr.int (Int.ofNat p.actorBStart)) (.var "idx"))
        some
          { name := s!"probe_{sanitizeQntIdent p.label}"
            params := [{ name := "idx", ty := .int, domain := QntExpr.range (QntExpr.int 0) (QntExpr.int hi) }]
            updates :=
              [ ("gapFound", QntExpr.or (.var "gapFound") (QntExpr.not covered)),
                ("witnessIdx", .ite (QntExpr.not covered) (.var "idx") (.var "witnessIdx")) ] }
  let invs : List QntInv :=
    [{ name := "all_slots_covered", expr := QntExpr.not (.var "gapFound") }]
  QntSpec.stack
    [ QntSpec.addVars vars,
      QntSpec.addActions actions,
      QntSpec.addInvariants invs ]
    (QntSpec.empty modName)

theorem IntervalPartition.suiteToQntSpec_frame_complete (moduleName : String)
    (parts : List IntervalPartition) (act : QntAction) (v : QntVar)
    (hv : v ∈ (IntervalPartition.suiteToQntSpec moduleName parts).vars) :
    v.name ∈ act.updatedVars ∨ v.name ∈ (IntervalPartition.suiteToQntSpec moduleName parts).frameVars act :=
  frameVars_cover_all_vars (IntervalPartition.suiteToQntSpec moduleName parts) act v hv

/-! ## 4. Multi-Objective Throughput / Latency / Memory / Anti-Storm Pareto SLA -/

/-- One measured multi-objective runtime point (integer-scaled for exact
kernel decidability with zero floating-point non-determinism). -/
structure ParetoPoint where
  label : String
  throughputOpsPerSec : Nat
  p50PauseUs : Nat
  p95PauseUs : Nat
  p99PauseUs : Nat
  maxPauseUs : Nat
  peakRssKiB : Nat
  gcStormCount : Nat
  majorGcCount : Nat
  minorGcCount : Nat
  deriving DecidableEq, Repr

/-- Multi-objective SLA envelope bounding throughput floor, pause-latency
ceilings, peak RSS budget, and GC storm tolerance. -/
structure ParetoBudget where
  minThroughputOpsPerSec : Nat
  maxP99PauseUs : Nat
  maxPauseUs : Nat
  maxPeakRssKiB : Nat
  maxGcStormCount : Nat
  maxMajorGcCount : Nat
  deriving DecidableEq, Repr

/-- Weak Pareto dominance: `a` dominates `b` iff `a` is at least as fast in
throughput and at most as costly in p50/p95/p99/max pause, peak RSS, and storms. -/
def ParetoPoint.dominates (a b : ParetoPoint) : Prop :=
  b.throughputOpsPerSec ≤ a.throughputOpsPerSec ∧
  a.p50PauseUs ≤ b.p50PauseUs ∧
  a.p95PauseUs ≤ b.p95PauseUs ∧
  a.p99PauseUs ≤ b.p99PauseUs ∧
  a.maxPauseUs ≤ b.maxPauseUs ∧
  a.peakRssKiB ≤ b.peakRssKiB ∧
  a.gcStormCount ≤ b.gcStormCount

/-- Decidable check that `p` satisfies all quantile ordering invariants and
every SLA bound in `b`. -/
def ParetoPoint.withinBudget (b : ParetoBudget) (p : ParetoPoint) : Bool :=
  decide (p.p50PauseUs ≤ p.p95PauseUs) &&
  decide (p.p95PauseUs ≤ p.p99PauseUs) &&
  decide (p.p99PauseUs ≤ p.maxPauseUs) &&
  decide (b.minThroughputOpsPerSec ≤ p.throughputOpsPerSec) &&
  decide (p.p99PauseUs ≤ b.maxP99PauseUs) &&
  decide (p.maxPauseUs ≤ b.maxPauseUs) &&
  decide (p.peakRssKiB ≤ b.maxPeakRssKiB) &&
  decide (p.gcStormCount ≤ b.maxGcStormCount) &&
  decide (p.majorGcCount ≤ b.maxMajorGcCount)

/-- Pareto dominance is reflexive. -/
theorem ParetoPoint.dominates_refl (p : ParetoPoint) : p.dominates p :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- Pareto dominance is transitive. -/
theorem ParetoPoint.dominates_trans {a b c : ParetoPoint}
    (hab : a.dominates b) (hbc : b.dominates c) : a.dominates c :=
  ⟨Nat.le_trans hbc.1 hab.1,
   Nat.le_trans hab.2.1 hbc.2.1,
   Nat.le_trans hab.2.2.1 hbc.2.2.1,
   Nat.le_trans hab.2.2.2.1 hbc.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.1 hbc.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.1 hbc.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2 hbc.2.2.2.2.2.2⟩

/-- Budget monotonicity under Pareto dominance: if `b` passes `budget`, `a`
dominates `b`, `a` preserves quantile ordering, and `a.majorGcCount ≤ budget.maxMajorGcCount`,
then `a` also passes `budget`. -/
theorem ParetoPoint.dominates_preserves_budget
    {budget : ParetoBudget} {a b : ParetoPoint}
    (hDom : a.dominates b)
    (hOkB : b.withinBudget budget = true)
    (hQ1 : a.p50PauseUs ≤ a.p95PauseUs)
    (hQ2 : a.p95PauseUs ≤ a.p99PauseUs)
    (hQ3 : a.p99PauseUs ≤ a.maxPauseUs)
    (hMaj : a.majorGcCount ≤ budget.maxMajorGcCount) :
    a.withinBudget budget = true := by
  unfold ParetoPoint.withinBudget at hOkB ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOkB ⊢
  rcases hOkB with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hThr⟩, hP99⟩, hMax⟩, hRss⟩, hStorm⟩, _⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hQ1, hQ2⟩, hQ3⟩,
    Nat.le_trans hThr hDom.1⟩,
    Nat.le_trans hDom.2.2.2.1 hP99⟩,
    Nat.le_trans hDom.2.2.2.2.1 hMax⟩,
    Nat.le_trans hDom.2.2.2.2.2.1 hRss⟩,
    Nat.le_trans hDom.2.2.2.2.2.2 hStorm⟩,
    hMaj⟩

end LeanPoo.Business

namespace LeanPoo.Business.Syntax

open LeanPoo.Business

scoped syntax "pool_isolation: " term : businessClause
scoped syntax "ownership: " term " sites: " term : businessClause

macro_rules
  | `(business_clause_mixin pool_isolation: $law) => `(withPoolIsolation $law)
  | `(business_clause_mixin ownership: $d sites: $proj) => `(withOwnershipDiscipline $d $proj)

end LeanPoo.Business.Syntax
