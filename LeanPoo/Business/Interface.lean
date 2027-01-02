import LeanPoo.Proof.Protocol
import LeanPoo.Verification.ContractClosureModel

/-!
  Core Interface Algebra for Prototype-Oriented Business Logic Verification
  (`LeanPoo.Business.Interface`).

  Models business domain specifications (`BusinessSpec State Effect`) as
  first-class `LeanPoo.Prototype.Proto` objects built directly on top of
  `LeanPoo.Proof.Protocol` and `LeanPoo.Verification.ContractClosureModel`:

  - `ConservationLaw`: typed balance/quota accounting conservation laws.
  - `LifecycleLaw`: finite-state lifecycle edges and irreversible terminal phases.
  - `SealedGuard`: non-bypassable auth/compliance/risk red lines composed strictly
    conjunctively (`contract-and`), eliminating OOP Liskov precondition-weakening.
  - `IdempotencyLaw`: monotonic request-key replay prevention.
  - `ObservationLaw`: general effect-to-state relational admissibility
    (`observe e = some obs → admissible obs (reference s)`), subsuming exact
    agreement (contextual binding, optimistic version fencing), freshness, and
    metric/tolerance bounds as pure specializations.
  - `ThreatGoal`: `$appendOnly` inherited adversarial red-team predicates.
  - `EconomicLaw` & `TracePotentialBound`: finite relational witnesses and
    unbounded trace-level potential (Lyapunov) bounds.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`, zero SMT in the proof TCB).
-/

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification

/-! ## 1. Business Logic Law Primitives -/

/-- Conservation / accounting law: total conserved value across accounts/slots
remains constant and satisfies `bound` (e.g. non-negativity). -/
structure ConservationLaw (State : Type) where
  name : String
  total : State → Int
  bound : State → Prop := fun _ => True

/-- Single-step conservation relation induced by a `ConservationLaw`. -/
def ConservationLaw.stepConserved {State : Type} (law : ConservationLaw State)
    (s s' : State) : Prop :=
  law.total s' = law.total s ∧ law.bound s'

/-- Finite-state lifecycle law declaring legal phase transitions and terminal phases. -/
structure LifecycleLaw (State Phase : Type) where
  name : String
  phaseOf : State → Phase
  legalEdge : Phase → Phase → Prop
  isTerminal : Phase → Bool := fun _ => false

/-- Single-step lifecycle validity: every step follows a declared `legalEdge`,
and once a state enters a terminal phase (`isTerminal = true`), its phase can
never change. -/
def LifecycleLaw.stepValid {State Phase : Type} (law : LifecycleLaw State Phase)
    (s s' : State) : Prop :=
  law.legalEdge (law.phaseOf s) (law.phaseOf s') ∧
    (law.isTerminal (law.phaseOf s) = true → law.phaseOf s' = law.phaseOf s)

/-- Universal 2-trace relational hyperproperty over pairs of authorized traces
(e.g. split-order non-arbitrage, order commutativity, cross-tenant
non-interference). -/
abbrev TwoTraceProperty (State Effect : Type) :=
  State → List Effect → State → State → List Effect → State → Prop

/-- Non-bypassable authorization, risk, or compliance guard composed strictly
via conjunctive `contract-and` (`∧`). -/
structure SealedGuard (State Effect : Type) where
  name : String
  admits : State → Effect → Prop
  reason : String := ""

/-- Idempotency / replay-prevention law binding effect request keys to a
monotonic executed-key predicate on state. -/
structure IdempotencyLaw (State Effect Key : Type) where
  name : String
  reqKey : Effect → Option Key
  seenKeys : State → Key → Prop

/-- Admissibility predicate induced by an `IdempotencyLaw`: any effect carrying
a request key `k` is rejected if `k` has already been executed in `s`. -/
def IdempotencyLaw.admits {State Effect Key : Type}
    (law : IdempotencyLaw State Effect Key) (s : State) (e : Effect) : Prop :=
  match law.reqKey e with
  | none => True
  | some k => ¬ law.seenKeys s k

/-- General effect-to-state relational admissibility law: whenever an effect
projects an observation `obs : Obs`, it must satisfy `admissible obs (reference s)`
against the authoritative state projection `reference s : Ref`.

Subsumes exact equality agreement (context/session binding, optimistic
concurrency version fencing), freshness/non-membership, and metric/tolerance
bounds under a single algebraic primitive. -/
structure ObservationLaw (State Effect Obs Ref : Type) where
  name : String
  observe : Effect → Option Obs
  reference : State → Ref
  admissible : Obs → Ref → Prop

/-- Admissibility predicate induced by an `ObservationLaw`. -/
def ObservationLaw.admits {State Effect Obs Ref : Type}
    (law : ObservationLaw State Effect Obs Ref) (s : State) (e : Effect) : Prop :=
  match law.observe e with
  | none => True
  | some obs => law.admissible obs (law.reference s)

/-- Specialization of `ObservationLaw` requiring exact equality between the
effect's projected value and the authoritative state projection (e.g.
cross-party context/session agreement or optimistic snapshot version fencing). -/
def ObservationLaw.agreement {State Effect V : Type}
    (name : String) (observe : Effect → Option V) (reference : State → V) :
    ObservationLaw State Effect V V :=
  { name := name
    observe := observe
    reference := reference
    admissible := Eq }

/-- Specialization of `ObservationLaw` requiring bounded absolute integer
deviation `|obs - reference s| ≤ maxDiff` (e.g. reference-rate slippage,
pricing drift, or numeric tolerance envelopes). -/
def ObservationLaw.boundedDiff {State Effect : Type}
    (name : String) (observe : Effect → Option Int) (reference : State → Int)
    (maxDiff : Nat) : ObservationLaw State Effect Int Int :=
  { name := name
    observe := observe
    reference := reference
    admissible := fun obs ref => Int.natAbs (obs - ref) ≤ maxDiff }

/-- Every `IdempotencyLaw` embeds faithfully as an `ObservationLaw` with
`admissible k seen := ¬ seen k`. -/
def IdempotencyLaw.toObservationLaw {State Effect Key : Type}
    (law : IdempotencyLaw State Effect Key) :
    ObservationLaw State Effect Key (Key → Prop) :=
  { name := law.name
    observe := law.reqKey
    reference := law.seenKeys
    admissible := fun k seen => ¬ seen k }

theorem IdempotencyLaw.toObservationLaw_admits_eq {State Effect Key : Type}
    (law : IdempotencyLaw State Effect Key) (s : State) (e : Effect) :
    law.toObservationLaw.admits s e = law.admits s e := rfl

/-- First-class adversarial threat goal (`$appendOnly` across child prototypes). -/
structure ThreatGoal (State : Type) where
  name : String
  isAttack : State → Bool
  severity : String := "critical"

/-- Relational / algebraic economic law over multi-order or multi-step inputs
(discharged or constructively refuted via `AlgorithmicRefutation`). -/
structure EconomicLaw (Input : Type) where
  name : String
  witnesses : List Input
  holds : Input → Bool

/-- Mandatory business workflow liveness goal: a legitimate business outcome
that MUST remain constructively reachable without triggering any threat.
Defeats AI over-constraining ("safe only because real workflows are deadlocked"). -/
structure WorkflowGoal (State : Type) where
  name : String
  isReached : State → Bool
  description : String := ""

/-- Anti-structuring / split-order bypass law: detects when an atomic effect
`big` is blocked at a reachable state `s`, yet a multi-step split sequence from
`s` reaches `s'` satisfying `isBypass s s' big = true` (e.g. splitting a capped
transfer, fee-tier threshold, or dual-control approval into smaller steps). -/
structure SplitBypassLaw (State Effect : Type) where
  name : String
  isBypass : State → State → Effect → Bool
  severity : String := "critical"

/-- 2-sequence order-dependence / commutativity-arbitrage / replay law:
detects when two valid action sequences launched from the same reachable state
`s0` reach `s1` and `s2` with `isArbitrage s0 s1 s2 = true` (e.g. `[a, b]` vs
`[b, a]` privilege/value divergence, or `[a]` vs `[a, a]` replay amplification). -/
structure SequenceArbitrageLaw (State Effect : Type) where
  name : String
  isArbitrage : State → State → State → Bool
  kind : String := "order-arbitrage"
  severity : String := "critical"

/-- Nonlinear-arithmetic / integer-rounding / fee-dust arbitrage law:
detects when an atomic action produces state `sAtomic`, yet splitting or
repeating micro-actions from the same reachable state produces `sSplit` with
strictly advantageous `valueMetric` (`preferHigher = true`: payout/extraction
amplified; `preferHigher = false`: fee/tax underpaid via truncation dust). -/
structure RoundingArbitrageLaw (State Effect : Type) where
  name : String
  valueMetric : State → Int
  preferHigher : Bool := true
  severity : String := "critical"

/-- Evaluates whether `sSplit` strictly exploits `valueMetric` relative to
`sAtomic` under `law.preferHigher`. -/
def RoundingArbitrageLaw.isExploit {State Effect : Type}
    (law : RoundingArbitrageLaw State Effect) (sAtomic sSplit : State) : Bool :=
  if law.preferHigher then
    decide (law.valueMetric sSplit > law.valueMetric sAtomic)
  else
    decide (law.valueMetric sSplit < law.valueMetric sAtomic)

/-- Cross-workflow / reentrant-callback interaction law: detects when an
interleaved execution containing at least one callback/external-reentry action
(`isCallbackAction a = true`) transitions from a valid entry state `sBefore` to
`sAfter` satisfying `isInvariantBroken sBefore sAfter = true` (e.g. reentrant
double-release or cross-module stale-balance read). -/
structure ReentrancyInteractionLaw (State Effect : Type) where
  name : String
  isCallbackAction : Effect → Bool
  isInvariantBroken : State → State → Bool
  severity : String := "critical"

/-! ## 2. First-Class `BusinessSpec` Prototype & Mixin Type -/

/-- Conjunction of every `SealedGuard` registered on a `BusinessSpec`. -/
def allSealedGuardsHold {State Effect : Type}
    (guards : List (SealedGuard State Effect)) (s : State) (e : Effect) : Prop :=
  guards.foldr (fun g acc => g.admits s e ∧ acc) True

theorem allSealedGuardsHold_nil {State Effect : Type} (s : State) (e : Effect) :
    allSealedGuardsHold ([] : List (SealedGuard State Effect)) s e = True := rfl

theorem allSealedGuardsHold_cons {State Effect : Type}
    (g : SealedGuard State Effect) (gs : List (SealedGuard State Effect))
    (s : State) (e : Effect) :
    allSealedGuardsHold (g :: gs) s e = (g.admits s e ∧ allSealedGuardsHold gs s e) := rfl

/-- First-class Business Specification Prototype bundling a kernel-sound
`Protocol State Effect` with conservation laws, sealed guards, inherited
adversarial threats, and cross-service Assume-Guarantee obligations. -/
structure BusinessSpec (State Effect : Type) where
  name : String
  protocol : Protocol State Effect
  conservation : List (ConservationLaw State) := []
  sealedGuards : List (SealedGuard State Effect) := []
  threats : List (ThreatGoal State) := []
  assumptions : List String := []
  guarantees : List String := []

derive_dictionary BusinessSpec

/-- First-class Business Mixin: a standard `LeanPoo.Prototype.Proto`
endomorphism over `BusinessSpec State Effect`. -/
abbrev BusinessMixin (State Effect : Type) :=
  Proto (BusinessSpec State Effect) (BusinessSpec State Effect) (BusinessSpec State Effect)

/-- Apply a single `BusinessMixin` to a base `BusinessSpec`. -/
@[instance_reducible] def applyBusinessMixin {State Effect : Type}
    (mixin : BusinessMixin State Effect) (base : BusinessSpec State Effect) :
    BusinessSpec State Effect :=
  mixin base base

/-- Apply an ordered list of `BusinessMixin`s (most-specific first, matching
C4/Scheme POO precedence) onto a base `BusinessSpec`. -/
@[instance_reducible] def stackBusinessMixins {State Effect : Type}
    (mixins : List (BusinessMixin State Effect)) (base : BusinessSpec State Effect) :
    BusinessSpec State Effect :=
  applyBusinessMixin (mixins.foldr compose identity) base

theorem stackBusinessMixins_nil {State Effect : Type}
    (base : BusinessSpec State Effect) :
    stackBusinessMixins [] base = base := rfl

namespace BusinessSpec

/-- A `BusinessSpec` is sealed-consistent when every authorized transition
satisfies all registered `SealedGuard`s. -/
def isSealedConsistent {State Effect : Type} (spec : BusinessSpec State Effect) : Prop :=
  ∀ s e, spec.protocol.authorized s e → allSealedGuardsHold spec.sealedGuards s e

/-- Evaluates whether any inherited `ThreatGoal` is triggered in state `s`. -/
def anyThreatActive {State Effect : Type} (spec : BusinessSpec State Effect)
    (s : State) : Bool :=
  spec.threats.any fun t => t.isAttack s

/-- Every `BusinessSpec` preserves its underlying `Protocol` invariant across
arbitrary finite `AuthorizedTrace`s via `Protocol.trace_sound`. -/
theorem trace_sound {State Effect : Type} (spec : BusinessSpec State Effect)
    {s0 s1 : State} {tr : List Effect}
    (hInit : spec.protocol.inv s0)
    (hTr : AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1) :
    spec.protocol.inv s1 :=
  spec.protocol.trace_sound hInit hTr

/-- Composing two authorized traces of a `BusinessSpec` preserves its invariant. -/
theorem compose_trace_sound {State Effect : Type} (spec : BusinessSpec State Effect)
    {a b c : State} {tr1 tr2 : List Effect}
    (hInit : spec.protocol.inv a)
    (h1 : AuthorizedTrace spec.protocol.toEffectSystem a tr1 b)
    (h2 : AuthorizedTrace spec.protocol.toEffectSystem b tr2 c) :
    spec.protocol.inv c :=
  spec.protocol.compose_trace_sound hInit h1 h2

/-- Project a `BusinessSpec`'s cross-service obligations directly into a
`LeanPoo.Verification.ContractNodeSpec` for Assume-Guarantee DAG closure. -/
def toContractNode {State Effect : Type} (spec : BusinessSpec State Effect)
    (rank : Nat) : ContractNodeSpec :=
  { id := spec.name
    rank := rank
    assumes := spec.assumptions
    guarantees := spec.guarantees }

end BusinessSpec

/-- Cross-tenant / slice non-interference predicate: effects satisfying
`disjoint` leave `project s` invariant across arbitrary authorized traces. -/
def SliceNonInterference {State Effect Slice : Type}
    (spec : BusinessSpec State Effect)
    (project : State → Slice)
    (disjoint : Effect → Prop) : Prop :=
  ∀ s0 tr s1,
    AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
    (∀ e, e ∈ tr → disjoint e) →
    project s1 = project s0

/-- Trace-level potential (Lyapunov) bound over arbitrary finite authorized
traces: starting from any valid state `s0`, every authorized trace
`s0 -[tr]-> s1` satisfies `potential s1 ≤ potential s0 + maxGain`.

Subsumes monotonic non-increasing quantities (`maxGain = 0`), bounded resource
consumption, bounded loss/slippage, and non-extractable-value invariants. -/
def TracePotentialBound {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (potential : State → Int)
    (maxGain : Int) : Prop :=
  ∀ s0 tr s1,
    spec.protocol.inv s0 →
    AuthorizedTrace spec.protocol.toEffectSystem s0 tr s1 →
    potential s1 ≤ potential s0 + maxGain

/-- Monotonic non-increasing trace potential (`maxGain = 0`). -/
abbrev NonIncreasingPotential {State Effect : Type}
    (spec : BusinessSpec State Effect)
    (potential : State → Int) : Prop :=
  TracePotentialBound spec potential 0

end LeanPoo.Business
