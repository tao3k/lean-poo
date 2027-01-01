import LeanPoo.Business.Syntax
import LeanPoo.Business.Projection

/-!
  Self-Contained Tests for the Declarative Lean-Prolog Business DSL
  (`Tests/BusinessSyntax.lean`).

  Strictly decoupled from `Examples/`: verifies all 6 `business_refine` clauses
  (`sealed_guard:`, `idempotency:`, `conservation:`, `lifecycle:`, `threat:`,
  `contract:`) plus `sealed_rule`, `threat_query`, `economic_law`, and the
  kernel-verified nonlinear accounting primitives.
-/

namespace LeanPoo.Tests.BusinessSyntax

open LeanPoo.Business
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open scoped LeanPoo.Business.Syntax

inductive Phase where
  | open_ | settled | closed
  deriving DecidableEq, Repr

structure FixtureState where
  phase : Phase
  acctA : Nat
  acctB : Nat
  seenReqs : List Nat
  authOk : Bool
  ceiling : Nat
  deriving DecidableEq, Repr

inductive FixtureEffect where
  | transfer (reqId : Nat) (amt : Nat)
  | close
  deriving DecidableEq, Repr

def fixtureStep (s : FixtureState) (e : FixtureEffect) (s' : FixtureState) : Prop :=
  match e with
  | .transfer reqId amt =>
      amt ≤ s.acctA ∧
      s' = { s with
        phase := .settled
        acctA := s.acctA - amt
        acctB := s.acctB + amt
        seenReqs := reqId :: s.seenReqs }
  | .close =>
      s' = { s with phase := .closed }

def baseFixtureSpec : BusinessSpec FixtureState FixtureEffect :=
  { name := "fixture-ledger"
    protocol :=
      { inv := fun s => s.acctA + s.acctB = 100
        authorized := fun s e =>
          match e with
          | .transfer _ amt => amt ≤ s.acctA
          | .close => True
        transition := fixtureStep
        step_sound := by
          intro s e s' hInv _ hStep
          cases e with
          | transfer reqId amt =>
              rcases hStep with ⟨hLe, rfl⟩
              dsimp only; omega
          | close =>
              rcases hStep with rfl
              exact hInv } }

def fixtureGuard : SealedGuard FixtureState FixtureEffect :=
  sealed_rule "auth-and-ceiling" (s : FixtureState) (e : FixtureEffect)
    reason: "authenticated transfer must obey risk ceiling"
    :- s.authOk = true;
       match e with
       | .transfer _ amt => amt ≤ s.ceiling
       | .close => True

def fixtureIdempotency : IdempotencyLaw FixtureState FixtureEffect Nat :=
  { name := "transfer-req-idempotency"
    reqKey := fun | .transfer reqId _ => some reqId | .close => none
    seenKeys := fun s k => k ∈ s.seenReqs }

def fixtureConservation : ConservationLaw FixtureState :=
  { name := "ledger-total"
    total := fun s => (s.acctA : Int) + (s.acctB : Int)
    bound := fun _ => True }

def fixtureLifecycle : LifecycleLaw FixtureState Phase :=
  { name := "ledger-lifecycle"
    phaseOf := fun s => s.phase
    legalEdge := fun p q =>
      match p, q with
      | .open_, .settled => True
      | .open_, .closed => True
      | .settled, .settled => True
      | .settled, .closed => True
      | .closed, .closed => True
      | _, _ => False
    isTerminal := fun p => p == .closed }

def fixtureThreat : ThreatGoal FixtureState :=
  threat_query "conservation-broken" (s : FixtureState)
    severity: "critical"
    ?- (s.acctA + s.acctB != 100)

def fixtureAgreement : ObservationLaw FixtureState FixtureEffect Nat Nat :=
  ObservationLaw.agreement "transfer-version-agreement"
    (fun | .transfer reqId _ => some reqId | .close => none)
    (fun s => s.seenReqs.length)

def fixtureBoundedDiff : ObservationLaw FixtureState FixtureEffect Int Int :=
  ObservationLaw.boundedDiff "transfer-amount-envelope"
    (fun | .transfer _ amt => some (amt : Int) | .close => none)
    (fun s => (s.ceiling : Int))
    50

def fixtureForbidZero : SealedGuard FixtureState FixtureEffect :=
  forbid_rule "forbid-zero-transfer" (_s : FixtureState) (e : FixtureEffect)
    reason: "zero-value transfer is forbidden"
    :- match e with | .transfer _ amt => amt = 0 | .close => False

def fixtureSplitLaw : EconomicLaw (Nat × Nat) :=
  economic_law "floor-fee-split-arbitrage" (p : Nat × Nat)
    witnesses: [(50, 50), (99, 99)]
    ?- decide (((p.1 + p.2) * 100) / 10000 ≤ (p.1 * 100) / 10000 + (p.2 * 100) / 10000)

/-- Full 7-clause orthogonal `business_refine` assembly (including `forbid_rule`
and multiple specializations of `observation:`). -/
def declarativeFixtureSpec : BusinessSpec FixtureState FixtureEffect :=
  business_refine baseFixtureSpec where
    sealed_guard: fixtureGuard
    sealed_guard: fixtureForbidZero
    idempotency:  fixtureIdempotency
    observation:  fixtureAgreement
    observation:  fixtureBoundedDiff
    conservation: fixtureConservation total: 100
    lifecycle:    fixtureLifecycle
    threat:       fixtureThreat
    contract:     assumes: ["gateway-auth"] guarantees: ["ledger-conservation"]

theorem declarativeFixtureSpec_enforces_horn_premises
    (s : FixtureState) (reqId amt : Nat)
    (hAuth : declarativeFixtureSpec.protocol.authorized s (.transfer reqId amt)) :
    s.authOk = true ∧ amt ≤ s.ceiling :=
  hAuth.2

theorem declarativeFixtureSpec_blocks_forbid_rule
    (s : FixtureState) (reqId : Nat) :
    ¬ declarativeFixtureSpec.protocol.authorized s (.transfer reqId 0) := by
  intro hAuth
  exact hAuth.1.2 rfl

-- Open assume-guarantee boundary frontier (`Assumes \ Guarantees`).
#guard openAssumptions [declarativeFixtureSpec.toContractNode 1] ==
  [("fixture-ledger", "gateway-auth")]
#guard openAssumptions
  [{ id := "api-gateway", rank := 0, assumes := [], guarantees := ["gateway-auth"] },
   declarativeFixtureSpec.toContractNode 1] == []

-- Floor fee split arbitrage caught constructively on (50, 50) (`100*100/10000 = 1 > 0 + 0`).
#guard (refuteEconomicLaw fixtureSplitLaw == some (50, 50))

-- Kernel-verified nonlinear accounting primitives
#guard (exactBasisPointSplit 1000 35 10000 == (997, 3))
#guard (proRataDustDistribution 100 [1, 1, 1] == ([33, 33, 33], 1))

-- Threat query & Assume-Guarantee contract projection
#guard declarativeFixtureSpec.anyThreatActive
  { phase := .open_, acctA := 50, acctB := 49, seenReqs := [], authOk := true, ceiling := 50 } == true
#guard (declarativeFixtureSpec.toContractNode 1).assumes == ["gateway-auth"]
#guard (declarativeFixtureSpec.toContractNode 1).guarantees == ["ledger-conservation"]

#print axioms declarativeFixtureSpec_enforces_horn_premises
#print axioms declarativeFixtureSpec_blocks_forbid_rule
#print axioms exactBasisPointSplit_conserved
#print axioms ceilDiv_subadditive
#print axioms proRataDustDistribution_conserved
#print axioms withLifecycle_terminal_irreversible
#print axioms withObservation_rejects_inadmissible
#print axioms withObservation_agreement_rejects_mismatch
#print axioms withObservation_boundedDiff_rejects_excess
#print axioms IdempotencyLaw.toObservationLaw_admits_eq
#print axioms openAssumptions_empty_iff

end LeanPoo.Tests.BusinessSyntax
