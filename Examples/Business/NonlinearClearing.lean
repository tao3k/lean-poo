import LeanPoo.Business.Metatheory
import LeanPoo.Business.Projection
import LeanPoo.Quint.Emit

/-!
  Complex Business Case 1: Multi-Party Nonlinear Clearing, Basis-Point Fee
  Waterfall, Pro-Rata Liquidation Pool & 2-Trace Flash-Split Non-Arbitrage
  (`Examples/Business/NonlinearClearing.lean`).

  Empirical GitHub-Issue Lineage (Real Failure Classes in SMT-First Verifiers):
  - `dafny-lang/dafny#1248`: Z3 multiplicative associativity matching loops.
  - `dafny-lang/dafny#1764`: Nonlinear arithmetic timeout on division/percentage splits.
  - `dafny-lang/dafny#4760`: Boogie crash under `--disable-nonlinear-arithmetic`.
  - `dafny-lang/dafny#6158`: Unsoundness under complex loop invariants.
  - `dafny-lang/dafny#1628`: Spurious single-method counterexamples.

  Demonstrates how `LeanPoo.Business` solves all five failure classes strictly
  inside the Lean 4 kernel (`0 sorryAx`, `0 native_decide`, zero SMT in TCB):
  1. Multi-account clearing conservation across nonlinear basis-point fee splits
     and arbitrary multi-creditor pro-rata liquidation (`proRataDustDistribution`).
  2. Constructive refutation of two subtle real-world vulnerabilities:
     - **Vuln A (Truncation Dust Leak)**: dropping fractional remainder during
       multi-creditor liquidation drains vault reserves (caught by `refuteBusinessThreats`
       + `refuteEconomicLaw` + `leanpoo.counterexample.v1` JSON export).
     - **Vuln B (2-Trace Flash-Split Fee Rounding Arbitrage)**: splitting one
       trade `a + b` into two smaller trades under floor-rounded bps fees yields
       strictly lower fees (`floor((a+b)*bps/D) > floor(a*bps/D) + floor(b*bps/D)`),
       caught constructively on concrete witness `(99, 99)`!
  3. Universal kernel proof of the **Ceiling-Rounded Fee Fix**:
     `∀ a b bps denom, 0 < denom → ceilFee (a + b) ≤ ceilFee a + ceilFee b`
     via `ceilDiv_subadditive` — universally eliminating split-order fee arbitrage
     over all `Nat` without SMT heuristics or manual Z3 trigger annotations.
  4. Single-source non-SMT Quint (`sim`/`tlc`) projection with automatic frame coverage.
-/

namespace LeanPoo.Examples.Business.NonlinearClearing

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Quint
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open scoped LeanPoo.Business.Syntax

/-! ## 1. Domain Model: 4-Account Clearing House & Liquidation Pool -/

inductive PoolPhase where
  | active
  | liquidating
  | settled
  deriving DecidableEq, Repr

structure ClearingState where
  phase : PoolPhase
  traderBal : Nat
  counterpartyBal : Nat
  feeVault : Nat
  dustPool : Nat
  totalSupply : Nat
  executedIds : List Nat
  feeBps : Nat
  maxSingleTrade : Nat
  deriving DecidableEq, Repr

inductive ClearingEffect where
  | clearTrade (reqId : Nat) (amount : Nat)
  | liquidateProRata (reqId : Nat) (weights : List Nat)
  | finalizePool
  deriving DecidableEq, Repr

def clearingTotal (s : ClearingState) : Int :=
  (s.traderBal : Int) + (s.counterpartyBal : Int) + (s.feeVault : Int) + (s.dustPool : Int)

def clearingConservationInv (s : ClearingState) : Prop :=
  s.traderBal + s.counterpartyBal + s.feeVault + s.dustPool = s.totalSupply ∧
    s.feeBps ≤ 10000

/-- Kernel-verified clearing transition using `exactBasisPointSplit` and
`proRataDustDistribution`: every single unit of value (including pro-rata
truncation dust) is explicitly accounted for. -/
def safeClearingStep (s : ClearingState) (e : ClearingEffect) (s' : ClearingState) : Prop :=
  match e with
  | .clearTrade reqId amt =>
      s.phase = .active ∧
      amt ≤ s.traderBal ∧
      s.feeBps ≤ 10000 ∧
      s' = { s with
        traderBal := s.traderBal - amt
        counterpartyBal := s.counterpartyBal + (exactBasisPointSplit amt s.feeBps 10000).1
        feeVault := s.feeVault + (exactBasisPointSplit amt s.feeBps 10000).2
        executedIds := reqId :: s.executedIds }
  | .liquidateProRata reqId weights =>
      s.phase = .active ∧
      s' = { s with
        phase := .liquidating
        traderBal := 0
        counterpartyBal := s.counterpartyBal + (proRataDustDistribution s.traderBal weights).1.sum
        dustPool := s.dustPool + (proRataDustDistribution s.traderBal weights).2
        executedIds := reqId :: s.executedIds }
  | .finalizePool =>
      s.phase = .liquidating ∧
      s' = { s with phase := .settled }

/-- Base clearing protocol with kernel-proved nonlinear conservation (zero SMT!). -/
def baseClearingSpec : BusinessSpec ClearingState ClearingEffect :=
  { name := "nonlinear-clearing-base"
    protocol :=
      { inv := clearingConservationInv
        authorized := fun s e =>
          match e with
          | .clearTrade _ amt => s.phase = .active ∧ amt ≤ s.traderBal
          | .liquidateProRata _ _ => s.phase = .active
          | .finalizePool => s.phase = .liquidating
        transition := safeClearingStep
        step_sound := by
          intro s e s' hInv _ hStep
          rcases hInv with ⟨hSum, hBps⟩
          cases e with
          | clearTrade reqId amt =>
              rcases hStep with ⟨_, hLe, hBps', rfl⟩
              have hSplit := exactBasisPointSplit_conserved amt s.feeBps 10000 (by omega) hBps'
              refine ⟨?_, hBps⟩
              dsimp only
              omega
          | liquidateProRata reqId weights =>
              rcases hStep with ⟨_, rfl⟩
              have hDist := proRataDustDistribution_conserved s.traderBal weights
              refine ⟨?_, hBps⟩
              dsimp only
              omega
          | finalizePool =>
              rcases hStep with ⟨_, rfl⟩
              exact ⟨hSum, hBps⟩ } }

/-! ## 2. Declarative Policy & Lifecycle Refinement via `business_refine` -/

def tradeLimitGuard : SealedGuard ClearingState ClearingEffect :=
  sealed_rule "trade-risk-cap" (s : ClearingState) (e : ClearingEffect)
    reason: "single trade must stay within clearing risk ceiling and bps bound"
    :- s.feeBps ≤ 10000;
       match e with
       | .clearTrade _ amt => 0 < amt ∧ amt ≤ s.maxSingleTrade
       | .liquidateProRata _ weights => weights ≠ []
       | .finalizePool => True

def clearingIdempotency : IdempotencyLaw ClearingState ClearingEffect Nat :=
  { name := "clearing-req-idempotency"
    reqKey := fun
      | .clearTrade reqId _ => some reqId
      | .liquidateProRata reqId _ => some reqId
      | .finalizePool => none
    seenKeys := fun s k => k ∈ s.executedIds }

def clearingLifecycle : LifecycleLaw ClearingState PoolPhase :=
  { name := "clearing-pool-lifecycle"
    phaseOf := fun s => s.phase
    legalEdge := fun p q =>
      match p, q with
      | .active, .active => True
      | .active, .liquidating => True
      | .liquidating, .settled => True
      | .settled, .settled => True
      | _, _ => False
    isTerminal := fun p => p == .settled }

def clearingConservationLaw : ConservationLaw ClearingState :=
  { name := "four-account-clearing-supply"
    total := clearingTotal
    bound := fun s => s.feeBps ≤ 10000 }

def dustLeakThreat : ThreatGoal ClearingState :=
  threat_query "clearing-conservation-broken" (s : ClearingState)
    severity: "critical"
    ?- (s.traderBal + s.counterpartyBal + s.feeVault + s.dustPool != s.totalSupply)

/-- Full production clearing spec assembled declaratively with `business_refine`. -/
def productionClearingSpec (supply : Int) : BusinessSpec ClearingState ClearingEffect :=
  business_refine baseClearingSpec where
    sealed_guard: tradeLimitGuard
    idempotency:  clearingIdempotency
    conservation: clearingConservationLaw total: supply
    lifecycle:    clearingLifecycle
    threat:       dustLeakThreat
    contract:     assumes: ["margin-oracle-fresh", "gateway-auth-verified"]
                  guarantees: ["clearing-supply-conserved", "liquidation-dust-accounted"]

/-- **Zero-Reproof Trace Soundness**: `productionClearingSpec` preserves 4-account
nonlinear clearing conservation across arbitrary finite `AuthorizedTrace`s. -/
theorem productionClearingSpec_trace_sound (supply : Nat)
    {s0 s1 : ClearingState} {tr : List ClearingEffect}
    (hInit : clearingConservationInv s0)
    (hSupply : s0.totalSupply = supply)
    (hTr : AuthorizedTrace (productionClearingSpec supply).protocol.toEffectSystem s0 tr s1) :
    clearingConservationInv s1 ∧ clearingTotal s1 = supply := by
  have hRef : BusinessRefines (productionClearingSpec supply) baseClearingSpec := by
    apply stackBusinessMixins_refines
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (withSealedGuard_conservative _).refines
    · exact (withIdempotency_conservative _).refines
    · exact withConservation_policyMixin _ _
    · exact withLifecycle_policyMixin _
    · exact (withThreat_conservative _).refines
    · exact (withAssumeGuarantee_conservative _ _).refines
  have hBaseInv : clearingConservationInv s1 :=
    baseClearingSpec.trace_sound hInit (hRef.trace_inclusion hTr)
  have hTotEq : clearingTotal s1 = supply := by
    have hInvAll := (productionClearingSpec supply).trace_sound
      ⟨⟨hInit, trivial⟩, ⟨by dsimp only [clearingConservationLaw, clearingTotal]; have := hInit.1; omega, hInit.2⟩⟩ hTr
    exact hInvAll.2.1
  exact ⟨hBaseInv, hTotEq⟩

/-! ## 3. Vulnerability A: Pro-Rata Truncation Dust Leak (Caught Constructively) -/

/-- Buggy pro-rata payout that discards per-creditor integer-division remainders
instead of routing residual dust into `dustPool`. -/
def buggyProRataPayouts (pool : Nat) (weights : List Nat) : List Nat :=
  let totalW := weights.sum
  if totalW = 0 then [] else weights.map fun w => (pool * w) / totalW

def buggyProRataConservedLaw : EconomicLaw (Nat × List Nat) :=
  economic_law "pro-rata-zero-dust-leak" (inp : Nat × List Nat)
    witnesses: [(100, [1, 1, 1]), (1000, [3, 3, 3])]
    ?- decide ((buggyProRataPayouts inp.1 inp.2).sum == inp.1)

/-- Kernel disproof: naive integer-division pro-rata liquidation leaks dust! -/
theorem vulnA_proRata_dust_leak_disproved :
    ¬ (∀ inp : Nat × List Nat, buggyProRataConservedLaw.holds inp = true) :=
  refuteEconomicLaw_disproves buggyProRataConservedLaw (100, [1, 1, 1]) (by decide)

/-- Finite-state model of the buggy liquidation vault losing dust on step 1,
refuted constructively via backward Prolog resolution (`refuteBusinessThreats`). -/
structure FinVault where
  trader : Nat
  payouts : Nat
  dust : Nat
  supply : Nat
  deriving DecidableEq, Repr

inductive FinVaultAct where
  | buggyLiquidate
  deriving DecidableEq, Repr

def buggyVaultSpec : BusinessSpec FinVault FinVaultAct :=
  { name := "buggy-pro-rata-vault"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [threat_query "vault-dust-leak" (s : FinVault)
        ?- (s.trader + s.payouts + s.dust != s.supply)] }

def buggyVaultSys : BackwardSystem FinVault FinVaultAct :=
  { isInit := fun s => s == { trader := 100, payouts := 0, dust := 0, supply := 100 }
    stepRel := fun s a s' =>
      match a with
      | .buggyLiquidate =>
          s == { trader := 100, payouts := 0, dust := 0, supply := 100 } &&
          s' == { trader := 0, payouts := (buggyProRataPayouts 100 [1, 1, 1]).sum,
                  dust := 0, supply := 100 }
    predecessors := fun s' =>
      if s' == { trader := 0, payouts := 99, dust := 0, supply := 100 } then
        [(.buggyLiquidate, { trader := 100, payouts := 0, dust := 0, supply := 100 })]
      else []
    pred_sound := by
      intro s' a s hMem
      by_cases hEq : (s' == { trader := 0, payouts := 99, dust := 0, supply := 100 }) = true
      · simp only [hEq, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨_, rfl⟩
        cases a
        have hS' : s' = { trader := 0, payouts := 99, dust := 0, supply := 100 } :=
          eq_of_beq hEq
        subst hS'
        rfl
      · simp [hEq] at hMem }

def buggyVaultStates : List FinVault :=
  [{ trader := 100, payouts := 0, dust := 0, supply := 100 },
   { trader := 0, payouts := 99, dust := 0, supply := 100 }]

def vulnAExpectedTrace : AttackTrace FinVault FinVaultAct :=
  { initial := { trader := 100, payouts := 0, dust := 0, supply := 100 }
    steps := [(.buggyLiquidate, { trader := 0, payouts := 99, dust := 0, supply := 100 })] }

theorem vulnA_backward_refutation_disproves_safety :
    ¬ (∀ s, Reachable buggyVaultSys.isInit buggyVaultSys.stepRel s →
        buggyVaultSpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety buggyVaultSpec buggyVaultSys buggyVaultStates 4 16
    vulnAExpectedTrace rfl

def vulnACounterexampleJson : CounterexampleWitness :=
  exportEconomicCounterexample buggyProRataConservedLaw (100, [1, 1, 1])
    (fun (pool, ws) => Lean.Json.mkObj [("pool", Lean.toJson pool), ("weights", Lean.toJson ws)])
    (Lean.toJson (100 : Nat)) (Lean.toJson (99 : Nat))
    "Naive pro-rata integer division drops 1 unit of dust on pool=100, weights=[1,1,1]"

/-! ## 4. Vulnerability B: 2-Trace Flash-Split Fee Rounding Arbitrage & Universal Fix -/

/-- Buggy floor-rounded basis-point fee (`⌊amt * bps / 10000⌋`): vulnerable to
2-trace order splitting (`fee(a + b) > fee(a) + fee(b)`). -/
def buggyFloorFee (amt bps : Nat) : Nat :=
  (amt * bps) / 10000

def flashSplitArbitrageLaw : EconomicLaw (Nat × Nat) :=
  economic_law "flash-split-fee-no-arbitrage" (p : Nat × Nat)
    witnesses: [(50, 50), (99, 99), (150, 150)]
    ?- decide (buggyFloorFee (p.1 + p.2) 100 ≤ buggyFloorFee p.1 100 + buggyFloorFee p.2 100)

/-- Kernel disproof of floor-rounded fee non-arbitrage: `(50, 50)` pays fee `0 + 0 = 0`
instead of `1` on combined trade `100` (`100 * 100 / 10000 = 1`)! -/
theorem vulnB_flash_split_arbitrage_disproved :
    ¬ (∀ p : Nat × Nat, flashSplitArbitrageLaw.holds p = true) :=
  refuteEconomicLaw_disproves flashSplitArbitrageLaw (50, 50) rfl

/-- **Root-Cause Fixed Fee Schedule**: ceiling-rounded basis-point fee
`⌈amt * bps / denom⌉`. -/
def fixedCeilFee (amt bps denom : Nat) : Nat :=
  ceilDiv (amt * bps) denom

/-- **Universal Kernel Proof of Split-Order Fee Non-Arbitrage**: for ALL
`a b bps denom : Nat` with `0 < denom`, splitting a trade into two smaller
trades can NEVER reduce total fees (`fixedCeilFee (a + b) ≤ fixedCeilFee a + fixedCeilFee b`).
Proved strictly inside Lean's kernel via `ceilDiv_subadditive` with zero SMT! -/
theorem fixedCeilFee_no_split_arbitrage (a b bps denom : Nat) (hd : 0 < denom) :
    fixedCeilFee (a + b) bps denom ≤ fixedCeilFee a bps denom + fixedCeilFee b bps denom := by
  unfold fixedCeilFee
  rw [Nat.add_mul]
  exact ceilDiv_subadditive (a * bps) (b * bps) denom hd

/-! ## 5. Single-Source Non-SMT Quint (`sim`/`tlc`) Projection -/

def clearingQntSpec : QntSpec :=
  QntSpec.stack
    [ projectThreatInvariants
        [ ("clearing_conservation_broken",
            QntExpr.ne
              (QntExpr.add
                (QntExpr.add
                  (QntExpr.add (.var "traderBal") (.var "counterpartyBal"))
                  (.var "feeVault"))
                (.var "dustPool"))
              (.var "supply")) ]
    , QntSpec.addActions
        [ { name := "clear_trade_10"
            guards := [QntExpr.ge (.var "traderBal") (.int 10)]
            updates :=
              [ ("traderBal", QntExpr.sub (.var "traderBal") (.int 10))
              , ("counterpartyBal", QntExpr.add (.var "counterpartyBal") (.int 9))
              , ("feeVault", QntExpr.add (.var "feeVault") (.int 1)) ] }
        , { name := "liquidate_3_way"
            guards := [QntExpr.eq (.var "traderBal") (.int 100)]
            updates :=
              [ ("traderBal", .int 0)
              , ("counterpartyBal", QntExpr.add (.var "counterpartyBal") (.int 99))
              , ("dustPool", QntExpr.add (.var "dustPool") (.int 1)) ] } ]
    , QntSpec.addVars
        [ { name := "traderBal", ty := .int, init := .int 100 }
        , { name := "counterpartyBal", ty := .int, init := .int 0 }
        , { name := "feeVault", ty := .int, init := .int 0 }
        , { name := "dustPool", ty := .int, init := .int 0 }
        , { name := "supply", ty := .int, init := .int 100 } ]
    ] (QntSpec.empty "nonlinear_clearing")

theorem clearingQntSpec_frame_complete :
    ∀ act ∈ clearingQntSpec.actions, ∀ v ∈ clearingQntSpec.vars,
      v.name ∈ act.updatedVars ∨ v.name ∈ clearingQntSpec.frameVars act := by
  intro act _ v hv
  exact frameVars_cover_all_vars clearingQntSpec act v hv

/-! ## 6. Self-Verification Checks & Kernel Axiom Audit -/

#guard strictNonSmtQuintProfile.includeApalache == false
#guard (refuteEconomicLaw buggyProRataConservedLaw == some (100, [1, 1, 1]))
#guard (refuteBusinessThreats buggyVaultSpec buggyVaultSys buggyVaultStates 4 16 == .refuted vulnAExpectedTrace)
#guard (refuteEconomicLaw flashSplitArbitrageLaw == some (50, 50))
#guard (CounterexampleWitness.fromJson? vulnACounterexampleJson.toJson).isSome
#guard ((clearingQntSpec.emitModule.splitOn "module nonlinear_clearing").length > 1)
#guard ((clearingQntSpec.emitModule.splitOn "no_clearing_conservation_broken").length > 1)

#print axioms productionClearingSpec_trace_sound
#print axioms vulnA_proRata_dust_leak_disproved
#print axioms vulnA_backward_refutation_disproves_safety
#print axioms vulnB_flash_split_arbitrage_disproved
#print axioms fixedCeilFee_no_split_arbitrage
#print axioms clearingQntSpec_frame_complete

end LeanPoo.Examples.Business.NonlinearClearing
