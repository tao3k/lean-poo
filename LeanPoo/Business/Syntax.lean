import LeanPoo.Business.Combinators

/-!
  Declarative Lean-Prolog-Style Business Rule & Query DSL
  (`LeanPoo.Business.Syntax`).

  Provides lexically scoped (`scoped syntax`) declarative Horn-clause and
  Prolog-query abstractions over `LeanPoo.Business.{Interface,Combinators}`:

  - `sealed_rule`: Horn-clause-style non-bypassable guard (`:- p1; p2; ...`),
    compiling strictly into `SealedGuard State Effect` (conjunctive `contract-and`).
  - `forbid_rule`: Boolean complement dual of `sealed_rule` (`:- p1; p2; ...`),
    compiling into `SealedGuard` (`¬ (p1 ∧ p2 ∧ ...)`) that is downward-closed
    under arbitrary refinement (`forbid_dominates_any_refinement_stack`).
  - `threat_query`: Prolog goal query (`?- attackCond`), compiling directly into
    `ThreatGoal State` for backward goal-directed resolution (`BackwardSearch`)
    and Quint (`sim`/`tlc`) invariant projection.
  - `economic_law`: declarative relational hyperproperty over finite witnesses
    for `AlgorithmicRefutation`.
  - `business_refine`: 7-clause orthogonal POO mixin chain (`sealed_guard:`,
    `idempotency:`, `observation:`, `conservation:`, `lifecycle:`, `threat:`,
    `contract:`) compiling directly into `stackBusinessMixins`.

  Hygiene guarantees (matching `LeanPoo.Object.CodeContractSyntax`):
  - Every syntax rule is `scoped` inside `LeanPoo.Business.Syntax` and uses
    keyword-colon tokens (`reason:`, `sealed_guard:`, `idempotency:`, `threat:`,
    `assumes:`, `guarantees:`, `witnesses:`), never polluting ordinary Lean
    identifiers.
  - Zero extra evaluators or dispatchers: every macro elaborates strictly into
    verified `LeanPoo.Business` kernel primitives.
-/

namespace LeanPoo.Business.Syntax

open LeanPoo.Business

/-! ## 1. Horn-Clause Sealed Guards (`sealed_rule ... :- p1; p2; ...`) -/

/-- Scoped syntax category for semicolon-separated Horn-clause premises. -/
declare_syntax_cat businessPremiseList

scoped syntax term : businessPremiseList
scoped syntax term "; " businessPremiseList : businessPremiseList

/-- Helper syntax for expanding a Horn-clause premise list into a right-nested
conjunction `P1 ∧ (P2 ∧ ...)`. -/
scoped syntax "business_conj_premises " businessPremiseList : term

macro_rules
  | `(business_conj_premises $p:term) => `($p)
  | `(business_conj_premises $p:term ; $rest:businessPremiseList) =>
      `($p ∧ (business_conj_premises $rest))

/-- Declarative Horn-clause `SealedGuard` constructor:
```lean
sealed_rule "risk-ceiling" (s : OrderState) (e : OrderEffect)
  reason: "refund must not exceed risk ceiling"
  :- s.authVerified = true;
     match e with | .refund _ amt _ => amt ≤ s.riskCeiling | _ => True
```
Composes conjunctively via `withSealedGuard` (`contract-and`), so child
prototypes can only tighten—never weaken—inherited clauses. -/
scoped syntax "sealed_rule " term:max " (" ident " : " term ")" " (" ident " : " term ")"
    (" reason: " term:max)? " :- " businessPremiseList : term

macro_rules
  | `(sealed_rule $name ($s : $S) ($e : $E) reason: $r :- $body) =>
      `({ name := $name
          admits := fun ($s : $S) ($e : $E) => business_conj_premises $body
          reason := $r : SealedGuard $S $E })
  | `(sealed_rule $name ($s : $S) ($e : $E) :- $body) =>
      `({ name := $name
          admits := fun ($s : $S) ($e : $E) => business_conj_premises $body
          reason := "" : SealedGuard $S $E })

/-- Declarative negative policy rule (`forbid_rule`), the Boolean complement
dual of `sealed_rule`:
```lean
forbid_rule "blocked-state" (s : OrderState) (e : OrderEffect)
  reason: "forbid transitions from blocked states"
  :- s.isBlocked = true
```
Compiles into a `SealedGuard` (`¬ (p1 ∧ p2 ∧ ...)`) that remains enforced across
every finite refinement stack (`forbid_dominates_any_refinement_stack`). -/
scoped syntax "forbid_rule " term:max " (" ident " : " term ")" " (" ident " : " term ")"
    (" reason: " term:max)? " :- " businessPremiseList : term

macro_rules
  | `(forbid_rule $name ($s : $S) ($e : $E) reason: $r :- $body) =>
      `({ name := $name
          admits := fun ($s : $S) ($e : $E) => ¬ (business_conj_premises $body)
          reason := $r : SealedGuard $S $E })
  | `(forbid_rule $name ($s : $S) ($e : $E) :- $body) =>
      `({ name := $name
          admits := fun ($s : $S) ($e : $E) => ¬ (business_conj_premises $body)
          reason := "" : SealedGuard $S $E })

/-! ## 2. Prolog-Style Adversarial Threat Queries (`threat_query ... ?- ...`) -/

/-- Declarative Prolog-style adversarial goal query:
```lean
threat_query "conservation-broken" (s : OrderState)
  severity: "critical"
  ?- (s.userBal + s.merchantBal + s.feeBal != s.totalSupply)
```
Compiles to a `ThreatGoal State` consumed by `refuteBusinessThreats`
(backward goal-directed resolution from `?-` goals back to `init`). -/
scoped syntax "threat_query " term:max " (" ident " : " term ")"
    (" severity: " term:max)? " ?- " term : term

macro_rules
  | `(threat_query $name ($s : $S) severity: $sev ?- $cond) =>
      `({ name := $name
          isAttack := fun ($s : $S) => $cond
          severity := $sev : ThreatGoal $S })
  | `(threat_query $name ($s : $S) ?- $cond) =>
      `({ name := $name
          isAttack := fun ($s : $S) => $cond
          severity := "critical" : ThreatGoal $S })

/-! ## 3. Declarative Relational Economic Law (`economic_law`) -/

/-- Declarative relational/hyperproperty law over finite witness inputs:
```lean
economic_law "split-order-no-arbitrage" (p : Nat × Nat)
  witnesses: [(50, 50), (100, 100)]
  ?- decide (price (p.1 + p.2) ≤ price p.1 + price p.2)
``` -/
scoped syntax "economic_law " term:max " (" ident " : " term ")"
    " witnesses: " term:max " ?- " term : term

macro_rules
  | `(economic_law $name ($x : $In) witnesses: $ws ?- $prop) =>
      `({ name := $name
          witnesses := $ws
          holds := fun ($x : $In) => $prop : EconomicLaw $In })

/-! ## 3b. Declarative Business-Logic Design-Challenge Laws -/

/-- Declarative mandatory business workflow liveness goal (`WorkflowGoal`):
```lean
workflow_goal "dual-control-settlement" (s : VaultState)
  description: "legitimate dual-signed transfer completes"
  ?- (s.settled > 0)
``` -/
scoped syntax "workflow_goal " term:max " (" ident " : " term ")"
    (" description: " term:max)? " ?- " term : term

macro_rules
  | `(workflow_goal $name ($s : $S) description: $desc ?- $cond) =>
      `({ name := $name
          isReached := fun ($s : $S) => $cond
          description := $desc : WorkflowGoal $S })
  | `(workflow_goal $name ($s : $S) ?- $cond) =>
      `({ name := $name
          isReached := fun ($s : $S) => $cond
          description := "" : WorkflowGoal $S })

/-- Declarative split-order / smurfing / sub-additivity bypass law
(`SplitBypassLaw`):
```lean
split_law "daily-cap-smurfing" (s0 : VaultState) (s1 : VaultState) (big : VaultAction)
  severity: "critical"
  ?- (s1.withdrawn - s0.withdrawn > s0.txLimit)
``` -/
scoped syntax "split_law " term:max " (" ident " : " term ")" " (" ident " : " term ")"
    " (" ident " : " term ")" (" severity: " term:max)? " ?- " term : term

macro_rules
  | `(split_law $name ($s0 : $S) ($s1 : $_S1) ($big : $E) severity: $sev ?- $cond) =>
      `({ name := $name
          isBypass := fun ($s0 : $S) ($s1 : $S) ($big : $E) => $cond
          severity := $sev : SplitBypassLaw $S $E })
  | `(split_law $name ($s0 : $S) ($s1 : $_S1) ($big : $E) ?- $cond) =>
      `({ name := $name
          isBypass := fun ($s0 : $S) ($s1 : $S) ($big : $E) => $cond
          severity := "critical" : SplitBypassLaw $S $E })

/-- Declarative 2-sequence order-dependence / replay arbitrage law
(`SequenceArbitrageLaw`):
```lean
arbitrage_law "refund-replay-double-credit" (s0 : OrderState) (s1 : OrderState) (s2 : OrderState)
  kind: "replay-vulnerability"
  severity: "critical"
  ?- (s2.refunded > s1.refunded)
``` -/
scoped syntax "arbitrage_law " term:max " (" ident " : " term ")" " (" ident " : " term ")"
    " (" ident " : " term ")" (" kind: " term:max)? (" severity: " term:max)? " ?- " term : term

macro_rules
  | `(arbitrage_law $name ($s0 : $S) ($s1 : $_S1) ($s2 : $_S2) kind: $k severity: $sev ?- $cond) =>
      `({ name := $name
          isArbitrage := fun ($s0 : $S) ($s1 : $S) ($s2 : $S) => $cond
          kind := $k
          severity := $sev : SequenceArbitrageLaw $S _ })
  | `(arbitrage_law $name ($s0 : $S) ($s1 : $_S1) ($s2 : $_S2) kind: $k ?- $cond) =>
      `({ name := $name
          isArbitrage := fun ($s0 : $S) ($s1 : $S) ($s2 : $S) => $cond
          kind := $k
          severity := "critical" : SequenceArbitrageLaw $S _ })
  | `(arbitrage_law $name ($s0 : $S) ($s1 : $_S1) ($s2 : $_S2) severity: $sev ?- $cond) =>
      `({ name := $name
          isArbitrage := fun ($s0 : $S) ($s1 : $S) ($s2 : $S) => $cond
          kind := "order-arbitrage"
          severity := $sev : SequenceArbitrageLaw $S _ })
  | `(arbitrage_law $name ($s0 : $S) ($s1 : $_S1) ($s2 : $_S2) ?- $cond) =>
      `({ name := $name
          isArbitrage := fun ($s0 : $S) ($s1 : $S) ($s2 : $S) => $cond
          kind := "order-arbitrage"
          severity := "critical" : SequenceArbitrageLaw $S _ })

/-- Declarative nonlinear-arithmetic / integer-rounding / fee-dust arbitrage law
(`RoundingArbitrageLaw`):
```lean
rounding_law "fee-dust-underpayment" (s : VaultState)
  metric: s.feesCollected
  direction: lower
  severity: "critical"
``` -/
scoped syntax "rounding_law " term:max " (" ident " : " term ")" " metric: " term
    " direction: " ("higher" <|> "lower") (" severity: " term:max)? : term

macro_rules
  | `(rounding_law $name ($s : $S) metric: $m direction: higher severity: $sev) =>
      `({ name := $name
          valueMetric := fun ($s : $S) => $m
          preferHigher := true
          severity := $sev : RoundingArbitrageLaw $S _ })
  | `(rounding_law $name ($s : $S) metric: $m direction: lower severity: $sev) =>
      `({ name := $name
          valueMetric := fun ($s : $S) => $m
          preferHigher := false
          severity := $sev : RoundingArbitrageLaw $S _ })
  | `(rounding_law $name ($s : $S) metric: $m direction: higher) =>
      `({ name := $name
          valueMetric := fun ($s : $S) => $m
          preferHigher := true
          severity := "critical" : RoundingArbitrageLaw $S _ })
  | `(rounding_law $name ($s : $S) metric: $m direction: lower) =>
      `({ name := $name
          valueMetric := fun ($s : $S) => $m
          preferHigher := false
          severity := "critical" : RoundingArbitrageLaw $S _ })

/-- Declarative reentrant-callback / cross-workflow interaction law
(`ReentrancyInteractionLaw`):
```lean
reentrancy_law "escrow-callback-double-release" (a : Action) (s0 : State) (s1 : State)
  callback: (a == .callbackRelease)
  severity: "critical"
  ?- (s1.released > s0.deposited)
``` -/
scoped syntax "reentrancy_law " term:max " (" ident " : " term ")" " (" ident " : " term ")"
    " (" ident " : " term ")" " callback: " term (" severity: " term:max)? " ?- " term : term

macro_rules
  | `(reentrancy_law $name ($a : $E) ($s0 : $S) ($s1 : $_S1) callback: $cb severity: $sev ?- $cond) =>
      `({ name := $name
          isCallbackAction := fun ($a : $E) => $cb
          isInvariantBroken := fun ($s0 : $S) ($s1 : $S) => $cond
          severity := $sev : ReentrancyInteractionLaw $S $E })
  | `(reentrancy_law $name ($a : $E) ($s0 : $S) ($s1 : $_S1) callback: $cb ?- $cond) =>
      `({ name := $name
          isCallbackAction := fun ($a : $E) => $cb
          isInvariantBroken := fun ($s0 : $S) ($s1 : $S) => $cond
          severity := "critical" : ReentrancyInteractionLaw $S $E })

/-! ## 4. Composable POO Mixin Refinement Block (`business_refine`) -/

/-- Scoped syntax category for individual clauses in a `business_refine` block. -/
declare_syntax_cat businessClause

scoped syntax "sealed_guard: " term : businessClause
scoped syntax "idempotency: " term : businessClause
scoped syntax "observation: " term : businessClause
scoped syntax "conservation: " term " total: " term : businessClause
scoped syntax "lifecycle: " term : businessClause
scoped syntax "threat: " term : businessClause
scoped syntax "contract: " "assumes: " term " guarantees: " term : businessClause

/-- Compile a single `businessClause` into a `BusinessMixin`. -/
scoped syntax "business_clause_mixin " businessClause : term

macro_rules
  | `(business_clause_mixin sealed_guard: $g) => `(withSealedGuard $g)
  | `(business_clause_mixin idempotency: $law) => `(withIdempotency $law)
  | `(business_clause_mixin observation: $law) => `(withObservation $law)
  | `(business_clause_mixin conservation: $law total: $tot) => `(withConservation $law $tot)
  | `(business_clause_mixin lifecycle: $law) => `(withLifecycle $law)
  | `(business_clause_mixin threat: $t) => `(withThreat $t)
  | `(business_clause_mixin contract: assumes: $as guarantees: $gs) =>
      `(withAssumeGuarantee $as $gs)

/-- Declarative POO mixin refinement block composing any sequence of sealed
guards, idempotency laws, `$appendOnly` threat queries, and cross-service
Assume-Guarantee obligations onto a base `BusinessSpec`:
```lean
business_refine baseOrderSpec where
  sealed_guard: riskCeilingGuard
  idempotency:  refundIdempotencyLaw
  threat:       conservationBrokenThreat
  contract:     assumes: ["gateway-auth-verified"] guarantees: ["order-conservation"]
```
Elaborates directly to `stackBusinessMixins [...] base`. -/
scoped syntax "business_refine " term " where " businessClause+ : term

macro_rules
  | `(business_refine $base where $clauses:businessClause*) => do
      let mixins ← clauses.mapM fun c => `(business_clause_mixin $c)
      `(stackBusinessMixins [$mixins,*] $base)

end LeanPoo.Business.Syntax
