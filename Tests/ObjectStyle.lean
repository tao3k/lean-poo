import LeanPoo.Object.Style
import LeanPoo.Deriving.DictionaryCompiler

/-!
Real-world multi-layer object system tests for `LeanPoo.Object.Style`:
1. C4 diamond runtime policy stack with heterogeneous slots (data, lazy final-self,
   open-recursive `super ()`, conditional short-circuiting, and function-valued slots).
2. Exact kernel equivalence between `LeanPoo.Object.Style` syntax and raw
   `LeanPoo.Object.Definition` / `Declaration.Builder`.
3. Disjoint-family composition via `mixProto`.
4. Record-style `derive_dictionary` prototype mixin stacking via `stackProto` and
   `DictionaryBridge.toPrototype_compose` commutation.
-/

namespace LeanPoo.Tests.ObjectStyle

open LeanPoo.Object
open LeanPoo.Prototype
open scoped LeanPoo.Object.Style

/-! ## 1. C4 Diamond Runtime Policy Stack -/

inductive PolicyKey where
  | workers
  | audit
  | budget
  | queueCap
  | admit
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

abbrev PolicyValue : PolicyKey → Type
  | .workers | .budget | .queueCap => Nat
  | .audit => Bool
  | .admit => Nat → Bool

def baseRuntime : Except C4.Error (Memoized PolicyKey PolicyValue) :=
  proto "BaseRuntime" do
    slot .workers ?= 1
    slot .audit := false
    slot .budget ?= 32
    slot .budget | self, super =>
      some ((super ()).getD 0 + (self .workers).getD 0 * 16)
    slot .queueCap | self =>
      some ((self .workers).getD 0 * 64)
    slot .admit | self =>
      some (fun pending => pending < (self .queueCap).getD 0)

/-- Verify exact definitional equality to raw `Object.define` / `Declaration.Builder`. -/
def baseRuntimeRaw : Except C4.Error (Memoized PolicyKey PolicyValue) :=
  Object.define "BaseRuntime" do
    Declaration.Builder.default .workers 1
    Declaration.Builder.value .audit false
    Declaration.Builder.default .budget 32
    Declaration.Builder.slot .budget (.computed fun self super =>
      some ((super ()).getD 0 + (self .workers).getD 0 * 16))
    Declaration.Builder.slot .queueCap (.self fun self =>
      some ((self .workers).getD 0 * 64))
    Declaration.Builder.slot .admit (.self fun self =>
      some (fun pending => pending < (self .queueCap).getD 0))

theorem baseRuntime_style_eq_raw : baseRuntime = baseRuntimeRaw := rfl

def runDiamondPolicy :
    Except String (List String × Option Nat × Option Nat × Option Bool × Bool × Bool) := do
  let root ← baseRuntime.mapError (fun _ => "root")
  let highThroughput ← (extend root as "HighThroughput" do
    slot .workers := 8
    slot .budget => (· * 2)).mapError (fun _ => "highThroughput")
  let strictAudit ← (proto "StrictAudit" ["BaseRuntime"] in highThroughput do
    slot .audit := true
    slot .budget => (· + 64)).mapError (fun _ => "strictAudit")
  let production ← (proto "Production" ["HighThroughput", "StrictAudit"] in strictAudit do
    pure ()).mapError (fun _ => "production")
  let admitFn ← (production.ref .admit).mapError (fun _ => "admit")
  -- Base budget with final self.workers = 8: 32 + 8*16 = 160.
  -- StrictAudit runs before HighThroughput in C4 order: (160 + 64) * 2 = 448.
  -- Final queueCap sees final self.workers = 8: 8 * 64 = 512.
  return (production.plan.precedence,
          production.read .budget,
          production.read .queueCap,
          production.read .audit,
          admitFn 511,
          admitFn 512)

#guard match runDiamondPolicy with
  | .ok (prec, budget, qcap, audit, ok511, ok512) =>
      prec == ["Production", "HighThroughput", "StrictAudit", "BaseRuntime"] &&
      budget == some 448 &&
      qcap == some 512 &&
      audit == some true &&
      ok511 == true &&
      ok512 == false
  | .error _ => false

/-! ## 2. Conditional Short-Circuit `super ()` Evaluation -/

def runConditionalSuper : Except String (Option Nat × Option Nat) := do
  let root ← (proto (PolicyKey, PolicyValue) "Root" do
    slot .workers := 4
    slot .audit := false
    slot .budget := 100).mapError (fun _ => "root")
  let guarded ← (extend root as "Guarded" do
    slot .budget | self, super =>
      if (self .audit).getD false then some 999 else super ()).mapError (fun _ => "guarded")
  let audited ← (extend guarded as "Audited" do
    slot .audit := true).mapError (fun _ => "audited")
  return (guarded.read .budget, audited.read .budget)

#guard match runConditionalSuper with
  | .ok (some 100, some 999) => true
  | _ => false

/-! ## 3. Independent Family Composition via `mixProto` -/

def runDisjointMix : Except String (List String × Option Nat × Option Bool) := do
  let storage ← (proto (PolicyKey, PolicyValue) "Storage" do
    slot .workers := 4).mapError (fun _ => "storage")
  let retry ← (proto (PolicyKey, PolicyValue) "Retry" do
    slot .budget => (· + 20)).mapError (fun _ => "retry")
  let seed ← (proto (PolicyKey, PolicyValue) "Seed" do
    slot .budget ?= 10
    slot .audit := true).mapError (fun _ => "seed")
  let service ← (mixProto "ServiceNode" [retry, seed] from storage do
    pure ()).mapError (fun _ => "service")
  return (service.plan.precedence, service.read .budget, service.read .audit)

#guard match runDisjointMix with
  | .ok (prec, budget, audit) =>
      prec == ["ServiceNode", "Storage", "Retry", "Seed"] &&
      budget == some 30 &&
      audit == some true
  | .error _ => false

/-! ## 4. Record-Style `derive_dictionary` Prototype Mixin Stacking -/

class SchedulerPolicy where
  maxBatch : Nat
  preemptQuantum : Nat
  priorityBoost : Nat → Nat

derive_dictionary SchedulerPolicy

@[instance_reducible] def baseScheduler : SchedulerPolicy where
  maxBatch := 16
  preemptQuantum := 10
  priorityBoost := fun p => p + 1

@[instance_reducible] def doubleBatchMixin : Proto SchedulerPolicy SchedulerPolicy SchedulerPolicy :=
  fun _ inherited =>
    { inherited with maxBatch := inherited.maxBatch * 2 }

@[instance_reducible] def lowLatencyMixin : Proto SchedulerPolicy SchedulerPolicy SchedulerPolicy :=
  fun _ inherited =>
    { inherited with
        preemptQuantum := inherited.preemptQuantum / 2
        priorityBoost := fun p => inherited.priorityBoost p + 3 }

@[instance_reducible] def composedScheduler : SchedulerPolicy :=
  LeanPoo.Object.Style.stackProto [lowLatencyMixin, doubleBatchMixin] baseScheduler

#guard composedScheduler.maxBatch == 32
#guard composedScheduler.preemptQuantum == 5
#guard composedScheduler.priorityBoost 4 == 8

theorem scheduler_mixins_dictionary_commute :
    let bridge := SchedulerPolicy.dictionaryBridge
    bridge.toPrototype bridge bridge (compose lowLatencyMixin doubleBatchMixin) =
      compose (bridge.toPrototype bridge bridge lowLatencyMixin)
              (bridge.toPrototype bridge bridge doubleBatchMixin) :=
  DictionaryBridge.toPrototype_compose _ _ _ _ _ _

#print axioms baseRuntime_style_eq_raw
#print axioms scheduler_mixins_dictionary_commute

#eval IO.println "OBJECT-STYLE-OK"

end LeanPoo.Tests.ObjectStyle
