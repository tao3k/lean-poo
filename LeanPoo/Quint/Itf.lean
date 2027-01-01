import Lean.Data.Json
import LeanPoo.Verification.AlgorithmicRefutation

/-!
  Informal Trace Format (ITF) Counterexample Parser & Universal Replay Bridge
  (`LeanPoo.Quint.Itf`).

  Decodes standard ITF JSON traces emitted by `quint run --out-itf` (`sim`),
  `quint verify --out-itf` (`tlc` / `apalache`), and Apalache directly into
  strongly typed Lean structures (`ItfValue`, `ItfState`, `ItfTrace`), computes
  per-step state deltas (`ItfTrace.stateDiffs`), and converts discovered traces
  into the universal `leanpoo.counterexample.v1` JSON schema so counterexamples
  from ANY backend (`sim`, `tlc`, `apalache`, `BackwardSearch`) share one
  replayable wire representation.
-/

namespace LeanPoo.Quint.Itf

open LeanPoo.Verification

/-! ## 1. ITF Value & Trace Data Model -/

/-- Strongly typed ITF JSON value supporting `#bigint`, `#set`, `#map`, `#tup`,
records, lists, booleans, and strings. -/
inductive ItfValue where
  | int (v : Int)
  | bool (b : Bool)
  | str (s : String)
  | list (elems : List ItfValue)
  | set (elems : List ItfValue)
  | map (entries : List (ItfValue × ItfValue))
  | tuple (elems : List ItfValue)
  | record (fields : List (String × ItfValue))
  | null
  deriving BEq, Repr, Inhabited

/-- One concrete state snapshot inside an ITF trace. -/
structure ItfState where
  index : Nat
  actionTaken? : Option String := none
  slots : List (String × ItfValue)
  deriving BEq, Repr

/-- Complete parsed ITF trace emitted by Quint (`sim`, `tlc`, or `apalache`). -/
structure ItfTrace where
  format : String
  status : String
  source : String
  vars : List String
  states : List ItfState
  deriving BEq, Repr

/-- Per-step state variable delta between state `i` and state `i + 1`. -/
structure ItfStepDiff where
  stepIndex : Nat
  actionTaken? : Option String
  changedVars : List (String × ItfValue × ItfValue)
  deriving BEq, Repr

/-! ## 2. ITF JSON Decoder -/

private def jsonStrOpt (j : Lean.Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

private def jsonNatOpt (j : Lean.Json) (k : String) : Option Nat :=
  match j.getObjVal? k with
  | .ok (.num n) =>
      if n.exponent == 0 && n.mantissa >= 0 then some n.mantissa.toNat else none
  | _ => none

/-- Decode one ITF JSON value (handling `#bigint`, `#set`, `#map`, `#tup`,
records, lists, strings, booleans, and plain numbers). -/
partial def parseItfValue : Lean.Json → ItfValue
  | .null => .null
  | .bool b => .bool b
  | .str s => .str s
  | .num n => if n.exponent == 0 then .int n.mantissa else .str (toString n)
  | .arr xs => .list (xs.toList.map parseItfValue)
  | .obj m =>
      match m.get? "#bigint" with
      | some (.str s) => .int (s.toInt?.getD 0)
      | _ =>
        match m.get? "#set" with
        | some (.arr xs) => .set (xs.toList.map parseItfValue)
        | _ =>
          match m.get? "#tup" with
          | some (.arr xs) => .tuple (xs.toList.map parseItfValue)
          | _ =>
            match m.get? "#map" with
            | some (.arr pairs) =>
                let decoded := pairs.toList.filterMap fun p =>
                  match p with
                  | .arr arr =>
                      if arr.size == 2 then
                        some (parseItfValue arr[0]!, parseItfValue arr[1]!)
                      else none
                  | _ => none
                .map decoded
            | _ =>
                let fields := m.toList.map fun (k, v) => (k, parseItfValue v)
                .record fields

/-- Encode an `ItfValue` back into compact JSON for `leanpoo.counterexample.v1`. -/
partial def ItfValue.toJson : ItfValue → Lean.Json
  | .int v => Lean.Json.num v
  | .bool b => .bool b
  | .str s => .str s
  | .list xs => .arr (xs.map ItfValue.toJson).toArray
  | .set xs => Lean.Json.mkObj [("#set", .arr (xs.map ItfValue.toJson).toArray)]
  | .tuple xs => Lean.Json.mkObj [("#tup", .arr (xs.map ItfValue.toJson).toArray)]
  | .map entries =>
      Lean.Json.mkObj [("#map", .arr (entries.map fun (k, v) => .arr #[k.toJson, v.toJson]).toArray)]
  | .record fields => Lean.Json.mkObj (fields.map fun (k, v) => (k, v.toJson))
  | .null => .null

private def parseItfStateE (fallbackIdx : Nat) (j : Lean.Json) : Except String ItfState :=
  match j with
  | .obj m =>
      let idx :=
        match m.get? "#meta" with
        | some metaObj => (jsonNatOpt metaObj "index").getD fallbackIdx
        | none => fallbackIdx
      let actionTaken? :=
        match m.get? "mbt::action_taken" with
        | some (.str s) => if s.isEmpty then none else some s
        | _ => none
      let slots := m.toList.filterMap fun (k, v) =>
        if k == "#meta" || k == "mbt::action_taken" then none
        else some (k, parseItfValue v)
      .ok { index := idx, actionTaken? := actionTaken?, slots := slots }
  | _ => .error s!"itf-trace: state[{fallbackIdx}] must be a JSON object"

/-- Parse an ITF JSON object into `ItfTrace`. -/
def parseItfTraceJsonE (j : Lean.Json) : Except String ItfTrace := do
  let metaObj :=
    match j.getObjVal? "#meta" with
    | .ok obj => obj
    | .error _ => Lean.Json.mkObj []
  let fmt := (jsonStrOpt metaObj "format").getD "ITF"
  let status := (jsonStrOpt metaObj "status").getD "unknown"
  let source := (jsonStrOpt metaObj "source").getD ""
  let vars : List String ←
    match j.getObjVal? "vars" with
    | .ok (.arr xs) =>
        xs.toList.mapM fun x =>
          match x with
          | .str s => .ok s
          | _ => .error "itf-trace: 'vars' must be an array of strings"
    | _ => .error "itf-trace: missing 'vars' array"
  let rawStates : List Lean.Json ←
    match j.getObjVal? "states" with
    | .ok (.arr xs) => .ok xs.toList
    | _ => .error "itf-trace: missing 'states' array"
  let mut parsedStates : List ItfState := []
  let mut idx : Nat := 0
  for stJson in rawStates do
    let st ← parseItfStateE idx stJson
    parsedStates := parsedStates ++ [st]
    idx := idx + 1
  pure { format := fmt, status := status, source := source, vars := vars, states := parsedStates }

/-- Parse a raw ITF JSON string (`*.itf.json`) into `ItfTrace`. -/
def parseItfTraceE (rawJson : String) : Except String ItfTrace := do
  let j ← Lean.Json.parse rawJson
  parseItfTraceJsonE j

instance : Lean.FromJson ItfTrace where
  fromJson? := parseItfTraceJsonE

instance : Lean.ToJson ItfValue where
  toJson := ItfValue.toJson

instance : Lean.ToJson ItfStepDiff where
  toJson d :=
    Lean.Json.mkObj
      [ ("stepIndex", Lean.toJson d.stepIndex),
        ("changedVars", .arr (d.changedVars.map fun (v, before, after) =>
          Lean.Json.mkObj
            [ ("var", .str v),
              ("before", Lean.toJson before),
              ("after", Lean.toJson after) ]).toArray) ]

/-! ## 3. Slot Queries, State Diffs & Universal Counterexample Export -/

def ItfState.get? (st : ItfState) (varName : String) : Option ItfValue :=
  (st.slots.find? fun kv => kv.1 == varName).map Prod.snd

def ItfState.getInt? (st : ItfState) (varName : String) : Option Int :=
  match st.get? varName with
  | some (.int v) => some v
  | _ => none

def ItfState.getBool? (st : ItfState) (varName : String) : Option Bool :=
  match st.get? varName with
  | some (.bool b) => some b
  | _ => none

def ItfState.getStr? (st : ItfState) (varName : String) : Option String :=
  match st.get? varName with
  | some (.str s) => some s
  | _ => none

/-- True iff the ITF trace records an invariant violation (`status == "violation"`). -/
def ItfTrace.isViolation (tr : ItfTrace) : Bool :=
  tr.status == "violation"

/-- Final state of an ITF trace, if non-empty. -/
def ItfTrace.finalState? (tr : ItfTrace) : Option ItfState :=
  tr.states.reverse.head?

/-- Compute exact per-step state variable deltas across consecutive states. -/
def ItfTrace.stateDiffs (tr : ItfTrace) : List ItfStepDiff :=
  let rec go : List ItfState → List ItfStepDiff
    | [] => []
    | [_] => []
    | s1 :: s2 :: rest =>
        let changed := tr.vars.filterMap fun v =>
          match s1.get? v, s2.get? v with
          | some v1, some v2 => if v1 == v2 then none else some (v, v1, v2)
          | _, _ => none
        { stepIndex := s2.index
          actionTaken? := s2.actionTaken?
          changedVars := changed } :: go (s2 :: rest)
  go tr.states

/-- Convert an `ItfTrace` into the universal `leanpoo.counterexample.v1` JSON
witness schema for unified runtime / FFI / Agent replay. -/
def ItfTrace.toCounterexampleWitness (tr : ItfTrace) (propertyName backendName : String) :
    CounterexampleWitness :=
  let encodeState (st : ItfState) : Lean.Json :=
    Lean.Json.mkObj (("#index", Lean.Json.num st.index) :: st.slots.map fun (k, v) => (k, v.toJson))
  { kind := .optimizationRefinement
    property := propertyName
    witness := Lean.Json.mkObj
      [ ("backend", .str backendName),
        ("status", .str tr.status),
        ("source", .str tr.source),
        ("vars", .arr (tr.vars.map Lean.Json.str).toArray),
        ("states", .arr (tr.states.map encodeState).toArray) ]
    expected := .str "invariant_holds"
    actual := .str tr.status
    note := s!"ITF trace ({tr.states.length} states) discovered by Quint backend '{backendName}'" }

/-- Number of step diffs is always `states.length - 1` when `states` is non-empty. -/
theorem ItfTrace.stateDiffs_length (tr : ItfTrace) :
    tr.stateDiffs.length = tr.states.length - 1 := by
  unfold ItfTrace.stateDiffs
  suffices ∀ (xs : List ItfState), (ItfTrace.stateDiffs.go tr xs).length = xs.length - 1 by
    exact this tr.states
  intro xs
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tl =>
          simp only [ItfTrace.stateDiffs.go, List.length_cons] at ih ⊢
          omega

end LeanPoo.Quint.Itf
