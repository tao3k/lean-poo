import LeanPoo.Prototype.Compose
import Lean.Data.Json

/-!
  POO Prototype JSON Engine (`LeanPoo.Verification.JsonProto`).
  Total, deterministic, kernel-verified (`0 sorryAx`, `0 native_decide`)
  Prototype-Oriented JSON engine strictly beyond Jsonnet:
  1. C3 diamond-deduplicated `extends` linearization (`linearizeProtoOrderE`).
  2. Late-bound `${self.<a.b>}` / `${super.<a.b>}` + structured `{"$ref": "..."}`.
  3. Prototype matrix `$variants` + array element broadcast `$each`.
  4. C4 non-bypassable contracts: `$sealed`, `$appendOnly`, `$min`, `$max`, `$required`
     (enforced recursively across nested objects).
  5. Cross-file structured `{"$import": "path#dotted.path", "prefix": ..., "append": ...}`.
-/

namespace LeanPoo.Verification

open LeanPoo.Prototype

/-! ## 1. Low-Level JSON Object & Dotted-Path Primitives -/

/-- Extract key-value entries from a JSON object (empty list for non-objects). -/
def jObjEntries (j : Lean.Json) : List (String × Lean.Json) :=
  match j with
  | .obj m => m.toList
  | _ => []

/-- Lookup key `k` in an association list of JSON object fields. -/
def jLookup? (kvs : List (String × Lean.Json)) (k : String) : Option Lean.Json :=
  match kvs.find? fun kv => kv.1 == k with
  | some (_, v) => some v
  | none => none

/-- Update or append key `k` in an association list of JSON object fields. -/
def jSetKey (kvs : List (String × Lean.Json)) (k : String) (v : Lean.Json) :
    List (String × Lean.Json) :=
  let rec go : List (String × Lean.Json) → List (String × Lean.Json)
    | [] => [(k, v)]
    | (k', v') :: rest =>
        if k' == k then (k, v) :: rest else (k', v') :: go rest
  go kvs

/-- Remove keys in `dropKeys` from the top level of a JSON object. -/
def jDropKeys (j : Lean.Json) (dropKeys : List String) : Lean.Json :=
  match j with
  | .obj m => Lean.Json.mkObj (m.toList.filter fun kv => !dropKeys.contains kv.1)
  | other => other

/-- Strip trailing `+` from an additive Jsonnet/POO slot name (`"foo+" -> some "foo"`). -/
def jStripTrailingPlus? (k : String) : Option String :=
  if k.endsWith "+" && k.length > 1 then
    some (String.ofList k.toList.dropLast)
  else
    none

private def dedupStr (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Lookup a dotted path (`"a.b.c"`) inside a JSON object, returning the raw
structured `Lean.Json` value (supports arrays, objects, and scalars). -/
def jGetDottedPath? (obj : Lean.Json) (dotted : String) : Option Lean.Json :=
  let parts := (dotted.splitOn ".").filter (!·.isEmpty)
  parts.foldl (fun (cur? : Option Lean.Json) seg =>
    match cur? with
    | some (.obj m) => jLookup? m.toList seg
    | _ => none) (some obj)

/-- Extract a string-array meta-slot (`"$sealed"`, `"$appendOnly"`, `"$required"`). -/
def jMetaStringList (obj : Lean.Json) (metaKey : String) : List String :=
  match obj.getObjVal? metaKey with
  | .ok (.arr xs) =>
      xs.toList.filterMap fun x =>
        match x with
        | .str s => if s.isEmpty then none else some s
        | _ => none
  | _ => []

/-- Extract a natural-number value from a JSON number if it is a non-negative integer. -/
def jNatOfJson? : Lean.Json → Option Nat
  | .num n =>
      if n.exponent == 0 && n.mantissa >= 0 then some n.mantissa.toNat else none
  | _ => none

/-- Extract the `"$min"` monotonic numeric-floor map `(slotName, minNat)` from `obj`. -/
def jMetaMinMap (obj : Lean.Json) : List (String × Nat) :=
  match obj.getObjVal? "$min" with
  | .ok (.obj m) =>
      m.toList.filterMap fun (k, v) =>
        match jNatOfJson? v with
        | some n => if k.isEmpty then none else some (k, n)
        | none => none
  | _ => []

private def lookupMin? (mins : List (String × Nat)) (k : String) : Option Nat :=
  match mins.find? fun kv => kv.1 == k with
  | some (_, n) => some n
  | none => none

private def mergeMinMaps (a b : List (String × Nat)) : List (String × Nat) :=
  b.foldl (fun acc (k, v) =>
    match lookupMin? acc k with
    | some old =>
        acc.map fun (k', v') => if k' == k then (k', max old v) else (k', v')
    | none => acc ++ [(k, v)]) a

/-- Extract the `"$max"` monotonic numeric-ceiling map `(slotName, maxNat)` from `obj`. -/
def jMetaMaxMap (obj : Lean.Json) : List (String × Nat) :=
  match obj.getObjVal? "$max" with
  | .ok (.obj m) =>
      m.toList.filterMap fun (k, v) =>
        match jNatOfJson? v with
        | some n => if k.isEmpty then none else some (k, n)
        | none => none
  | _ => []

private def mergeMaxMaps (a b : List (String × Nat)) : List (String × Nat) :=
  b.foldl (fun acc (k, v) =>
    match lookupMin? acc k with
    | some old =>
        acc.map fun (k', v') => if k' == k then (k', min old v) else (k', v')
    | none => acc ++ [(k, v)]) a

/-- Flatten all scalar leaf paths of a JSON object into `(dottedPath, renderedValue)`
pairs (e.g. `("backend", "kqueue")`, `("paths.io", "lib/_os_io")`) with bounded depth. -/
def collectScalarPathsFuel : Nat → String → Lean.Json → List (String × String)
  | 0, _, _ => []
  | _, pfx, .str s => if pfx.isEmpty then [] else [(pfx, s)]
  | _, pfx, .num n => if pfx.isEmpty then [] else [(pfx, toString n)]
  | _, pfx, .bool b => if pfx.isEmpty then [] else [(pfx, if b then "true" else "false")]
  | fuel + 1, pfx, .obj m =>
      m.toList.flatMap fun (k, v) =>
        if k.startsWith "$" then []
        else
          let childPfx := if pfx.isEmpty then k else pfx ++ "." ++ k
          collectScalarPathsFuel fuel childPfx v
  | _, _, _ => []

/-- Collect all dotted scalar paths from `obj` (depth cap 16). -/
def collectScalarPaths (obj : Lean.Json) : List (String × String) :=
  collectScalarPathsFuel 16 "" obj

private def substPrefixPaths (ns : String) (slots : List (String × String)) (s : String) : String :=
  slots.foldl (fun acc (k, v) => acc.replace ("${" ++ ns ++ "." ++ k ++ "}") v) s

private def extractRefPath? (ns : String) (j : Lean.Json) : Option String :=
  match j with
  | .obj m =>
      match m.toList with
      | [("$ref", .str p)] =>
          let pfx := ns ++ "."
          if p.startsWith pfx then some (p.drop pfx.length).toString else none
      | _ => none
  | _ => none

private def interpolateJsonFuel : Nat → String → Lean.Json → List (String × String) → Lean.Json → Lean.Json
  | 0, _, _, _, j => j
  | _, _, _, _, .null => .null
  | _, _, _, _, .bool b => .bool b
  | _, _, _, _, .num n => .num n
  | _, ns, _, slots, .str s => .str (substPrefixPaths ns slots s)
  | fuel + 1, ns, envObj, slots, .arr xs =>
      .arr (xs.map (interpolateJsonFuel fuel ns envObj slots))
  | fuel + 1, ns, envObj, slots, .obj m =>
      match extractRefPath? ns (.obj m) with
      | some dotted =>
          match jGetDottedPath? envObj dotted with
          | some targetVal => targetVal
          | none => .obj m
      | none =>
          Lean.Json.mkObj (m.toList.map fun (k, v) =>
            if ns == "self" && k == "$each" then (k, v)
            else (k, interpolateJsonFuel fuel ns envObj slots v))

/-- Interpolate BOTH `${<ns>.<dotted.path>}` string templates AND structured
`{"$ref": "<ns>.<dotted.path>"}` value splices across `target` against `envObj`. -/
def interpolateProtoPaths (ns : String) (envObj target : Lean.Json) : Lean.Json :=
  let slots := collectScalarPaths envObj
  interpolateJsonFuel 32 ns envObj slots target

/-! ## 2. C4 Sealed, Append-Only, Monotonic `$min`/`$max`, & `$required` POO Merge -/

private def isProtoPolicyMetaKey (k : String) : Bool :=
  k == "$sealed" || k == "$appendOnly" || k == "$required" || k == "$min" || k == "$max" || k == "$each"

/-- Enforce C4 non-bypassable contract policies for a single child slot `(k, v)`
against inherited `sealed`, `appendOnly`, `minFloors`, `maxCeilings`, and `baseEntries`. -/
def checkOneSlotPolicyE (baseEntries : List (String × Lean.Json))
    (sealed appendOnly : List String) (minFloors maxCeilings : List (String × Nat))
    (k : String) (v : Lean.Json) (ctx : String) : Except String Unit :=
  if isProtoPolicyMetaKey k then
    .ok ()
  else
    match jStripTrailingPlus? k with
    | some baseKey =>
        if sealed.contains baseKey then
          .error s!"{ctx}: cannot modify '$sealed' slot '{baseKey}' via '{k}'"
        else
          .ok ()
    | none =>
        if sealed.contains k then
          .error s!"{ctx}: cannot overwrite '$sealed' slot '{k}'"
        else if appendOnly.contains k && (jLookup? baseEntries k).isSome then
          .error s!"{ctx}: slot '{k}' is '$appendOnly'; use '{k}+' to extend instead of replacing"
        else
          let minChk : Except String Unit :=
            match lookupMin? minFloors k with
            | none => .ok ()
            | some floor =>
                match jNatOfJson? v with
                | some n =>
                    if n < floor then
                      .error s!"{ctx}: slot '{k}' value {n} violates '$min' floor {floor}"
                    else .ok ()
                | none =>
                    .error s!"{ctx}: slot '{k}' has '$min' floor {floor} and must be a non-negative integer"
          match minChk with
          | .error err => .error err
          | .ok () =>
              match lookupMin? maxCeilings k with
              | none => .ok ()
              | some cap =>
                  match jNatOfJson? v with
                  | some n =>
                      if n > cap then
                        .error s!"{ctx}: slot '{k}' value {n} violates '$max' ceiling {cap}"
                      else .ok ()
                  | none =>
                      .error s!"{ctx}: slot '{k}' has '$max' ceiling {cap} and must be a non-negative integer"

/-- Check every entry of a child patch against inherited C4 slot policies. -/
def checkSlotPoliciesE (baseEntries : List (String × Lean.Json))
    (sealed appendOnly : List String) (minFloors maxCeilings : List (String × Nat))
    (childEntries : List (String × Lean.Json)) (ctx : String) : Except String Unit :=
  match childEntries with
  | [] => .ok ()
  | (k, v) :: rest =>
      match checkOneSlotPolicyE baseEntries sealed appendOnly minFloors maxCeilings k v ctx with
      | .error err => .error err
      | .ok () => checkSlotPoliciesE baseEntries sealed appendOnly minFloors maxCeilings rest ctx

/-- Recursive C4-checked POO prototype merge:
1. Enforces parent `"$sealed"`, `"$appendOnly"`, `"$min"`, and `"$max"` at every nesting depth.
2. Resolves `${super.<path>}` and `{"$ref": "super.<path>"}` in `override` against `base`.
3. Propagates `"$sealed"`, `"$appendOnly"`, `"$required"` (union), `"$min"` (pointwise `max`),
   and `"$max"` (pointwise `min`) monotonically down the prototype chain. -/
def jsonCheckedMergeFuelE : Nat → Lean.Json → Lean.Json → String → Except String Lean.Json
  | 0, _, override, _ => .ok override
  | fuel + 1, .obj b, .obj o, ctx => do
      let base : Lean.Json := .obj b
      let sealed := jMetaStringList base "$sealed"
      let appendOnly := jMetaStringList base "$appendOnly"
      let minFloors := jMetaMinMap base
      let maxCeilings := jMetaMaxMap base
      checkSlotPoliciesE b.toList sealed appendOnly minFloors maxCeilings o.toList ctx
      let resolvedOverride := interpolateProtoPaths "super" base (.obj o)
      match resolvedOverride with
      | .obj ro =>
          let merged ← ro.toList.foldlM (fun acc (k, v) =>
            if k == "$sealed" || k == "$appendOnly" || k == "$required" then
              let prev := jMetaStringList (Lean.Json.mkObj acc) k
              let next := jMetaStringList (.obj ro) k
              let unioned := dedupStr (prev ++ next)
              .ok (jSetKey acc k (.arr (unioned.map Lean.Json.str).toArray))
            else if k == "$min" then
              let prev := jMetaMinMap (Lean.Json.mkObj acc)
              let next := jMetaMinMap (.obj ro)
              let mergedMins := mergeMinMaps prev next
              .ok (jSetKey acc k (Lean.Json.mkObj (mergedMins.map fun (mk, mv) => (mk, Lean.Json.num mv))))
            else if k == "$max" then
              let prev := jMetaMaxMap (Lean.Json.mkObj acc)
              let next := jMetaMaxMap (.obj ro)
              let mergedMaxs := mergeMaxMaps prev next
              .ok (jSetKey acc k (Lean.Json.mkObj (mergedMaxs.map fun (mk, mv) => (mk, Lean.Json.num mv))))
            else
              match jStripTrailingPlus? k, v with
              | some baseKey, .arr ovs =>
                  match jLookup? acc baseKey with
                  | some (.arr bvs) => .ok (jSetKey acc baseKey (.arr (bvs ++ ovs)))
                  | some (.obj bm) =>
                      if (jLookup? bm.toList "$import").isSome then
                        let prevApp :=
                          match jLookup? bm.toList "append" with
                          | some (.arr avs) => avs
                          | _ => #[]
                        let nextBm := jSetKey bm.toList "append" (.arr (prevApp ++ ovs))
                        .ok (jSetKey acc baseKey (Lean.Json.mkObj nextBm))
                      else .ok (jSetKey acc baseKey (.arr ovs))
                  | _ => .ok (jSetKey acc baseKey (.arr ovs))
              | _, _ =>
                  match jLookup? acc k, v with
                  | some (.obj bv), .obj ov => do
                      let sub ← jsonCheckedMergeFuelE fuel (.obj bv) (.obj ov) s!"{ctx}.{k}"
                      .ok (jSetKey acc k sub)
                  | _, _ => .ok (jSetKey acc k v)) b.toList
          .ok (Lean.Json.mkObj merged)
      | other => .ok other
  | _ + 1, _, override, _ => .ok override

/-- C4-checked POO prototype merge (depth cap 64, recursive across nested objects). -/
def jsonCheckedMergeE (base override : Lean.Json) (ctx : String) : Except String Lean.Json :=
  jsonCheckedMergeFuelE 64 base override ctx

/-- Compose a base-to-child list of JSON prototype layers under C4 contracts
and `${super.<path>}` delegation. -/
def composeCheckedJsonLayersE (layers : List Lean.Json) (ctx : String) :
    Except String Lean.Json :=
  layers.foldlM (fun acc layer => jsonCheckedMergeE acc layer ctx) (Lean.Json.mkObj [])

/-! ## 3. Structural `$required` Validation & `$each` Array Broadcast -/

private def jsonSlotPresentNonEmpty (obj : Lean.Json) (slot : String) : Bool :=
  match jGetDottedPath? obj slot with
  | none => false
  | some .null => false
  | some (.str s) => !s.trimAscii.toString.isEmpty
  | some (.arr xs) => !xs.isEmpty
  | some _ => true

/-- Verify that every slot listed in `"$required"` is present and non-empty on
`obj`, failing closed on the first missing or empty required slot. -/
def validateRequiredSlotsListE (obj : Lean.Json) (reqSlots : List String) (ctx : String) :
    Except String Unit :=
  match reqSlots with
  | [] => .ok ()
  | s :: rest =>
      if jsonSlotPresentNonEmpty obj s then
        validateRequiredSlotsListE obj rest ctx
      else
        .error s!"{ctx}: missing or empty '$required' slot '{s}'"

/-- Validate `"$required"` constraints declared on `obj`. -/
def validateRequiredSlotsE (obj : Lean.Json) (ctx : String) : Except String Unit :=
  validateRequiredSlotsListE obj (jMetaStringList obj "$required") ctx

private def protoMetaKeys : List String :=
  ["extends", "$variants", "$sealed", "$appendOnly", "$required", "$min", "$max", "$each"]

private def stripProtoMetaFuel : Nat → Lean.Json → Lean.Json
  | 0, j => j
  | fuel + 1, .obj m =>
      Lean.Json.mkObj (m.toList.filterMap fun (k, v) =>
        if protoMetaKeys.contains k then none
        else some (k, stripProtoMetaFuel fuel v))
  | fuel + 1, .arr xs => .arr (xs.map (stripProtoMetaFuel fuel))
  | _ + 1, scalar => scalar

/-- Strip top-level POO meta-slots (`extends`, `$variants`, `$sealed`, `$appendOnly`,
`$required`, `$min`, `$max`, `$each`) while preserving nested template registries. -/
def stripProtoMeta (j : Lean.Json) : Lean.Json :=
  jDropKeys j protoMetaKeys

/-- Recursively strip POO meta-slots from an entire materialized JSON tree
(for clean human/machine inspection dumps after all template expansion completes). -/
def stripProtoMetaDeep (j : Lean.Json) : Lean.Json :=
  stripProtoMetaFuel 32 j

/-- Apply `"$each": { "<arraySlot>": <elemProto> }` onto every element of each
named array slot using full C4 `jsonCheckedMergeE` + `${self.*}` + `$required`
validation, eliminating repeated per-element boilerplate across suites. -/
def applyEachProtosE (obj : Lean.Json) (ctx : String) : Except String Lean.Json :=
  match obj.getObjVal? "$each" with
  | .error _ => .ok obj
  | .ok (.obj eachMap) =>
      match obj with
      | .obj m => do
          let mut entries := m.toList
          for (arrKey, elemProto) in eachMap.toList do
            match jLookup? entries arrKey with
            | some (.arr elems) =>
                let mut outElems : List Lean.Json := []
                let mut eIdx : Nat := 0
                for el in elems.toList do
                  let merged ← jsonCheckedMergeE elemProto el s!"{ctx}.{arrKey}[{eIdx}]"
                  let interp := interpolateProtoPaths "parent" obj (interpolateProtoPaths "self" merged merged)
                  validateRequiredSlotsE interp s!"{ctx}.{arrKey}[{eIdx}]"
                  outElems := outElems ++ [stripProtoMeta interp]
                  eIdx := eIdx + 1
                entries := jSetKey entries arrKey (.arr outElems.toArray)
            | some _ => throw s!"{ctx}.$each.{arrKey}: target slot must be a JSON array"
            | none => pure ()
          pure (Lean.Json.mkObj entries)
      | other => .ok other
  | .ok _ => .error s!"{ctx}: '$each' must be a JSON object mapping array slot names to prototypes"

/-! ## 4. Diamond-Deduplicated C3-Style Ancestor Linearization -/

/-- Parse optional `"extends"` field as a list of non-empty parent names. -/
def parseProtoExtendsE (obj : Lean.Json) (ctx : String) : Except String (List String) :=
  match obj.getObjVal? "extends" with
  | .error _ => .ok []
  | .ok (.str s) =>
      let t := s.trimAscii.toString
      if t.isEmpty then .error s!"{ctx}: 'extends' must be non-empty" else .ok [t]
  | .ok (.arr xs) => do
      let mut out : List String := []
      for x in xs do
        match x with
        | .str s =>
            let t := s.trimAscii.toString
            if t.isEmpty then throw s!"{ctx}: 'extends' entries must be non-empty"
            out := out ++ [t]
        | _ => throw s!"{ctx}: 'extends' array must contain JSON strings"
      pure out
  | .ok _ => .error s!"{ctx}: 'extends' must be a JSON string or array of strings"

/-- Compute the diamond-deduplicated ancestor linearization (base-first,
left-to-right mixin order, `name` last) for a named prototype in `env`.
Fails closed on cycles and unknown prototype names. -/
def linearizeProtoOrderE (env : List (String × Lean.Json)) (ctx : String) :
    Nat → List String → String → Except String (List String)
  | 0, _, name =>
      .error s!"{ctx}: prototype inheritance depth exceeded while linearizing '{name}'"
  | fuel + 1, visiting, name =>
      if visiting.contains name then
        .error s!"{ctx}: circular 'extends' reference involving '{name}'"
      else
        match jLookup? env name with
        | none => .error s!"{ctx}: unknown prototype '{name}'"
        | some raw => do
            let parents ← parseProtoExtendsE raw s!"{ctx}.{name}"
            let parentOrders ←
              parents.mapM fun p => linearizeProtoOrderE env ctx fuel (name :: visiting) p
            pure (dedupStr (parentOrders.flatten ++ [name]))

/-- Materialize a named prototype from `env` by applying its diamond-deduplicated
ancestor linearization in order under C4 contracts and `${super.<path>}`. -/
def resolveLinearizedProtoE (env : List (String × Lean.Json)) (ctx : String)
    (name : String) : Except String Lean.Json := do
  let order ← linearizeProtoOrderE env ctx (env.length + 2) [] name
  let layers ← order.mapM fun nm =>
    match jLookup? env nm with
    | some raw => pure (jDropKeys raw ["extends"])
    | none => throw s!"{ctx}: internal missing linearized prototype '{nm}'"
  composeCheckedJsonLayersE layers s!"{ctx}.{name}"

/-- Resolve every user-declared prototype in `userEnv` against `userEnv ++ baseEnv`
using diamond-deduplicated linearization and C4 contract enforcement. -/
def resolveLinearizedProtoMapE (baseEnv userEnv : List (String × Lean.Json)) (ctx : String) :
    Except String (List (String × Lean.Json)) :=
  userEnv.mapM fun (k, _) => do
    let v ← resolveLinearizedProtoE (userEnv ++ baseEnv) ctx k
    pure (k, v)

/-! ## 5. Prototype Expansion (`$variants`, `$each`, `$required`, Overlays) -/

/-- Finalize a fully merged prototype instance: interpolate `${self.<path>}` and
`{"$ref": "self.<path>"}`, and when `stripMeta = true` (final materialization
after any `targetOverrides`/`ruleOverrides`), broadcast `"$each"` prototypes
across array elements, validate `"$required"` slots, and strip `$`-meta keys. -/
def finalizeProtoInstanceE (j : Lean.Json) (ctx : String) (stripMeta : Bool) :
    Except String Lean.Json := do
  let interp := interpolateProtoPaths "self" j j
  if stripMeta then
    let withEach ← applyEachProtosE interp ctx
    let interp2 := interpolateProtoPaths "self" withEach withEach
    validateRequiredSlotsE interp2 ctx
    pure (stripProtoMeta interp2)
  else
    pure interp

/-- Expand a prototype instance (target or premise rule) against materialized
`templates`, supporting `extends`, `$variants`, `$each`, `$ref`, `$sealed`,
`$appendOnly`, `$min`, `$required`, `${super.<path>}`, and `${self.<path>}`. -/
def expandProtoWithVariantsE (templates : List (String × Lean.Json)) (rawObj : Lean.Json)
    (ctx : String) (stripMeta : Bool := true) : Except String (List Lean.Json) := do
  let parents ← parseProtoExtendsE rawObj ctx
  let parentOrders ← parents.mapM fun p =>
    linearizeProtoOrderE templates ctx (templates.length + 2) [] p
  let order := dedupStr parentOrders.flatten
  let parentObjs ← order.mapM fun p =>
    match jLookup? templates p with
    | some tpl => pure (jDropKeys tpl ["extends"])
    | none => throw s!"{ctx}: unknown prototype template '{p}'"
  let ownNoExt := jDropKeys rawObj ["extends", "$variants"]
  let baseComposed ← composeCheckedJsonLayersE (parentObjs ++ [ownNoExt]) ctx
  match rawObj.getObjVal? "$variants" with
  | .error _ =>
      let fin ← finalizeProtoInstanceE baseComposed ctx stripMeta
      pure [fin]
  | .ok (.arr arr) =>
      if arr.isEmpty then
        throw s!"{ctx}: '$variants' must be a non-empty JSON array"
      else do
        let mut out : List Lean.Json := []
        let mut vIdx : Nat := 0
        for v in arr.toList do
          match v with
          | .obj _ =>
              let vctx := s!"{ctx}.$variants[{vIdx}]"
              let merged ← jsonCheckedMergeE baseComposed v vctx
              let fin ← finalizeProtoInstanceE merged vctx stripMeta
              out := out ++ [fin]
              vIdx := vIdx + 1
          | _ =>
              throw s!"{ctx}.$variants[{vIdx}]: variant entry must be a JSON object"
        pure out
  | .ok _ =>
      throw s!"{ctx}: '$variants' must be a JSON array of objects"

private def protoNameOfJson (j : Lean.Json) : Option String :=
  match j.getObjVal? "name" with
  | .ok (.str s) => some s.trimAscii.toString
  | _ => none

/-- Apply declarative POO overlay patches (`ruleOverrides` / `targetOverrides`)
by object `"name"`, enforcing fail-closed unknown-name rejection AND C4
`"$sealed"` / `"$appendOnly"` / `"$min"` / `"$required"` non-bypassability.
When `stripMeta = false`, leaves meta-slots intact so IO loaders can resolve
cross-file `$import` nodes before final `$each`/`$required` validation. -/
def applyCheckedOverridesE (overrides : List (String × Lean.Json))
    (items : List Lean.Json) (ctx : String) (stripMeta : Bool := true) :
    Except String (List Lean.Json) := do
  if overrides.isEmpty then
    items.mapM fun item => finalizeProtoInstanceE item ctx stripMeta
  else
    let knownNames := items.filterMap protoNameOfJson
    let unknown := (overrides.map Prod.fst).filter fun n => !knownNames.contains n
    if !unknown.isEmpty then
      throw s!"{ctx}: unknown target/rule override(s): {String.intercalate ", " unknown}"
    else
      items.mapM fun item =>
        match protoNameOfJson item with
        | some nm =>
            match jLookup? overrides nm with
            | some patch => do
                let merged ← jsonCheckedMergeE item patch s!"{ctx}.{nm}"
                finalizeProtoInstanceE merged s!"{ctx}.{nm}" stripMeta
            | none => finalizeProtoInstanceE item s!"{ctx}.{nm}" stripMeta
        | none => finalizeProtoInstanceE item ctx stripMeta

/-! ## 6. Kernel-Proved Soundness Theorems (`0 sorryAx`, `0 native_decide`) -/

private theorem checkSlotPoliciesE_rejects_of_entry (baseEntries : List (String × Lean.Json))
    (sealed appendOnly : List String) (minFloors maxCeilings : List (String × Nat))
    (entries : List (String × Lean.Json)) (ctx k : String) (v : Lean.Json)
    (hMem : (k, v) ∈ entries)
    (hBad : (checkOneSlotPolicyE baseEntries sealed appendOnly minFloors maxCeilings k v ctx).isOk = false) :
    (checkSlotPoliciesE baseEntries sealed appendOnly minFloors maxCeilings entries ctx).isOk = false := by
  induction entries with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      unfold checkSlotPoliciesE
      simp only [List.mem_cons] at hMem
      rcases hMem with hEq | hTail
      · cases hEq
        cases hOne : checkOneSlotPolicyE baseEntries sealed appendOnly minFloors maxCeilings k v ctx with
        | error _ => rfl
        | ok _ => rw [hOne] at hBad; cases hBad
      · cases checkOneSlotPolicyE baseEntries sealed appendOnly minFloors maxCeilings k' v' ctx with
        | error _ => rfl
        | ok _ => exact ih hTail

/-- C4 Non-Bypassability Theorem 1: overwriting any parent `"$sealed"` slot in a
child prototype or AI-agent overlay ALWAYS fails closed. -/
theorem jsonCheckedMergeE_rejects_sealed_override
    (b o : Std.TreeMap.Raw String Lean.Json compare) (ctx k : String) (v : Lean.Json)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hSealed : (jMetaStringList (.obj b) "$sealed").contains k = true) :
    (jsonCheckedMergeE (.obj b) (.obj o) ctx).isOk = false := by
  have hOne : (checkOneSlotPolicyE b.toList (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) k v ctx).isOk = false := by
    unfold checkOneSlotPolicyE
    rw [hNotMeta]
    simp only [Bool.false_eq_true, ↓reduceIte, hNoPlus, hSealed]
    rfl
  unfold jsonCheckedMergeE jsonCheckedMergeFuelE
  have hChk := checkSlotPoliciesE_rejects_of_entry b.toList
    (jMetaStringList (.obj b) "$sealed") (jMetaStringList (.obj b) "$appendOnly")
    (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) o.toList ctx k v hMem hOne
  cases h : checkSlotPoliciesE b.toList (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) o.toList ctx with
  | ok _ => rw [h] at hChk; cases hChk
  | error _ => simp [h, bind, Except.bind, Except.isOk, Except.toBool]

/-- C4 Non-Bypassability Theorem 2: destructively replacing any initialized parent
`"$appendOnly"` slot (instead of extending via `"<slot>+"`) ALWAYS fails closed. -/
theorem jsonCheckedMergeE_rejects_appendOnly_replace
    (b o : Std.TreeMap.Raw String Lean.Json compare) (ctx k : String) (v : Lean.Json)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hApp : (jMetaStringList (.obj b) "$appendOnly").contains k = true)
    (hPresent : (jLookup? b.toList k).isSome = true) :
    (jsonCheckedMergeE (.obj b) (.obj o) ctx).isOk = false := by
  have hOne : (checkOneSlotPolicyE b.toList (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) k v ctx).isOk = false := by
    unfold checkOneSlotPolicyE
    rw [hNotMeta]
    simp only [Bool.false_eq_true, ↓reduceIte, hNoPlus, hApp, hPresent, Bool.and_true]
    cases (jMetaStringList (.obj b) "$sealed").contains k <;> rfl
  unfold jsonCheckedMergeE jsonCheckedMergeFuelE
  have hChk := checkSlotPoliciesE_rejects_of_entry b.toList
    (jMetaStringList (.obj b) "$sealed") (jMetaStringList (.obj b) "$appendOnly")
    (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) o.toList ctx k v hMem hOne
  cases h : checkSlotPoliciesE b.toList (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) o.toList ctx with
  | ok _ => rw [h] at hChk; cases hChk
  | error _ => simp [h, bind, Except.bind, Except.isOk, Except.toBool]

/-- C4 Monotonic Numeric Floor Theorem 3: setting a slot below its parent
`"$min"` floor in any child prototype or AI-agent overlay ALWAYS fails closed. -/
theorem jsonCheckedMergeE_rejects_below_min
    (b o : Std.TreeMap.Raw String Lean.Json compare) (ctx k : String) (v : Lean.Json)
    (floor n : Nat)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hFloor : lookupMin? (jMetaMinMap (.obj b)) k = some floor)
    (hVal : jNatOfJson? v = some n)
    (hLt : n < floor) :
    (jsonCheckedMergeE (.obj b) (.obj o) ctx).isOk = false := by
  have hOne : (checkOneSlotPolicyE b.toList (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) k v ctx).isOk = false := by
    unfold checkOneSlotPolicyE
    rw [hNotMeta]
    simp only [Bool.false_eq_true, ↓reduceIte, hNoPlus, hFloor, hVal, hLt]
    cases (jMetaStringList (.obj b) "$sealed").contains k with
    | true => rfl
    | false =>
        cases ((jMetaStringList (.obj b) "$appendOnly").contains k && (jLookup? b.toList k).isSome) <;> rfl
  unfold jsonCheckedMergeE jsonCheckedMergeFuelE
  have hChk := checkSlotPoliciesE_rejects_of_entry b.toList
    (jMetaStringList (.obj b) "$sealed") (jMetaStringList (.obj b) "$appendOnly")
    (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) o.toList ctx k v hMem hOne
  cases h : checkSlotPoliciesE b.toList (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) o.toList ctx with
  | ok _ => rw [h] at hChk; cases hChk
  | error _ => simp [h, bind, Except.bind, Except.isOk, Except.toBool]

/-- C4 Monotonic Numeric Ceiling Theorem 3b: setting a slot above its parent
`"$max"` ceiling in any child prototype or AI-agent overlay ALWAYS fails closed. -/
theorem jsonCheckedMergeE_rejects_above_max
    (b o : Std.TreeMap.Raw String Lean.Json compare) (ctx k : String) (v : Lean.Json)
    (cap n : Nat)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta : isProtoPolicyMetaKey k = false)
    (hNoPlus : jStripTrailingPlus? k = none)
    (hCap : lookupMin? (jMetaMaxMap (.obj b)) k = some cap)
    (hVal : jNatOfJson? v = some n)
    (hGt : n > cap) :
    (jsonCheckedMergeE (.obj b) (.obj o) ctx).isOk = false := by
  have hOne : (checkOneSlotPolicyE b.toList (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) k v ctx).isOk = false := by
    unfold checkOneSlotPolicyE
    rw [hNotMeta]
    simp only [Bool.false_eq_true, ↓reduceIte, hNoPlus, hCap, hVal, hGt]
    cases (jMetaStringList (.obj b) "$sealed").contains k with
    | true => rfl
    | false =>
        cases ((jMetaStringList (.obj b) "$appendOnly").contains k && (jLookup? b.toList k).isSome) with
        | true => rfl
        | false =>
            cases lookupMin? (jMetaMinMap (.obj b)) k with
            | none => rfl
            | some floor =>
                by_cases hLt : n < floor <;> simp [hLt] <;> rfl
  unfold jsonCheckedMergeE jsonCheckedMergeFuelE
  have hChk := checkSlotPoliciesE_rejects_of_entry b.toList
    (jMetaStringList (.obj b) "$sealed") (jMetaStringList (.obj b) "$appendOnly")
    (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) o.toList ctx k v hMem hOne
  cases h : checkSlotPoliciesE b.toList (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") (jMetaMinMap (.obj b)) (jMetaMaxMap (.obj b)) o.toList ctx with
  | ok _ => rw [h] at hChk; cases hChk
  | error _ => simp [h, bind, Except.bind, Except.isOk, Except.toBool]

/-- Structural Contract Theorem 4: any missing or empty `"$required"` slot fails closed. -/
theorem validateRequiredSlotsListE_rejects_missing (obj : Lean.Json)
    (reqSlots : List String) (ctx s : String)
    (hMem : s ∈ reqSlots)
    (hMiss : jsonSlotPresentNonEmpty obj s = false) :
    (validateRequiredSlotsListE obj reqSlots ctx).isOk = false := by
  induction reqSlots with
  | nil => cases hMem
  | cons hd tl ih =>
      unfold validateRequiredSlotsListE
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTail
      · simp [hMiss, Except.isOk, Except.toBool]
      · cases jsonSlotPresentNonEmpty obj hd with
        | true => exact ih hTail
        | false => rfl

/-- C3 Linearization Cycle Theorem: any cyclic `extends` chain fails closed. -/
theorem linearizeProtoOrderE_rejects_cycle (env : List (String × Lean.Json))
    (ctx : String) (fuel : Nat) (visiting : List String) (name : String)
    (hMem : visiting.contains name = true) :
    (linearizeProtoOrderE env ctx (fuel + 1) visiting name).isOk = false := by
  unfold linearizeProtoOrderE
  rw [hMem]
  rfl

/-- C3 Linearization Unknown-Parent Theorem: referencing a prototype absent from
`env` fails closed. -/
theorem linearizeProtoOrderE_rejects_unknown (env : List (String × Lean.Json))
    (ctx : String) (fuel : Nat) (visiting : List String) (name : String)
    (hNotVis : visiting.contains name = false)
    (hNone : jLookup? env name = none) :
    (linearizeProtoOrderE env ctx (fuel + 1) visiting name).isOk = false := by
  unfold linearizeProtoOrderE
  rw [hNotVis, hNone]
  rfl

end LeanPoo.Verification
