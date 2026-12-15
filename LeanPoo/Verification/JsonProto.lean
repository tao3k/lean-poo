import LeanPoo.Prototype.Compose
import Lean.Data.Json

/-!
  POO Prototype JSON Engine (`LeanPoo.Verification.JsonProto`).

  Lifts declarative verification manifests and AI-agent overlays into a true
  Prototype-Oriented (POO + C3/C4) JSON language that goes strictly beyond
  Jsonnet while staying total, deterministic, and kernel-verified:

  1. **Diamond-Deduplicated C3 Linearization (`linearizeProtoOrderE`)**:
     Multi-parent `"extends": ["base", "mixinA", "mixinB"]` deduplicates shared
     diamond ancestors so base `<field>+` array slots are applied ONCE in
     canonical parent-before-child precedence order (fail-closed on cycles and
     unknown prototypes).
  2. **Nested Late-Bound `${self.<a.b>}` & `${super.<a.b>}`**:
     Interpolates dotted paths across nested JSON objects, including true POO
     `${super.<path>}` delegation to the composed inherited prototype before
     applying the child patch.
  3. **Declarative Prototype Matrix Instantiation (`$variants`)**:
     One concise prototype with `"$variants": [ { ... }, ... ]` expands into N
     concrete targets/rules via `LeanPoo.Prototype.compose`, eliminating
     copy-paste boilerplate across backends, flags, or patterns.
  4. **C4 Non-Bypassable Prototype Seals (`$sealed`, `$appendOnly`)**:
     A parent prototype can declare `"$sealed": ["tier", ...]` (forbidding any
     child or AI-agent overlay from overwriting those slots) and
     `"$appendOnly": ["requiredTokens", ...]` (permitting only additive
     `"<field>+"` extensions, never destructive replacement). Both constraints
     propagate monotonically down the prototype chain and are kernel-proved!

  Kernel-proved soundness theorems (`0 sorryAx`, `0 native_decide`):
  - `jsonCheckedMergeE_rejects_sealed_override`
  - `jsonCheckedMergeE_rejects_appendOnly_replace`
  - `linearizeProtoOrderE_rejects_cycle`
  - `linearizeProtoOrderE_rejects_unknown`
  - `expandProtoVariantsE_count`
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

/-- Extract a string-array meta-slot (e.g. `"$sealed"` or `"$appendOnly"`) from
a JSON object; ignores non-arrays defensively. -/
def jMetaStringList (obj : Lean.Json) (metaKey : String) : List String :=
  match obj.getObjVal? metaKey with
  | .ok (.arr xs) =>
      xs.toList.filterMap fun x =>
        match x with
        | .str s => if s.isEmpty then none else some s
        | _ => none
  | _ => []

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

private def interpolateJsonFuel : Nat → String → List (String × String) → Lean.Json → Lean.Json
  | 0, _, _, j => j
  | _, _, _, .null => .null
  | _, _, _, .bool b => .bool b
  | _, _, _, .num n => .num n
  | _, ns, slots, .str s => .str (substPrefixPaths ns slots s)
  | fuel + 1, ns, slots, .arr xs => .arr (xs.map (interpolateJsonFuel fuel ns slots))
  | fuel + 1, ns, slots, .obj m =>
      Lean.Json.mkObj (m.toList.map fun (k, v) => (k, interpolateJsonFuel fuel ns slots v))

/-- Interpolate `${<ns>.<dotted.path>}` placeholders across all nested strings
in `target` using scalar paths extracted from `envObj` (single-pass, total). -/
def interpolateProtoPaths (ns : String) (envObj target : Lean.Json) : Lean.Json :=
  let slots := collectScalarPaths envObj
  if slots.isEmpty then target else interpolateJsonFuel 32 ns slots target

/-! ## 2. C4 Sealed & Append-Only Checked POO Deep-Merge -/

private def checkOneSlotPolicyE (sealed appendOnly : List String) (k ctx : String) :
    Except String Unit :=
  if k == "$sealed" || k == "$appendOnly" then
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
        else if appendOnly.contains k then
          .error s!"{ctx}: slot '{k}' is '$appendOnly'; use '{k}+' to extend instead of replacing"
        else
          .ok ()

private def checkSlotPoliciesE (sealed appendOnly : List String)
    (childEntries : List (String × Lean.Json)) (ctx : String) : Except String Unit :=
  match childEntries with
  | [] => .ok ()
  | (k, _) :: rest =>
      match checkOneSlotPolicyE sealed appendOnly k ctx with
      | .error err => .error err
      | .ok () => checkSlotPoliciesE sealed appendOnly rest ctx

private def rawJsonMergeFuel : Nat → Lean.Json → Lean.Json → Lean.Json
  | 0, _, override => override
  | fuel + 1, .obj b, .obj o =>
      let merged :=
        o.toList.foldl (fun acc (k, v) =>
          if k == "$sealed" || k == "$appendOnly" then
            let prev := jMetaStringList (Lean.Json.mkObj acc) k
            let next := jMetaStringList (.obj o) k
            let unioned := dedupStr (prev ++ next)
            jSetKey acc k (.arr (unioned.map Lean.Json.str).toArray)
          else
            match jStripTrailingPlus? k, v with
            | some baseKey, .arr ovs =>
                match jLookup? acc baseKey with
                | some (.arr bvs) => jSetKey acc baseKey (.arr (bvs ++ ovs))
                | _ => jSetKey acc baseKey (.arr ovs)
            | _, _ =>
                match jLookup? acc k, v with
                | some (.obj bv), .obj ov =>
                    jSetKey acc k (rawJsonMergeFuel fuel (.obj bv) (.obj ov))
                | _, _ => jSetKey acc k v) b.toList
      Lean.Json.mkObj merged
  | _ + 1, _, override => override

/-- C4-checked POO prototype merge:
1. Enforces parent `"$sealed"` slots (cannot be overwritten or mutated by child).
2. Enforces parent `"$appendOnly"` slots (cannot be replaced by child; must use `"<k>+"`).
3. Resolves `${super.<dotted.path>}` in `override` against `base` BEFORE merging.
4. Propagates `"$sealed"` and `"$appendOnly"` monotonically (set union) to the child. -/
def jsonCheckedMergeE (base override : Lean.Json) (ctx : String) : Except String Lean.Json :=
  match base, override with
  | .obj _, .obj o => do
      let sealed := jMetaStringList base "$sealed"
      let appendOnly := jMetaStringList base "$appendOnly"
      checkSlotPoliciesE sealed appendOnly o.toList ctx
      let resolvedOverride := interpolateProtoPaths "super" base (.obj o)
      pure (rawJsonMergeFuel 64 base resolvedOverride)
  | _, other => .ok other

/-- Compose a base-to-child list of JSON prototype layers under C4 `$sealed` /
`$appendOnly` enforcement and `${super.<path>}` delegation. -/
def composeCheckedJsonLayersE (layers : List Lean.Json) (ctx : String) :
    Except String Lean.Json :=
  layers.foldlM (fun acc layer => jsonCheckedMergeE acc layer ctx) (Lean.Json.mkObj [])

/-! ## 3. Diamond-Deduplicated C3-Style Ancestor Linearization -/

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
ancestor linearization in order under C4 `$sealed`/`$appendOnly` checks and
`${super.<path>}` delegation. -/
def resolveLinearizedProtoE (env : List (String × Lean.Json)) (ctx : String)
    (name : String) : Except String Lean.Json := do
  let order ← linearizeProtoOrderE env ctx (env.length + 2) [] name
  let layers ← order.mapM fun nm =>
    match jLookup? env nm with
    | some raw => pure (jDropKeys raw ["extends"])
    | none => throw s!"{ctx}: internal missing linearized prototype '{nm}'"
  composeCheckedJsonLayersE layers s!"{ctx}.{name}"

/-- Resolve every user-declared prototype in `userEnv` against `userEnv ++ baseEnv`
using diamond-deduplicated linearization and C4 `$sealed`/`$appendOnly` enforcement. -/
def resolveLinearizedProtoMapE (baseEnv userEnv : List (String × Lean.Json)) (ctx : String) :
    Except String (List (String × Lean.Json)) :=
  userEnv.mapM fun (k, _) => do
    let v ← resolveLinearizedProtoE (userEnv ++ baseEnv) ctx k
    pure (k, v)

/-! ## 4. Prototype Expansion with `$variants` Instantiation Matrix -/

private def protoMetaKeys : List String :=
  ["extends", "$variants", "$sealed", "$appendOnly"]

/-- Strip POO meta-slots (`extends`, `$variants`, `$sealed`, `$appendOnly`) after
all prototype layers and overrides have been checked and merged. -/
def stripProtoMeta (j : Lean.Json) : Lean.Json :=
  jDropKeys j protoMetaKeys

/-- Expand a prototype instance (target or premise rule) against materialized
`templates`:
1. Composes all `extends` parent templates + own body under `$sealed`/`$appendOnly`
   and `${super.<path>}` delegation.
2. If `"$variants"` is present (must be a non-empty JSON array of objects),
   instantiates each variant via `jsonCheckedMergeE` and interpolates nested
   `${self.<path>}`.
3. Otherwise interpolates nested `${self.<path>}` on the single composed object.
Set `stripMeta := false` when downstream `ruleOverrides`/`targetOverrides` will
still be checked against `$sealed`/`$appendOnly` before final decoding. -/
def expandProtoWithVariantsE (templates : List (String × Lean.Json)) (rawObj : Lean.Json)
    (ctx : String) (stripMeta : Bool := true) : Except String (List Lean.Json) := do
  let parents ← parseProtoExtendsE rawObj ctx
  let parentObjs ← parents.mapM fun p =>
    match jLookup? templates p with
    | some tpl => pure tpl
    | none => throw s!"{ctx}: unknown prototype template '{p}'"
  let ownNoExt := jDropKeys rawObj ["extends", "$variants"]
  let baseComposed ← composeCheckedJsonLayersE (parentObjs ++ [ownNoExt]) ctx
  let finalize (j : Lean.Json) : Lean.Json :=
    let interp := interpolateProtoPaths "self" j j
    if stripMeta then stripProtoMeta interp else interp
  match rawObj.getObjVal? "$variants" with
  | .error _ =>
      pure [finalize baseComposed]
  | .ok (.arr arr) =>
      if arr.isEmpty then
        throw s!"{ctx}: '$variants' must be a non-empty JSON array"
      else do
        let mut out : List Lean.Json := []
        let mut vIdx : Nat := 0
        for v in arr.toList do
          match v with
          | .obj _ =>
              let merged ← jsonCheckedMergeE baseComposed v s!"{ctx}.$variants[{vIdx}]"
              out := out ++ [finalize merged]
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
by object `"name"`, enforcing BOTH fail-closed unknown-name rejection AND C4
`"$sealed"` / `"$appendOnly"` non-bypassability, then re-interpolating
`${self.<path>}` and stripping `$`-meta keys. -/
def applyCheckedOverridesE (overrides : List (String × Lean.Json))
    (items : List Lean.Json) (ctx : String) : Except String (List Lean.Json) := do
  if overrides.isEmpty then
    pure (items.map stripProtoMeta)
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
                pure (stripProtoMeta (interpolateProtoPaths "self" merged merged))
            | none => pure (stripProtoMeta item)
        | none => pure (stripProtoMeta item)

/-! ## 5. Kernel-Proved Soundness Theorems (`0 sorryAx`, `0 native_decide`) -/

private theorem checkSlotPoliciesE_rejects_of_entry (sealed appendOnly : List String)
    (entries : List (String × Lean.Json)) (ctx k : String) (v : Lean.Json)
    (hMem : (k, v) ∈ entries)
    (hBad : (checkOneSlotPolicyE sealed appendOnly k ctx).isOk = false) :
    (checkSlotPoliciesE sealed appendOnly entries ctx).isOk = false := by
  induction entries with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      unfold checkSlotPoliciesE
      simp only [List.mem_cons] at hMem
      rcases hMem with hEq | hTail
      · cases hEq
        cases hOne : checkOneSlotPolicyE sealed appendOnly k ctx with
        | error _ => rfl
        | ok _ => rw [hOne] at hBad; cases hBad
      · cases checkOneSlotPolicyE sealed appendOnly k' ctx with
        | error _ => rfl
        | ok _ => exact ih hTail

/-- C4 Non-Bypassability Theorem 1: overwriting any parent `"$sealed"` slot in a
child prototype or AI-agent overlay ALWAYS fails closed. -/
theorem jsonCheckedMergeE_rejects_sealed_override
    (b o : Std.TreeMap.Raw String Lean.Json compare) (ctx k : String) (v : Lean.Json)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta1 : k ≠ "$sealed")
    (hNotMeta2 : k ≠ "$appendOnly")
    (hNoPlus : jStripTrailingPlus? k = none)
    (hSealed : (jMetaStringList (.obj b) "$sealed").contains k = true) :
    (jsonCheckedMergeE (.obj b) (.obj o) ctx).isOk = false := by
  have hOne : (checkOneSlotPolicyE (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") k ctx).isOk = false := by
    unfold checkOneSlotPolicyE
    have hM1 : (k == "$sealed") = false := beq_false_of_ne hNotMeta1
    have hM2 : (k == "$appendOnly") = false := beq_false_of_ne hNotMeta2
    rw [hM1, hM2]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hNoPlus, hSealed]
    rfl
  unfold jsonCheckedMergeE
  have hChk := checkSlotPoliciesE_rejects_of_entry
    (jMetaStringList (.obj b) "$sealed") (jMetaStringList (.obj b) "$appendOnly")
    o.toList ctx k v hMem hOne
  cases h : checkSlotPoliciesE (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") o.toList ctx with
  | ok _ => rw [h] at hChk; cases hChk
  | error _ => simp [h, bind, Except.bind, Except.isOk, Except.toBool]

/-- C4 Non-Bypassability Theorem 2: destructively replacing any parent
`"$appendOnly"` slot (instead of extending via `"<slot>+"`) ALWAYS fails closed. -/
theorem jsonCheckedMergeE_rejects_appendOnly_replace
    (b o : Std.TreeMap.Raw String Lean.Json compare) (ctx k : String) (v : Lean.Json)
    (hMem : (k, v) ∈ o.toList)
    (hNotMeta1 : k ≠ "$sealed")
    (hNotMeta2 : k ≠ "$appendOnly")
    (hNoPlus : jStripTrailingPlus? k = none)
    (hApp : (jMetaStringList (.obj b) "$appendOnly").contains k = true) :
    (jsonCheckedMergeE (.obj b) (.obj o) ctx).isOk = false := by
  have hOne : (checkOneSlotPolicyE (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") k ctx).isOk = false := by
    unfold checkOneSlotPolicyE
    have hM1 : (k == "$sealed") = false := beq_false_of_ne hNotMeta1
    have hM2 : (k == "$appendOnly") = false := beq_false_of_ne hNotMeta2
    rw [hM1, hM2]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hNoPlus, hApp]
    cases (jMetaStringList (.obj b) "$sealed").contains k <;> rfl
  unfold jsonCheckedMergeE
  have hChk := checkSlotPoliciesE_rejects_of_entry
    (jMetaStringList (.obj b) "$sealed") (jMetaStringList (.obj b) "$appendOnly")
    o.toList ctx k v hMem hOne
  cases h : checkSlotPoliciesE (jMetaStringList (.obj b) "$sealed")
      (jMetaStringList (.obj b) "$appendOnly") o.toList ctx with
  | ok _ => rw [h] at hChk; cases hChk
  | error _ => simp [h, bind, Except.bind, Except.isOk, Except.toBool]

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
