/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  In-Place Buffer Compaction Phase Ordering & Scheme-MOP Mode-Inheritance
  Capability Matrices (`LeanPoo.Business.ProtocolConcurrency`).

  Re-exports `LeanPoo.Business.LockFreeSlot` and closes two additional
  structural concurrency/dispatch blind spots:
  1. `InPlaceCompactionState` / `InPlaceCompactionProtocol`: proves read-before-
     write safety when compacting retained entries into the same input buffer
     (`readCursor < inputLen → writeCursor ≤ readCursor`) and refutes out-of-order
     external appends that clobber unread entries.
  2. `ModeCapabilityMatrix`: Scheme-MOP `SimpleGeneric` (`SimplePolicy.all`)
     mode-inheritance capability matrix catching silent capability omissions
     across derived operational modes with explicit documented exemptions.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Business.LockFreeSlot

namespace LeanPoo.Business

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Object.MethodCombination
open LeanPoo.Quint

set_option genSizeOf false
set_option genInjectivity false

/-! ## 1. In-Place Buffer Compaction Phase-Order Protocol -/

/-- Phase kind operating on a shared in-place input/output hint array. -/
inductive CompactionPhaseKind where
  | inPlaceScanCompact
  | externalAppend
  deriving DecidableEq, Repr

/-- One named phase in a shared-buffer compaction pipeline. -/
structure CompactionPhase where
  name : String
  kind : CompactionPhaseKind
  deriving BEq, Repr

/-- Abstract cursor state for in-place compaction (`buf[0..inputLen)`). -/
structure InPlaceCompactionState where
  inputLen : Nat
  readCursor : Nat
  writeCursor : Nat
  unreadClobbered : Bool
  deriving BEq, Repr

/-- In-place compaction safety invariant: no unread slot was clobbered, and
whenever unread entries remain (`readCursor < inputLen`), `writeCursor ≤ readCursor`. -/
def InPlaceCompactionState.safeInv (s : InPlaceCompactionState) : Prop :=
  s.unreadClobbered = false ∧
  s.readCursor ≤ s.inputLen ∧
  (s.readCursor < s.inputLen → s.writeCursor ≤ s.readCursor)

def InPlaceCompactionState.stepScanOne (s : InPlaceCompactionState) (retain : Bool) :
    InPlaceCompactionState :=
  let nextRead := s.readCursor + 1
  let clob := s.unreadClobbered || (retain && s.writeCursor > s.readCursor && s.writeCursor < s.inputLen)
  let nextWrite := if retain then s.writeCursor + 1 else s.writeCursor
  { s with readCursor := nextRead, writeCursor := nextWrite, unreadClobbered := clob }

def InPlaceCompactionState.stepExternalAppend (s : InPlaceCompactionState) :
    InPlaceCompactionState :=
  let clob := s.unreadClobbered || (s.readCursor < s.inputLen && s.writeCursor ≥ s.readCursor)
  { s with writeCursor := s.writeCursor + 1, unreadClobbered := clob }

theorem InPlaceCompactionState.stepScanOne_preserves_safeInv
    (s : InPlaceCompactionState) (retain : Bool)
    (hInv : s.safeInv) (hLt : s.readCursor < s.inputLen) :
    (s.stepScanOne retain).safeInv := by
  rcases hInv with ⟨hClob, hLe, hW⟩
  have hWLe := hW hLt
  unfold InPlaceCompactionState.safeInv InPlaceCompactionState.stepScanOne
  have hNotGt : decide (s.writeCursor > s.readCursor) = false := by
    apply decide_eq_false; omega
  cases retain with
  | false =>
      simp only [hClob, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, by omega, fun _ => by omega⟩
  | true =>
      simp only [hClob, Bool.true_and, hNotGt, Bool.false_and, Bool.or_false, ↓reduceIte]
      exact ⟨trivial, by omega, fun _ => by omega⟩

theorem InPlaceCompactionState.stepExternalAppend_after_read_complete_safe
    (s : InPlaceCompactionState) (hInv : s.safeInv) (hDone : s.readCursor = s.inputLen) :
    s.stepExternalAppend.safeInv := by
  rcases hInv with ⟨hClob, _, _⟩
  unfold InPlaceCompactionState.safeInv InPlaceCompactionState.stepExternalAppend
  have hNotLt : decide (s.readCursor < s.inputLen) = false := by
    apply decide_eq_false; omega
  simp only [hClob, hNotLt, Bool.false_and, Bool.or_false]
  exact ⟨trivial, by omega, fun h => by omega⟩

/-- Constructive refutation witness: running `stepExternalAppend` while unread
entries remain (`readCursor = 0 < inputLen = 2`, `writeCursor = 0`) clobbers
unread entry `0`. -/
theorem InPlaceCompactionState.early_externalAppend_clobbers_witness :
    let s0 : InPlaceCompactionState :=
      { inputLen := 2, readCursor := 0, writeCursor := 0, unreadClobbered := false }
    s0.safeInv ∧ s0.stepExternalAppend.unreadClobbered = true := by
  dsimp only [InPlaceCompactionState.safeInv]
  exact ⟨⟨rfl, by omega, fun _ => by omega⟩, rfl⟩

/-- Declarative multi-phase compaction pipeline compilable to Quint (`QntSpec`)
with automatic swapped-phase red-team mutants. -/
structure InPlaceCompactionProtocol where
  name : String
  maxInputLen : Nat := 4
  phases : List CompactionPhase
  deriving BEq, Repr

/-- True iff no `.externalAppend` phase precedes any `.inPlaceScanCompact` phase. -/
def InPlaceCompactionProtocol.orderValid (p : InPlaceCompactionProtocol) : Bool :=
  let rec go (seenExternal : Bool) : List CompactionPhase → Bool
    | [] => true
    | ph :: rest =>
        match ph.kind with
        | .externalAppend => go true rest
        | .inPlaceScanCompact => if seenExternal then false else go false rest
  go false p.phases

def InPlaceCompactionProtocol.toQntSpec (p : InPlaceCompactionProtocol)
    (moduleNameOverride : Option String := none) : QntSpec :=
  let modName := sanitizeQntIdent (moduleNameOverride.getD p.name)
  let cap : Int := Int.ofNat (max 1 p.maxInputLen)
  let vars : List QntVar :=
    [ { name := "phaseIdx", ty := .int, init := QntExpr.int 0 },
      { name := "inputLen", ty := .int, init := QntExpr.int cap },
      { name := "readCursor", ty := .int, init := QntExpr.int 0 },
      { name := "writeCursor", ty := .int, init := QntExpr.int 0 },
      { name := "unreadClobbered", ty := .bool, init := QntExpr.bool false } ]
  let indexed := (List.range p.phases.length).zip p.phases
  let acts : List QntAction :=
    indexed.flatMap fun (idx, ph) =>
      let idxExpr := QntExpr.int (Int.ofNat idx)
      let nextIdxExpr := QntExpr.int (Int.ofNat (idx + 1))
      match ph.kind with
      | .inPlaceScanCompact =>
          [ { name := s!"phase_{idx}_{sanitizeQntIdent ph.name}_scan_one"
              params := [{ name := "retain", ty := .bool, domain := QntExpr.setLit [QntExpr.bool false, QntExpr.bool true] }]
              guards :=
                [ QntExpr.eq (.var "phaseIdx") idxExpr,
                  QntExpr.lt (.var "readCursor") (.var "inputLen") ]
              updates :=
                [ ("readCursor", QntExpr.add (.var "readCursor") (QntExpr.int 1)),
                  ("writeCursor", .ite (.var "retain") (QntExpr.add (.var "writeCursor") (QntExpr.int 1)) (.var "writeCursor")),
                  ("unreadClobbered",
                    QntExpr.or (.var "unreadClobbered")
                      (QntExpr.and (.var "retain")
                        (QntExpr.and
                          (QntExpr.gt (.var "writeCursor") (.var "readCursor"))
                          (QntExpr.lt (.var "writeCursor") (.var "inputLen"))))) ] },
            { name := s!"phase_{idx}_{sanitizeQntIdent ph.name}_done"
              guards :=
                [ QntExpr.eq (.var "phaseIdx") idxExpr,
                  QntExpr.ge (.var "readCursor") (.var "inputLen") ]
              updates := [("phaseIdx", nextIdxExpr)] } ]
      | .externalAppend =>
          [ { name := s!"phase_{idx}_{sanitizeQntIdent ph.name}_append"
              guards := [QntExpr.eq (.var "phaseIdx") idxExpr]
              updates :=
                [ ("unreadClobbered",
                    QntExpr.or (.var "unreadClobbered")
                      (QntExpr.and
                        (QntExpr.lt (.var "readCursor") (.var "inputLen"))
                        (QntExpr.ge (.var "writeCursor") (.var "readCursor")))),
                  ("writeCursor", QntExpr.add (.var "writeCursor") (QntExpr.int 1)),
                  ("phaseIdx", nextIdxExpr) ] } ]
  let invs : List QntInv :=
    [ { name := "no_unread_entry_clobbered", expr := QntExpr.not (.var "unreadClobbered") },
      { name := "cursors_bounded",
        expr := .conj
          [ QntExpr.ge (.var "phaseIdx") (QntExpr.int 0),
            QntExpr.ge (.var "inputLen") (QntExpr.int 1),
            QntExpr.ge (.var "readCursor") (QntExpr.int 0),
            QntExpr.le (.var "readCursor") (.var "inputLen"),
            QntExpr.ge (.var "writeCursor") (QntExpr.int 0) ] } ]
  QntSpec.stack
    [ QntSpec.addVars vars,
      QntSpec.addActions acts,
      QntSpec.addInvariants invs ]
    (QntSpec.empty modName)

/-- Automatically derive swapped-phase red-team mutants by reversing the phase
pipeline when it contains at least two phases. -/
def InPlaceCompactionProtocol.deriveSwapPhaseMutants (p : InPlaceCompactionProtocol) :
    List QntSpec :=
  if p.phases.length < 2 then []
  else
    let rev : InPlaceCompactionProtocol := { p with phases := p.phases.reverse }
    [rev.toQntSpec (some s!"{sanitizeQntIdent p.name}_mutant_reversed_phases")]

/-! ## 2. Scheme-MOP Mode-Inheritance Capability Matrix -/

/-- Directed capability inheritance edge: every capability enabled on `parentMode`
must be inherited by `childMode` unless explicitly documented in `exemptions`. -/
structure ModeInheritanceEdge where
  parentMode : String
  childMode : String
  deriving BEq, Repr

/-- Explicit documented exemption allowing `childMode` to omit `capability`. -/
structure ModeCapabilityExemption where
  childMode : String
  capability : String
  reason : String
  deriving BEq, Repr

/-- One uncovered inherited capability witness. -/
structure ModeCapabilityGap where
  parentMode : String
  childMode : String
  capability : String
  deriving BEq, Repr

/-- Scheme-MOP mode-inheritance capability matrix preventing silent capability
omissions when adding derived operational modes. -/
structure ModeCapabilityMatrix where
  name : String
  modes : List String
  capabilities : List String
  inheritance : List ModeInheritanceEdge
  supported : List (String × String)
  exemptions : List ModeCapabilityExemption := []
  deriving BEq, Repr

def ModeCapabilityMatrix.supports (m : ModeCapabilityMatrix) (mode cap : String) : Bool :=
  m.supported.any fun kv => kv.1 == mode && kv.2 == cap

def ModeCapabilityMatrix.isExempt (m : ModeCapabilityMatrix) (childMode cap : String) : Bool :=
  m.exemptions.any fun ex =>
    ex.childMode == childMode && ex.capability == cap && !ex.reason.isEmpty

/-- Decidable admissibility predicate for one `(edge, cap)` pair. -/
def ModeCapabilityMatrix.admitsEdgeCap (m : ModeCapabilityMatrix)
    (edge : ModeInheritanceEdge) (cap : String) : Bool :=
  !m.supports edge.parentMode cap ||
  m.supports edge.childMode cap ||
  m.isExempt edge.childMode cap

/-- Scheme-MOP CLOS short-form generic (`SimplePolicy.all`) for composable
mode-capability inheritance verification:
- `:around` wrapper short-circuits explicit documented exemptions;
- `:item` enforces `supports(parent, cap) → supports(child, cap)`. -/
def ModeCapabilityMatrix.toMopMethods (m : ModeCapabilityMatrix) :
    SimpleGeneric.Methods (ModeInheritanceEdge × String) Bool Bool :=
  { around :=
      [ fun callNext pair =>
          if m.isExempt pair.1.childMode pair.2 then true else callNext () ]
    items :=
      [ fun pair => !m.supports pair.1.parentMode pair.2 || m.supports pair.1.childMode pair.2 ] }

def evalModeCapabilityMop
    (methods : SimpleGeneric.Methods (ModeInheritanceEdge × String) Bool Bool)
    (edge : ModeInheritanceEdge) (cap : String) : Bool :=
  SimpleGeneric.effective SimplePolicy.all methods (edge, cap)

theorem ModeCapabilityMatrix.evalMop_eq_admitsEdgeCap (m : ModeCapabilityMatrix)
    (edge : ModeInheritanceEdge) (cap : String) :
    evalModeCapabilityMop m.toMopMethods edge cap = m.admitsEdgeCap edge cap := by
  unfold evalModeCapabilityMop ModeCapabilityMatrix.toMopMethods ModeCapabilityMatrix.admitsEdgeCap
  unfold SimpleGeneric.effective Generic.callChain SimpleGeneric.evalItems
  simp only [SimplePolicy.all, SimpleGeneric.evalItemsTail]
  cases hEx : m.isExempt edge.childMode cap <;>
    cases hP : m.supports edge.parentMode cap <;>
    cases hC : m.supports edge.childMode cap <;>
    simp [hEx, hP, hC]

/-- Enumerate every `(parentMode, childMode, capability)` cell where
`parentMode` supports `capability`, `childMode` does NOT support it, and no
non-empty exemption documents why. -/
def ModeCapabilityMatrix.missingInherited (m : ModeCapabilityMatrix) :
    List ModeCapabilityGap :=
  m.inheritance.flatMap fun edge =>
    m.capabilities.filterMap fun cap =>
      if !m.admitsEdgeCap edge cap then
        some { parentMode := edge.parentMode, childMode := edge.childMode, capability := cap }
      else
        none

/-- Kernel completeness theorem: `missingInherited = []` iff EVERY capability
supported by a parent mode is either supported by its child mode or carries an
explicit non-empty exemption. -/
theorem ModeCapabilityMatrix.missingInherited_nil_iff (m : ModeCapabilityMatrix) :
    m.missingInherited = [] ↔
      (∀ edge ∈ m.inheritance, ∀ cap ∈ m.capabilities,
        m.supports edge.parentMode cap = true →
        m.supports edge.childMode cap = true ∨ m.isExempt edge.childMode cap = true) := by
  unfold ModeCapabilityMatrix.missingInherited
  constructor
  · intro hNil edge hE cap hCap hPar
    cases hCh : m.supports edge.childMode cap with
    | true => exact Or.inl rfl
    | false =>
      cases hEx : m.isExempt edge.childMode cap with
      | true => exact Or.inr rfl
      | false =>
        have hMem : ({ parentMode := edge.parentMode, childMode := edge.childMode, capability := cap } : ModeCapabilityGap) ∈
            m.inheritance.flatMap (fun edge =>
              m.capabilities.filterMap fun cap =>
                if !m.admitsEdgeCap edge cap then
                  some { parentMode := edge.parentMode, childMode := edge.childMode, capability := cap }
                else none) := by
          rw [List.mem_flatMap]; refine ⟨edge, hE, ?_⟩
          rw [List.mem_filterMap]; refine ⟨cap, hCap, ?_⟩
          simp [ModeCapabilityMatrix.admitsEdgeCap, hPar, hCh, hEx]
        rw [hNil] at hMem
        cases hMem
  · intro hAll
    rw [List.eq_nil_iff_forall_not_mem]
    intro g hMem
    rw [List.mem_flatMap] at hMem; rcases hMem with ⟨edge, hE, h1⟩
    rw [List.mem_filterMap] at h1; rcases h1 with ⟨cap, hCap, hSome⟩
    split at hSome
    · rename_i hBad
      unfold ModeCapabilityMatrix.admitsEdgeCap at hBad
      cases hPar : m.supports edge.parentMode cap <;>
        cases hCh : m.supports edge.childMode cap <;>
        cases hEx : m.isExempt edge.childMode cap <;>
        simp [hPar, hCh, hEx] at hBad
      rcases hAll edge hE cap hCap hPar with h1' | h2'
      · rw [hCh] at h1'; cases h1'
      · rw [hEx] at h2'; cases h2'
    · cases hSome

namespace ModeCapabilityMatrix

abbrev Mixin := Proto ModeCapabilityMatrix ModeCapabilityMatrix ModeCapabilityMatrix

@[instance_reducible] def stack (mixins : List Mixin) (base : ModeCapabilityMatrix) :
    ModeCapabilityMatrix :=
  MOP.stackProto mixins base

@[instance_reducible] def dropSupport (mode cap : String) : Mixin :=
  fun _ inh => { inh with supported := inh.supported.filter fun kv => !(kv.1 == mode && kv.2 == cap) }

end ModeCapabilityMatrix

/-- Compile a `ModeCapabilityMatrix` into a runnable Quint state machine
(`QntSpec`) via `QntSpec.stack` and derive drop-capability red-team mutants. -/
def ModeCapabilityMatrix.toQntSpec (m : ModeCapabilityMatrix)
    (moduleNameOverride : Option String := none) : QntSpec :=
  let modName := sanitizeQntIdent (moduleNameOverride.getD m.name)
  let vars : List QntVar :=
    [ { name := "checkedCount", ty := .int, init := QntExpr.int 0 },
      { name := "omissionDetected", ty := .bool, init := QntExpr.bool false } ]
  let acts : List QntAction :=
    m.inheritance.flatMap fun edge =>
      m.capabilities.map fun cap =>
        let isOmission := !m.admitsEdgeCap edge cap
        { name := s!"check_{sanitizeQntIdent edge.parentMode}_to_{sanitizeQntIdent edge.childMode}_{sanitizeQntIdent cap}"
          updates :=
            [ ("checkedCount", QntExpr.add (.var "checkedCount") (QntExpr.int 1)),
              ("omissionDetected", QntExpr.or (.var "omissionDetected") (QntExpr.bool isOmission)) ] }
  let invs : List QntInv :=
    [ { name := "no_inherited_capability_omission", expr := QntExpr.not (.var "omissionDetected") },
      { name := "checked_count_nonneg", expr := QntExpr.ge (.var "checkedCount") (QntExpr.int 0) } ]
  QntSpec.stack
    [ QntSpec.addVars vars,
      QntSpec.addActions acts,
      QntSpec.addInvariants invs ]
    (QntSpec.empty modName)

def ModeCapabilityMatrix.deriveDropCapabilityMutants (m : ModeCapabilityMatrix) :
    List QntSpec :=
  m.inheritance.flatMap fun edge =>
    m.capabilities.filterMap fun cap =>
      if m.supports edge.parentMode cap && m.supports edge.childMode cap && !m.isExempt edge.childMode cap then
        let mutM := ModeCapabilityMatrix.stack [ModeCapabilityMatrix.dropSupport edge.childMode cap] m
        some (mutM.toQntSpec (some s!"{sanitizeQntIdent m.name}_mutant_drop_{sanitizeQntIdent edge.childMode}_{sanitizeQntIdent cap}"))
      else
        none

end LeanPoo.Business
