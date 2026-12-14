import LeanPoo.Quint.Emit
import LeanPoo.Quint.Runner

/-!
End-to-end executable dual-projection example (`lake exe quintProjection`):

1. Defines an unbounded conserved resource-ledger `LeanPoo.Proof.Protocol`
   with a kernel-checked `step_sound` proof (inheriting `trace_sound` for
   arbitrary capacities and finite traces).
2. Composes its bounded Quint (`QntSpec`) state-machine prototype using
   `LeanPoo`'s verified C4 precedence linearization (`composeSpecByC4`) over
   three modular POO layers (`ClhGateLayer`, `SeqlockLayer`, `LedgerLayer`).
3. Derives 3 surgical red-team negative mutant modules via `QntSpec.deriveMutant`
   in ~3 lines each (zero duplicated frame conditions, provably identical state
   schema and `invAll` oracle).
4. Emits a standalone, human-readable `.qnt` file directly to stdout (or a path
   passed as argv[1]) ready for `quint typecheck` and `quint run`.
-/

namespace LeanPoo.Examples.QuintProjection

open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Quint

/-! ## 1. Unbounded Lean 4 Conserved Ledger Protocol (`LeanPoo.Proof.Protocol`) -/

structure UnboundedLedger where
  total  : Nat
  free   : Nat
  leased : Nat
  seq    : Nat
  deriving DecidableEq, Repr

inductive LedgerEffect where
  | acquire (units : Nat)
  | release (units : Nat)
  deriving DecidableEq, Repr

@[instance_reducible] def unboundedLedgerProtocol :
    Protocol UnboundedLedger LedgerEffect where
  inv s := s.free + s.leased = s.total ∧ s.seq % 2 = 0
  authorized s e :=
    match e with
    | .acquire u => u ≤ s.free
    | .release u => u ≤ s.leased
  transition s e s' :=
    match e with
    | .acquire u => s' = { s with free := s.free - u, leased := s.leased + u, seq := s.seq + 2 }
    | .release u => s' = { s with free := s.free + u, leased := s.leased - u, seq := s.seq + 2 }
  step_sound := by
    intro s e s' hInv hAuth hTr
    cases e with
    | acquire u =>
        subst hTr
        dsimp only at hAuth ⊢
        exact ⟨by omega, by omega⟩
    | release u =>
        subst hTr
        dsimp only at hAuth ⊢
        exact ⟨by omega, by omega⟩

/-! ## 2. C4-MOP Layered Quint Prototype (`composeSpecByC4`) -/

inductive LedgerProfile where
  | clhSeqlockLedger
  deriving DecidableEq, Repr

instance : C4Dispatch LedgerProfile where
  precedence
    | .clhSeqlockLedger => ["LedgerLayer", "SeqlockLayer", "ClhGateLayer"]

private def v (n : String) : QntExpr := .var n

/-- Layer 1: CLH FIFO gate ownership and writer phase slot. -/
def clhGateLayer : QntSpec.Mixin :=
  LeanPoo.Prototype.compose
    (QntSpec.addInvariants
      [ { name := "invMutex", expr := (v "mutexBroken").not } ])
    (LeanPoo.Prototype.compose
      (QntSpec.addActions
        [ { name := "writerAcquireGate",
            guards := [(v "owner").eq (.int 0), (v "wPhase").eq (.int 0), (v "seq").lt (.int 6)],
            updates := [("owner", .int 1)] } ])
      (QntSpec.addVars
        [ { name := "owner", ty := .int, init := .int 0 },
          { name := "wPhase", ty := .int, init := .int 0 },
          { name := "mutexBroken", ty := .bool, init := .bool false } ]))

/-- Layer 2: SRFI-230 atomic seqlock reader/writer bracket. -/
def seqlockLayer : QntSpec.Mixin :=
  LeanPoo.Prototype.compose
    (QntSpec.addInvariants
      [ { name := "invNoTornRead", expr := (v "tornRead").not } ])
    (LeanPoo.Prototype.compose
      (QntSpec.addActions
        [ { name := "readerSampleFree",
            guards := [(v "rState").eq (.int 0), ((v "seq").mod (.int 2)).eq (.int 0)],
            updates := [("rState", .int 1), ("rV0", v "seq"), ("rFree", v "free")] },
          { name := "readerFinishCheck",
            guards := [(v "rState").eq (.int 1)],
            updates :=
              [ ("rState", .int 0),
                ("tornRead",
                  QntExpr.ite ((v "seq").eq (v "rV0"))
                    ((v "tornRead").or (((v "rFree").add (v "leased")).ne (v "TOTAL")))
                    (v "tornRead")) ] } ])
      (QntSpec.addVars
        [ { name := "seq", ty := .int, init := .int 0 },
          { name := "rState", ty := .int, init := .int 0 },
          { name := "rV0", ty := .int, init := .int 0 },
          { name := "rFree", ty := .int, init := .int 0 },
          { name := "tornRead", ty := .bool, init := .bool false } ]))

/-- Layer 3: Conserved resource ledger with split-phase acquire/release. -/
def ledgerLayer : QntSpec.Mixin :=
  LeanPoo.Prototype.compose
    (QntSpec.addInvariants
      [ { name := "invConserved",
          expr := (((v "seq").mod (.int 2)).eq (.int 0)).implies
            ((((v "free").ge (.int 0)).and ((v "leased").ge (.int 0))).and
              (((v "free").add (v "leased")).eq (v "TOTAL"))) } ])
    (LeanPoo.Prototype.compose
      (QntSpec.addActions
        [ { name := "beginAcquire",
            guards := [(v "owner").ne (.int 0), (v "wPhase").eq (.int 0), (v "free").ge (.int 2)],
            updates := [("seq", (v "seq").add (.int 1)), ("free", (v "free").sub (.int 2)), ("wPhase", .int 1)] },
          { name := "finishAcquire",
            guards := [(v "owner").ne (.int 0), (v "wPhase").eq (.int 1)],
            updates := [("leased", (v "leased").add (.int 2)), ("seq", (v "seq").add (.int 1)),
                        ("wPhase", .int 0), ("owner", .int 0)] },
          { name := "releaseAll",
            guards := [(v "owner").ne (.int 0), (v "wPhase").eq (.int 0), (v "leased").ge (.int 2)],
            updates := [("free", (v "free").add (.int 2)), ("leased", (v "leased").sub (.int 2)),
                        ("seq", (v "seq").add (.int 2)), ("owner", .int 0)] } ])
      (LeanPoo.Prototype.compose
        (QntSpec.addVars
          [ { name := "free", ty := .int, init := v "TOTAL" },
            { name := "leased", ty := .int, init := .int 0 } ])
        (QntSpec.addConsts
          [ { name := "TOTAL", value := .int 10 } ])))

def protocolLayers : List (String × QntSpec.Mixin) :=
  [ ("ClhGateLayer", clhGateLayer),
    ("SeqlockLayer", seqlockLayer),
    ("LedgerLayer", ledgerLayer) ]

def positiveLedgerSpec : QntSpec :=
  let base :=
    composeSpecByC4 protocolLayers LedgerProfile.clhSeqlockLedger
      (QntSpec.empty "conserved_ledger_positive")
  QntSpec.stack
    [ QntSpec.addRuns
        [ { name := "positiveAcquireReleaseTrace",
            steps :=
              [ .call "writerAcquireGate",
                .call "beginAcquire",
                .call "finishAcquire",
                .call "writerAcquireGate",
                .call "releaseAll",
                .expect (v "invAll") ] } ] ]
    base

/-- Orthogonal audit-epoch subsystem composed via `QntSpec.product` to verify
automatic cross-subsystem framing (`product_left_action_frames_right`). -/
def auditSubsysSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addInvariants
        [ { name := "invAuditMonotone", expr := (v "auditEpoch").ge (.int 0) } ],
      QntSpec.addActions
        [ { name := "recordAudit",
            params := [{ name := "tag", ty := .named "AuditTag", domain := .setLit [.int 1, .int 2] }],
            lets := [("nextEpoch", (v "auditEpoch").add (.int 1))],
            guards := [(v "auditEpoch").lt (.int 8), .call "validAuditTag" [v "tag"]],
            updates :=
              [ ("auditEpoch", v "nextEpoch"),
                ("auditLog", (v "auditLog").put (v "tag") (v "nextEpoch")) ] } ],
      QntSpec.addPureDefs
        [ { name := "validAuditTag",
            params := [("t", .named "AuditTag")],
            retTy := .bool,
            body := ((v "t").ge (.int 1)).and ((v "t").le (.int 2)) } ],
      QntSpec.addVars
        [ { name := "auditEpoch", ty := .int, init := .int 0 },
          { name := "auditLog", ty := .map (.named "AuditTag") .int, init := .emptyMap } ],
      QntSpec.addTypeAliases
        [ { name := "AuditTag", target := .int } ] ]
    (QntSpec.empty "audit_subsys")

/-- Composed multi-subsystem prototype proving zero manual cross-framing. -/
def composedLedgerAuditSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addRuns
        [ { name := "composedLedgerAuditTrace",
            steps :=
              [ .call "writerAcquireGate",
                .call "beginAcquire",
                .call "recordAudit" [.int 1],
                .call "finishAcquire",
                .expect (v "invAll") ] },
          { name := "repeatedAuditTrace",
            steps :=
              [ .reps 3 (.call "recordAudit" [.int 1]),
                .expect (.conj [v "invAll", (v "auditEpoch").eq (.int 3)]) ] } ] ]
    (QntSpec.product positiveLedgerSpec auditSubsysSpec "conserved_ledger_audit")

/-! ## 3. Three Surgical 3-Line Red-Team Negative Mutants (Zero Boilerplate!) -/

/-- Mutant 1: Writer forgets to bump `seq` odd before mutating `free` -> torn read! -/
def mutantForgetOddSeq : QntSpec :=
  QntSpec.deriveMutant positiveLedgerSpec "neg1_forget_odd_seqlock"
    [ QntSpec.setRuns [], QntSpec.dropActionUpdate "beginAcquire" "seq" ]

/-- Mutant 2: Reader skips `seq == rV0` recheck -> observes torn mid-acquire state! -/
def mutantSkipReaderRecheck : QntSpec :=
  QntSpec.deriveMutant positiveLedgerSpec "neg2_reader_skips_v1_recheck"
    [ QntSpec.setRuns [],
      QntSpec.replaceActionUpdate "readerFinishCheck" "tornRead"
        ((v "tornRead").or (((v "rFree").add (v "leased")).ne (v "TOTAL"))) ]

/-- Mutant 3: Release drops `leased >= 2` guard -> underflow violates conservation! -/
def mutantDropReleaseGuard : QntSpec :=
  QntSpec.deriveMutant positiveLedgerSpec "neg3_drop_release_guard"
    [ QntSpec.setRuns [], QntSpec.dropActionGuard "releaseAll" 2 ]

/-- Single dual-projection object binding unbounded Lean proof + bounded QNT suite. -/
def dualProjection : BoundedQuintProjection UnboundedLedger LedgerEffect where
  protocol := unboundedLedgerProtocol
  positiveSpec := positiveLedgerSpec
  mutants := [mutantForgetOddSeq, mutantSkipReaderRecheck, mutantDropReleaseGuard]
  header := "// Generated by `LeanPoo.Quint` (native Lean 4 POO/C4-MOP projection)"

def demoArtifacts : List QntArtifact :=
  [ dualProjection.toArtifact "conserved_ledger_suite.qnt",
    dualProjection.toArtifact "conserved_ledger_delta_suite.qnt"
      (deltaBase := some "conserved_ledger_base"),
    { relPath := "conserved_ledger_audit.qnt",
      header := "// Generated by `LeanPoo.Quint` (multi-subsystem product projection)",
      positive := composedLedgerAuditSpec } ]

#guard positiveLedgerSpec.vars.length == 10
#guard positiveLedgerSpec.invariants.length == 3
#guard composedLedgerAuditSpec.vars.length == 12
#guard composedLedgerAuditSpec.invariants.length == 4
#guard mutantForgetOddSeq.vars.length == positiveLedgerSpec.vars.length
#guard mutantForgetOddSeq.invariants.length == positiveLedgerSpec.invariants.length
#guard (LeanPoo.Quint.hashString128 "alpha").length == 32
#guard LeanPoo.Quint.hashString128 "alpha" != LeanPoo.Quint.hashString128 "beta"
#guard LeanPoo.Quint.extractQuintImportTargets
  "// comment\nimport foo.* from \"../common/foo\"\nimport bar.* from \"bar.qnt\"\n" ==
  ["../common/foo", "bar.qnt"]
#guard (dualProjection.toArtifact "conserved_ledger_suite.qnt").toCheckJobs.length == 5

#print axioms LeanPoo.Quint.quint_cache_admitted_reuse
#print axioms LeanPoo.Quint.quint_cache_invalidated_by_spec_change
#print axioms LeanPoo.Quint.quint_cache_invalidated_by_imports_change
#print axioms LeanPoo.Quint.quint_cache_invalidated_by_toolchain_change
#print axioms LeanPoo.Quint.serverPool_trace_bounded

def demoLazyVerifyTargets : List LeanPoo.Quint.LazyVerifyTarget :=
  [ { relPath := "conserved_ledger_suite.qnt"
      moduleName := "conserved_ledger"
      maxSteps := 10
      artifact := Thunk.mk fun _ => dualProjection.toArtifact "conserved_ledger_suite.qnt" } ]

end LeanPoo.Examples.QuintProjection

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
      IO.print LeanPoo.Examples.QuintProjection.dualProjection.emitQuintFile
      pure 0
  | "--verify" :: rest =>
      LeanPoo.Quint.runVerifyCli LeanPoo.Examples.QuintProjection.demoLazyVerifyTargets rest
  | ["--list"] | ["--emit"] | ["--emit", _] | ["--check"] | ["--check", _] | ["--print", _] =>
      LeanPoo.Quint.runCli LeanPoo.Examples.QuintProjection.demoArtifacts args
  | [outPath] =>
      IO.FS.writeFile outPath LeanPoo.Examples.QuintProjection.dualProjection.emitQuintFile
      pure 0
  | _ =>
      LeanPoo.Quint.runCli LeanPoo.Examples.QuintProjection.demoArtifacts args
