import LeanPoo.Functional.EmpiricalRefutation

/-!
  Top-Level Verification Feature Interface (`LeanPoo.Verification.Feature`).

  Formalizes the top-level architectural boundary of `LeanPoo`:
  - `LeanPoo.Verification` is the single top-level formal verification &
    real-code empirical refutation layer.
  - Specific verification technologies — Lean 4 proof DAGs (`LeanDag`),
    Quint bounded model checking (`LeanPoo.Quint`), differential trace
    conformance (`Conformance`), real production-code mutation refutation
    (`SourceMutation`), and bidirectional contract audits (`ReceiptBridge`) —
    are pluggable `VerificationFeature` adapters contributing uniform
    `VerificationVerdict`s to one unified campaign.

  Kernel-proved soundness theorems (`0 sorryAx`, `0 native_decide`):
  - `verificationVerdict_rejects_finding`
  - `verificationVerdict_rejects_failure`
  - `verificationVerdict_rejects_surviving_mutant`
  - `verificationCampaign_rejects_empty`
  - `verificationCampaign_sound_rejects_any_failure`
-/

namespace LeanPoo.Verification

open LeanPoo.Functional.EmpiricalRefutation

/-- Classification of a pluggable verification backend/feature. -/
inductive VerificationFeatureKind where
  | proofDag
  | modelCheck
  | differentialConformance
  | sourceMutation
  | contractAudit
  deriving DecidableEq, Repr

/-- Canonical tag for a `VerificationFeatureKind`. -/
def VerificationFeatureKind.asTag : VerificationFeatureKind → String
  | .proofDag => "proof-dag"
  | .modelCheck => "model-check"
  | .differentialConformance => "differential-conformance"
  | .sourceMutation => "source-mutation"
  | .contractAudit => "contract-audit"

/-- Severity of a concrete defect / counterexample surfaced by a feature. -/
inductive DefectSeverity where
  | critical
  | high
  | medium
  | low
  deriving DecidableEq, Repr

/-- A concrete logic defect or spec-vs-code divergence discovered by verification. -/
structure VerificationFinding where
  featureName : String
  severity : DefectSeverity
  sourcePath : String
  summary : String
  deriving DecidableEq, Repr

/-- Uniform outcome emitted by any pluggable `VerificationFeature` adapter. -/
structure VerificationVerdict where
  featureName : String
  kind : VerificationFeatureKind
  targetsRun : Nat
  targetsPassed : Nat
  targetsFailed : Nat
  findings : List VerificationFinding := []
  attestedProbes : List AdversarialProbe := []
  mutantsKilled : Nat := 0
  mutantsTotal : Nat := 0
  deriving DecidableEq, Repr

/-- A feature verdict passes iff at least one target ran, zero targets failed,
zero concrete defects were surfaced, every executed target passed, and every
injected mutant (if any) was actively killed. -/
def VerificationVerdict.soundPassed (v : VerificationVerdict) : Bool :=
  decide (0 < v.targetsRun) &&
  decide (v.targetsFailed = 0) &&
  decide (v.targetsPassed = v.targetsRun) &&
  v.findings.isEmpty &&
  decide (v.mutantsKilled = v.mutantsTotal)

/-- Typeclass interface implemented by every pluggable verification backend
(Lean 4 DAG, Quint adapter, Conformance engine, SourceMutation engine, etc.). -/
class VerificationFeature (F : Type) where
  featureName : F → String
  featureKind : F → VerificationFeatureKind
  toVerdict : F → VerificationVerdict

/-- A multi-feature verification campaign passes iff at least one feature ran
and EVERY participating feature passed soundly. -/
def verificationCampaignPassed (verdicts : List VerificationVerdict) : Bool :=
  !verdicts.isEmpty && verdicts.all VerificationVerdict.soundPassed

/-! ## Kernel-Proved Soundness Theorems -/

/-- Any concrete defect finding forces the feature verdict to fail. -/
theorem verificationVerdict_rejects_finding (v : VerificationVerdict)
    (f : VerificationFinding) (hMem : f ∈ v.findings) :
    v.soundPassed = false := by
  have hNonEmpty : v.findings.isEmpty = false := by
    cases hFs : v.findings with
    | nil => simp [hFs] at hMem
    | cons _ _ => rfl
  simp [VerificationVerdict.soundPassed, hNonEmpty]

/-- Any failed target (`targetsFailed > 0`) forces the feature verdict to fail. -/
theorem verificationVerdict_rejects_failure (v : VerificationVerdict)
    (hFail : 0 < v.targetsFailed) :
    v.soundPassed = false := by
  have hNe : decide (v.targetsFailed = 0) = false := by
    simp [Nat.ne_of_gt hFail]
  simp [VerificationVerdict.soundPassed, hNe]

/-- Any surviving mutant (`mutantsKilled < mutantsTotal`) forces the feature verdict to fail. -/
theorem verificationVerdict_rejects_surviving_mutant (v : VerificationVerdict)
    (hSurv : v.mutantsKilled < v.mutantsTotal) :
    v.soundPassed = false := by
  have hNe : decide (v.mutantsKilled = v.mutantsTotal) = false := by
    simp [Nat.ne_of_lt hSurv]
  simp [VerificationVerdict.soundPassed, hNe]

/-- An empty verification campaign cannot pass vacuously. -/
theorem verificationCampaign_rejects_empty :
    verificationCampaignPassed [] = false := rfl

/-- Any failing verification feature fails the entire multi-feature campaign. -/
theorem verificationCampaign_sound_rejects_any_failure (verdicts : List VerificationVerdict)
    (v : VerificationVerdict) (hMem : v ∈ verdicts) (hFail : v.soundPassed = false) :
    verificationCampaignPassed verdicts = false := by
  unfold verificationCampaignPassed
  have hAllFalse : verdicts.all VerificationVerdict.soundPassed = false := by
    rw [List.all_eq_false]
    exact ⟨v, hMem, by simp [hFail]⟩
  simp [hAllFalse]

end LeanPoo.Verification
