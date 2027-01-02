import LeanPoo.Functional.EvidenceBinding

/-!
  Code-Bound Empirical Refutation & Adversarial Contract Interface
  (`LeanPoo.Functional.EmpiricalRefutation`).

  Structurally prevents confirmation-bias ("mental-model translation only")
  verification by making real-code binding, live differential conformance, and
  active non-vacuity refutation kills first-class kernel-checked obligations
  inside `LeanPoo.Functional`:

  1. `CodeSubject`: binds a claim to concrete production source files and their
     content digests, plus the formal specification and executable oracle.
  2. `AdversarialProbe` & `ProbeObservation`: models both positive differential
     conformance replays against real code (`expectedRejection = false`) and
     negative adversarial / boundary / fault-injection kills
     (`expectedRejection = true`).
  3. `RefutationReceipt` & `RefutationObligation`: an empirical receipt is
     admitted ONLY when:
     - the subject is bound to real production source files (`boundToRealCode`),
     - the receipt's subject and source digest exactly match current code,
     - at least one real-code differential conformance probe passed,
     - at least one adversarial / fault-injection probe was actively killed
       (eliminating vacuous/always-pass oracles and tautological invariants),
     - zero probes failed, survived, timed out, or hit OOM.
  4. `Contract.requireEmpiricalRefutation`: lifts `RefutationReceipt` admission
     directly into `LeanPoo.Functional.DeclarativeMetadata.Contract.bindEvidence`,
     refusing publication whenever code drifts or refutation evidence is absent.
-/

namespace LeanPoo.Functional.EmpiricalRefutation

set_option genSizeOf false

open LeanPoo.Functional.DeclarativeMetadata

/-! ## 1. Real-Code Subject & Adversarial Probe Vocabulary -/

/-- Category of an empirical probe executed against real implementation code. -/
inductive AdversarialProbeKind where
  | differentialTrace
  | boundaryOverflow
  | permutationInvariance
  | concurrentInterleaving
  | faultInjection
  | goalDirectedAttack
  | backwardRefutation
  | optimizationRefinement
  | algebraicLaw
  | theoreticalBound
  deriving DecidableEq, Repr

/-- Identity of a real implementation artifact bound to a formal claim.
`sourceFiles` lists `(relativePath, contentDigest)` pairs for actual production
implementation files (e.g., `.ss`, `.c`, `.metal`, `.lean`), ensuring a pure
mental-model translation with `sourceFiles = []` cannot be admitted. -/
structure CodeSubject where
  moduleId : String
  sourceFiles : List (String × String)
  specFile : String × String
  oracleFile : String × String
  deriving DecidableEq, Repr

/-- True iff the subject points to at least one real production source file
with non-empty path and content digest, plus non-empty spec and oracle digests. -/
def CodeSubject.boundToRealCode (s : CodeSubject) : Bool :=
  !s.moduleId.isEmpty &&
  !s.sourceFiles.isEmpty &&
  s.sourceFiles.all (fun p => !p.1.isEmpty && !p.2.isEmpty) &&
  !s.specFile.1.isEmpty && !s.specFile.2.isEmpty &&
  !s.oracleFile.1.isEmpty && !s.oracleFile.2.isEmpty

/-- A concrete probe obligation bound to a `CodeSubject`.
- `expectedRejection = false`: positive differential conformance replay against
  real code (must succeed with zero divergence).
- `expectedRejection = true`: adversarial attack, boundary violation, or
  injected fault (must be actively rejected/killed by the real code or oracle,
  refuting vacuous always-pass oracles). -/
structure AdversarialProbe where
  probeId : String
  kind : AdversarialProbeKind
  expectedRejection : Bool
  deriving DecidableEq, Repr

set_option genInjectivity false

/-- Recorded outcome of executing one `AdversarialProbe` against real code. -/
structure ProbeObservation where
  probe : AdversarialProbe
  executed : Bool
  targetDigestObserved : String
  observedRejected : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

/-- An observation satisfies its probe for `expectedDigest` iff it actually ran
on that exact real-code digest, did not trip resource watchdogs, and matched
`probe.expectedRejection`. -/
def ProbeObservation.satisfied (expectedDigest : String) (o : ProbeObservation) : Bool :=
  o.executed &&
  !o.timedOut &&
  !o.oomKilled &&
  o.targetDigestObserved == expectedDigest &&
  o.observedRejected == o.probe.expectedRejection

/-- True iff `o` is a live differential conformance pass against real code. -/
def ProbeObservation.isLiveConformancePass (expectedDigest : String) (o : ProbeObservation) : Bool :=
  !o.probe.expectedRejection && o.satisfied expectedDigest

/-- True iff `o` is an active adversarial / fault-injection kill against real
code or oracle, witnessing non-vacuity. -/
def ProbeObservation.isActiveRefutationKill (expectedDigest : String) (o : ProbeObservation) : Bool :=
  o.probe.expectedRejection && o.satisfied expectedDigest

/-! ## 2. Refutation Receipt & Monotonic POO Obligations -/

/-- Content-addressed empirical refutation receipt emitted after executing
differential conformance and adversarial kills against real production code. -/
structure RefutationReceipt where
  subject : CodeSubject
  targetDigest : String
  observations : List ProbeObservation
  deriving DecidableEq, Repr

/-- Hard admission predicate for a `RefutationReceipt` against the current real
code subject and digest. Requires real-code binding, exact subject & digest
match, at least one live conformance pass, at least one active refutation kill,
and zero failed/surviving/timed-out/OOM observations. -/
def RefutationReceipt.admitted (r : RefutationReceipt)
    (currentSubject : CodeSubject) (currentDigest : String) : Bool :=
  currentSubject.boundToRealCode &&
  !currentDigest.isEmpty &&
  (r.subject == currentSubject) &&
  (r.targetDigest == currentDigest) &&
  r.observations.any (ProbeObservation.isLiveConformancePass currentDigest) &&
  r.observations.any (ProbeObservation.isActiveRefutationKill currentDigest) &&
  r.observations.all (ProbeObservation.satisfied currentDigest)

/-- Declarative refutation obligation attached to a POO prototype or protocol. -/
structure RefutationObligation where
  subject : CodeSubject
  requiredProbes : List AdversarialProbe
  deriving DecidableEq, Repr

/-- True iff `r` is admitted for `o.subject` at `currentDigest` and discharges
every probe explicitly required by `o`. -/
def RefutationObligation.dischargedBy (o : RefutationObligation)
    (r : RefutationReceipt) (currentDigest : String) : Bool :=
  r.admitted o.subject currentDigest &&
  o.requiredProbes.all (fun p =>
    r.observations.any (fun obs => obs.probe == p && obs.satisfied currentDigest))

/-- Monotonic POO obligation extension: child prototypes may add adversarial
probes (`policy-append`), but never remove inherited parent probes. -/
def RefutationObligation.extendProbes (o : RefutationObligation)
    (extra : List AdversarialProbe) : RefutationObligation :=
  { o with requiredProbes := o.requiredProbes ++ extra }

/-- Product composition of two independent code-bound refutation obligations. -/
def RefutationObligation.jointDischarged
    (o1 o2 : RefutationObligation)
    (r1 r2 : RefutationReceipt)
    (d1 d2 : String) : Bool :=
  o1.dischargedBy r1 d1 && o2.dischargedBy r2 d2

/-! ## 3. Kernel-Checked Anti-Confirmation-Bias Soundness Theorems -/

/-- Translation-only mental models (`sourceFiles = []`) can NEVER be admitted. -/
theorem refutation_rejects_unbacked_translation (r : RefutationReceipt)
    (s : CodeSubject) (digest : String) (hEmpty : s.sourceFiles = []) :
    r.admitted s digest = false := by
  unfold RefutationReceipt.admitted CodeSubject.boundToRealCode
  simp [hEmpty]

/-- Vacuous/always-pass oracles (zero active adversarial or fault kills) can
NEVER be admitted. -/
theorem refutation_rejects_vacuous_oracle (r : RefutationReceipt)
    (s : CodeSubject) (digest : String)
    (hNoKill : ∀ obs ∈ r.observations, obs.isActiveRefutationKill digest = false) :
    r.admitted s digest = false := by
  unfold RefutationReceipt.admitted
  have hAnyFalse : r.observations.any (ProbeObservation.isActiveRefutationKill digest) = false := by
    rw [List.any_eq_false]
    intro obs hMem
    simp [hNoKill obs hMem]
  simp [hAnyFalse]

/-- Pure fault tests without live real-code differential conformance can NEVER
be admitted. -/
theorem refutation_rejects_missing_conformance (r : RefutationReceipt)
    (s : CodeSubject) (digest : String)
    (hNoConf : ∀ obs ∈ r.observations, obs.isLiveConformancePass digest = false) :
    r.admitted s digest = false := by
  unfold RefutationReceipt.admitted
  have hAnyFalse : r.observations.any (ProbeObservation.isLiveConformancePass digest) = false := by
    rw [List.any_eq_false]
    intro obs hMem
    simp [hNoConf obs hMem]
  simp [hAnyFalse]

/-- Any single code divergence, surviving mutant, skipped probe, digest
mismatch, timeout, or OOM forces the entire receipt to be rejected. -/
theorem refutation_rejects_any_divergence_or_survivor (r : RefutationReceipt)
    (s : CodeSubject) (digest : String)
    (obs : ProbeObservation) (hMem : obs ∈ r.observations)
    (hBad : obs.satisfied digest = false) :
    r.admitted s digest = false := by
  unfold RefutationReceipt.admitted
  have hAllFalse : r.observations.all (ProbeObservation.satisfied digest) = false := by
    rw [List.all_eq_false]
    exact ⟨obs, hMem, by simp [hBad]⟩
  simp [hAllFalse]

/-- Modifying even one byte of production source code (`targetDigest` drift)
deterministically invalidates any cached receipt. -/
theorem refutation_invalidated_by_code_drift (r : RefutationReceipt)
    (s : CodeSubject) (currentDigest : String)
    (hDrift : r.targetDigest ≠ currentDigest) :
    r.admitted s currentDigest = false := by
  unfold RefutationReceipt.admitted
  have hNe : (r.targetDigest == currentDigest) = false := by
    simp [beq_eq_false_iff_ne, hDrift]
  simp [hNe]

/-- Changing the spec, oracle, or bound source file set deterministically
invalidates any cached receipt. -/
theorem refutation_invalidated_by_subject_drift (r : RefutationReceipt)
    (s : CodeSubject) (currentDigest : String)
    (hDrift : r.subject ≠ s) :
    r.admitted s currentDigest = false := by
  unfold RefutationReceipt.admitted
  have hNe : (r.subject == s) = false := by
    simp [beq_eq_false_iff_ne, hDrift]
  simp [hNe]

/-- Monotonic POO inheritance soundness: discharging an extended obligation
strictly implies discharging the inherited parent obligation (subclasses cannot
silently weaken or drop parent adversarial probes). -/
theorem extendProbes_monotone_obligation (o : RefutationObligation)
    (extra : List AdversarialProbe) (r : RefutationReceipt) (digest : String)
    (hDis : (o.extendProbes extra).dischargedBy r digest = true) :
    o.dischargedBy r digest = true := by
  unfold RefutationObligation.dischargedBy RefutationObligation.extendProbes at hDis
  unfold RefutationObligation.dischargedBy
  simp only [Bool.and_eq_true, List.all_append] at hDis ⊢
  exact ⟨hDis.1, hDis.2.1⟩

/-- Joint composition soundness: discharging a product obligation entails
discharging both component obligations independently. -/
theorem jointDischarged_both (o1 o2 : RefutationObligation)
    (r1 r2 : RefutationReceipt) (d1 d2 : String)
    (hJoint : RefutationObligation.jointDischarged o1 o2 r1 r2 d1 d2 = true) :
    o1.dischargedBy r1 d1 = true ∧ o2.dischargedBy r2 d2 = true := by
  unfold RefutationObligation.jointDischarged at hJoint
  simpa [Bool.and_eq_true] using hJoint

/-! ## 4. Lifting Into `LeanPoo.Functional.DeclarativeMetadata.Contract` -/

/-- Wrap any declarative `Contract` with a mandatory code-bound empirical
refutation gate via `Contract.bindEvidence`. Publication is admitted ONLY when
the result carries a `RefutationReceipt` that discharges `obligation` against
the exact live `currentDigest` of real production code. -/
def requireEmpiricalRefutation [DecidableEq Args]
    (template : Contract Atom Args Result)
    (subject : Args)
    (obligation : RefutationObligation)
    (currentDigest : String)
    (extractReceipt : Result → RefutationReceipt) :
    Contract (Option Atom) Args Result :=
  template.bindEvidence subject obligation currentDigest
    (fun res =>
      let receipt := extractReceipt res
      if obligation.dischargedBy receipt currentDigest then
        (subject, obligation, currentDigest)
      else
        (subject, obligation, ""))

/-- Hard publication gate theorem: if `extractReceipt result` fails to discharge
`obligation` at the non-empty `currentDigest` (whether due to missing real code,
vacuous oracle, surviving mutant, or source drift), `publish` deterministically
refuses in the `.logic` phase and leaves the prior state untouched. -/
theorem requireEmpiricalRefutation_refuses_unadmitted [DecidableEq Args]
    (template : Contract Atom Args Result)
    (subject : Args)
    (obligation : RefutationObligation)
    (currentDigest : String)
    (hNonEmpty : currentDigest ≠ "")
    (extractReceipt : Result → RefutationReceipt)
    (old : State)
    (execute : Args → Except Error (Result × State))
    (request : Args) (result : Result) (next : State)
    (hInput : template.input.holds request)
    (hCalled : execute request = .ok (result, next))
    (hOutput : template.output.holds result)
    (hUndischarged : obligation.dischargedBy (extractReceipt result) currentDigest = false) :
    (requireEmpiricalRefutation template subject obligation currentDigest extractReceipt).publish
      old execute request = (.error .logic, old) := by
  unfold requireEmpiricalRefutation
  apply Contract.bindEvidence_publish_mismatch template subject obligation currentDigest _ old execute
    request result next hInput hCalled hOutput
  intro hEq
  rcases hEq with ⟨_, hView⟩
  simp [hUndischarged] at hView
  exact hNonEmpty hView

end LeanPoo.Functional.EmpiricalRefutation
