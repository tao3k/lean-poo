import LeanPoo.Quint.Runner
import LeanPoo.Quint.Policy
import LeanPoo.Verification.Feature
import LeanPoo.Verification.LeanDag
import LeanPoo.Verification.Conformance
import LeanPoo.Verification.ManifestProto
import LeanPoo.Verification.ReceiptBridge
import LeanPoo.Verification.SourceMutation
import LeanPoo.Verification.Discovery
import LeanPoo.Verification.RefinementPremises

/-!
  Unified Top-Level Native Formal Verification CLI (`leanpoo-verify`).

  Dispatches all pluggable verification features under `LeanPoo.Verification`:
  1. Lean 4 parallel dependency-DAG verification & `.olean` caching
     (`--lean-scan` / `--lean-file`).
  2. Quint feature adapter: direct `.qnt` directory scanning, content-addressed
     caching, `ProcessGuard`, and bounded Apalache server pool (default / `--scan`).
  3. Whole-repo formal coverage auditing (`--audit`).
  4. Anti-confirmation-bias model-to-implementation differential conformance
     (`--conformance`), guarded fault-injection refutation (`--fault-check`),
     parallel refutation suites with live Lean receipt emission (`--refute-suite`),
     and bidirectional Lean ↔ suite ↔ disk cross-auditing (`--audit-code-contracts`).
  5. Whole-repo automatic `(production source <-> existing native test)` import
     graph discovery and isolated overlay source-mutation verification
     (`--verify-mutations`).
  6. Whole-codebase declarative refinement premise verification (`--check-premises`).
-/

private def hasAnyFlag (args : List String) (flags : List String) : Bool :=
  args.any (fun a => flags.contains a)

def main (args : List String) : IO UInt32 :=
  if hasAnyFlag args ["--quint-policy", "--policy"] then
    LeanPoo.Quint.runPolicyVerifyCli [] none args
  else if hasAnyFlag args ["--resolve-source"] then
    LeanPoo.Verification.runResolveSourceCli args
  else if hasAnyFlag args ["--check-premises"] then
    LeanPoo.Verification.runCheckPremisesCli args
  else if hasAnyFlag args ["--inspect-suite"] then
    LeanPoo.Verification.runInspectSuiteCli args
  else if hasAnyFlag args ["--replay-attack"] then
    LeanPoo.Verification.runReplayAttackCli args
  else if hasAnyFlag args ["--verify-mutations"] then
    LeanPoo.Verification.runVerifyMutationsCli args
  else if hasAnyFlag args ["--audit-code-contracts"] then
    LeanPoo.Verification.runAuditCodeContractsCli args
  else if hasAnyFlag args ["--refute-suite"] then
    LeanPoo.Verification.runRefuteSuiteBridgeCli args
  else if hasAnyFlag args ["--conformance"] then
    LeanPoo.Verification.runConformanceCli args
  else if hasAnyFlag args ["--fault-check"] then
    LeanPoo.Verification.runFaultCheckCli args
  else if hasAnyFlag args ["--audit"] then
    LeanPoo.Verification.runFormalAuditCli args
  else if hasAnyFlag args ["--lean-scan", "--lean-file"] then
    LeanPoo.Verification.runLeanDagCli args
  else
    LeanPoo.Quint.runPolicyVerifyCli [] none args
