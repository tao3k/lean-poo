import LeanPoo.Quint.Runner
import LeanPoo.Quint.LeanDag
import LeanPoo.Quint.Conformance

/-!
  Compiled native CLI entrypoint (`leanpoo-quint`) for zero-interpreter-overhead:
  1. Direct `.qnt` directory scanning, content-addressed verification caching,
     POSIX process-group + RSS supervision (`ProcessGuard`), and bounded Apalache
     server-pool execution (default mode).
  2. Parallel, content-addressed, `ProcessGuard`-protected Lean 4 dependency-DAG
     verification and incremental `.olean` building (`--lean-scan` / `--lean-file`).
  3. Unified whole-repo Quint + Lean formal coverage auditing (`--audit`).
  4. Anti-confirmation-bias model-to-implementation ITF differential conformance
     (`--conformance`) and guarded fault-injection vacuity refutation (`--fault-check`).
-/

private def hasAnyFlag (args : List String) (flags : List String) : Bool :=
  args.any (fun a => flags.contains a)

def main (args : List String) : IO UInt32 :=
  if hasAnyFlag args ["--refute-suite"] then
    LeanPoo.Quint.runRefuteSuiteCli args
  else if hasAnyFlag args ["--conformance"] then
    LeanPoo.Quint.runConformanceCli args
  else if hasAnyFlag args ["--fault-check"] then
    LeanPoo.Quint.runFaultCheckCli args
  else if hasAnyFlag args ["--audit"] then
    LeanPoo.Quint.runFormalAuditCli args
  else if hasAnyFlag args ["--lean-scan", "--lean-file"] then
    LeanPoo.Quint.runLeanDagCli args
  else
    LeanPoo.Quint.runVerifyCli [] args
