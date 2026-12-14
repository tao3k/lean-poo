import LeanPoo.Quint.Runner

/-!
  Compiled native CLI entrypoint (`leanpoo-quint`) for zero-interpreter-overhead
  direct `.qnt` directory scanning, content-addressed verification caching,
  POSIX process-group + RSS supervision (`ProcessGuard`), and bounded Apalache
  server-pool execution.
-/

def main (args : List String) : IO UInt32 :=
  LeanPoo.Quint.runVerifyCli [] args
