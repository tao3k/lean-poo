/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Direct C11 Business-Verification FFI Round-Trip Tests
  (`Tests/FFIBusinessRoundtrip.lean`).
-/

import LeanPoo.FFI.BusinessExports

namespace LeanPoo.Tests.FFIBusinessRoundtrip

open LeanPoo.FFI
open LeanPoo.Quint

-- 1. Assume-Guarantee cross-service DAG closure via native FFI handles
private def buggyNodes :=
  exportBusinessNodesCons "settlement" 2 ["gateway-auth-verified"] ["balance-conserved"]
    (exportBusinessNodesCons "gateway" 1 [] [] exportBusinessNodesNil)

private def fixedNodes :=
  exportBusinessNodesCons "settlement" 2 ["gateway-auth-verified"] ["balance-conserved"]
    (exportBusinessNodesCons "gateway" 1 ["gateway-auth-callsite-guarded"] ["gateway-auth-verified"]
      exportBusinessNodesNil)

#guard exportBusinessClosureViolations buggyNodes [] == 1
#guard !(exportBusinessClosureDiagnostics buggyNodes []).isEmpty
#guard exportBusinessClosureViolations fixedNodes ["gateway-auth-callsite-guarded"] == 0
#guard (exportBusinessClosureDiagnostics fixedNodes ["gateway-auth-callsite-guarded"]).isEmpty

-- 2. Call-site guard scanner over arbitrary host-language source text
private def unguardedSnippet : String :=
  "let sess = acquire_session(req);\nsettle(sess);"

private def guardedSnippet : String :=
  "let sess = acquire_session(req);\nif (!auth_verified(sess)) return err;\nsettle(sess);"

#guard exportBusinessCallsiteViolations ["acquire_session("] ["auth_verified("] 3
  unguardedSnippet == 1
#guard exportBusinessCallsiteViolations ["acquire_session("] ["auth_verified("] 3
  guardedSnippet == 0

-- 3. Non-SMT Quint policy lock & generic auto-framed `.qnt` module emission
private def minimalQntSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addVars [{ name := "balance", ty := .int, init := .int 100 }]
    , QntSpec.addInvariants [{ name := "non_neg", expr := QntExpr.ge (.var "balance") (.int 0) }]
    ] (QntSpec.empty "minimal_business_spec")

#guard exportBusinessQuintNonSmtLocked == 1
#guard ((exportBusinessEmitQnt minimalQntSpec).splitOn "module minimal_business_spec").length > 1
#guard ((exportBusinessEmitQnt minimalQntSpec).splitOn "non_neg").length > 1

-- 4. Fail-closed `leanpoo.counterexample.v1` JSON witness validation over FFI
private def validWitnessJson : String :=
  "{\"schema\":\"leanpoo.counterexample.v1\",\"kind\":\"algebraic-law\",\"property\":\"split-no-arbitrage\",\"witness\":{\"a\":100,\"b\":100},\"expected\":160,\"actual\":180,\"note\":\"split\"}"

#guard exportBusinessValidateCounterexampleJson validWitnessJson == 1
#guard exportBusinessValidateCounterexampleJson "{\"schema\":\"wrong\",\"kind\":\"algebraic-law\"}" == 0
#guard exportBusinessValidateCounterexampleJson "not-json" == 0

-- 5. Business-preset JSON-POO strategy materialization + C4 fail-closed rails
private def agentDynamicOverlayFfi : String :=
  "{\"defaultProfile\":\"agent-sym\",\"profiles\":{\"agent-sym\":{\"extends\":\"business-state-race\",\"includeApalache\":true,\"maxSteps\":18}}}"

private def stratOkRes : String :=
  exportBusinessMaterializeStrategy agentDynamicOverlayFfi

private def stratBlockedRes : String :=
  exportBusinessMaterializeStrategy "{\"profiles\":{\"business-fast-sim\":{\"includeSim\":false}}}"

#guard (stratOkRes.splitOn "\"ok\":true").length > 1
#guard (stratOkRes.splitOn "\"defaultProfile\":\"agent-sym\"").length > 1
#guard (stratOkRes.splitOn "\"includeApalache\":true").length > 1
#guard (stratBlockedRes.splitOn "\"ok\":false").length > 1

end LeanPoo.Tests.FFIBusinessRoundtrip
