/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Universal Zero-CLI Quint C11 FFI Round-Trip Tests
  (`Tests/FFIQuintRoundtrip.lean`).

  Strictly independent of `LeanPoo.Business`: verifies all five universal Quint
  C11 FFI entrypoints exported by `LeanPoo.FFI.QuintExports`.
-/

import LeanPoo.FFI.QuintExports

namespace LeanPoo.Tests.FFIQuintRoundtrip

open LeanPoo.FFI
open LeanPoo.Quint

-- 1. Generic auto-framed `.qnt` module emission
private def minimalQntSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addVars [{ name := "counter", ty := .int, init := .int 0 }]
    , QntSpec.addInvariants [{ name := "non_neg", expr := QntExpr.ge (.var "counter") (.int 0) }]
    ] (QntSpec.empty "generic_protocol_spec")

#guard ((exportQuintEmit minimalQntSpec).splitOn "module generic_protocol_spec").length > 1
#guard ((exportQuintEmit minimalQntSpec).splitOn "non_neg").length > 1

-- 2. Official Quint JSON IR feature extraction & frame-aware static effect audit
private def sampleIrJson : String :=
  "{\"stage\":\"typechecking\",\"errors\":[],\"warnings\":[],\"modules\":[{\"id\":1,\"name\":\"protocol_cache\",\"declarations\":[{\"id\":2,\"kind\":\"var\",\"name\":\"epoch\",\"typeAnnotation\":{\"kind\":\"int\"}},{\"id\":3,\"kind\":\"var\",\"name\":\"lockHeld\",\"typeAnnotation\":{\"kind\":\"bool\"}},{\"id\":10,\"kind\":\"def\",\"name\":\"unsafeBump\",\"qualifier\":\"action\",\"expr\":{\"id\":11,\"kind\":\"app\",\"opcode\":\"actionAll\",\"args\":[{\"id\":12,\"kind\":\"app\",\"opcode\":\"assign\",\"args\":[{\"id\":13,\"kind\":\"name\",\"name\":\"epoch\"},{\"id\":14,\"kind\":\"app\",\"opcode\":\"imul\",\"args\":[{\"id\":15,\"kind\":\"name\",\"name\":\"epoch\"},{\"id\":16,\"kind\":\"int\",\"value\":2}]}]},{\"id\":17,\"kind\":\"app\",\"opcode\":\"assign\",\"args\":[{\"id\":18,\"kind\":\"name\",\"name\":\"lockHeld\"},{\"id\":19,\"kind\":\"name\",\"name\":\"lockHeld\"}]}]}},{\"id\":20,\"kind\":\"def\",\"name\":\"invEpoch\",\"qualifier\":\"val\",\"expr\":{\"id\":21,\"kind\":\"app\",\"opcode\":\"ige\",\"args\":[{\"id\":22,\"kind\":\"name\",\"name\":\"epoch\"},{\"id\":23,\"kind\":\"int\",\"value\":0}]}}]}],\"effects\":{}}"

private def featRes : String :=
  exportQuintExtractFeatures sampleIrJson "protocol_cache"

private def auditRes : String :=
  exportQuintAuditIr sampleIrJson
    "{\"sensitiveGuards\":{\"epoch\":[\"lockHeld\"]},\"requireInvariantCoverage\":true}"
    "protocol_cache"

#guard (featRes.splitOn "\"ok\":true").length > 1
#guard (featRes.splitOn "\"hasNonlinearArith\":true").length > 1
#guard (auditRes.splitOn "\"ok\":true").length > 1
#guard (auditRes.splitOn "\"unchecked-sensitive-mutation\"").length > 1
#guard ((exportQuintAuditIr sampleIrJson "" "missing_mod").splitOn "\"ok\":false").length > 1

-- 3. Universal C3/C4 JSON-POO QuintSuitePolicy materialization + fail-closed rails
private def baseGenericPolicy : String :=
  "{\"defaultProfile\":\"base-sim\",\"noisePolicy\":\"strict\",\"scanRoots\":[],\"profiles\":{\"base-sim\":{\"$sealed\":[\"includeSim\"],\"$min\":{\"maxSteps\":4},\"includeTest\":true,\"includeSim\":true,\"includeTlc\":false,\"includeApalache\":false,\"includeMutants\":true,\"simSamples\":500,\"simSteps\":16,\"mutantSimSamples\":200,\"mutantSimSteps\":16,\"maxSteps\":8,\"mutantBackend\":\"sim\"}},\"rules\":[]}"

private def validOverlay : String :=
  "{\"defaultProfile\":\"custom-bmc\",\"profiles\":{\"custom-bmc\":{\"extends\":\"base-sim\",\"includeTlc\":true,\"includeApalache\":true,\"maxSteps\":14}}}"

private def sealedBypassOverlay : String :=
  "{\"profiles\":{\"base-sim\":{\"includeSim\":false}}}"

private def polOkRes : String := exportQuintMaterializePolicy baseGenericPolicy validOverlay
private def polBadRes : String := exportQuintMaterializePolicy baseGenericPolicy sealedBypassOverlay

#guard (polOkRes.splitOn "\"ok\":true").length > 1
#guard (polOkRes.splitOn "\"defaultProfile\":\"custom-bmc\"").length > 1
#guard (polOkRes.splitOn "\"includeApalache\":true").length > 1
#guard (polOkRes.splitOn "\"includeTlc\":true").length > 1
#guard (polBadRes.splitOn "\"ok\":false").length > 1

-- 4. Universal ITF counterexample parsing & state diff extraction
private def sampleItf : String :=
  "{\"#meta\":{\"format\":\"ITF\",\"status\":\"violation\",\"source\":\"protocol_cache.qnt\"},\"vars\":[\"epoch\",\"lockHeld\"],\"states\":[{\"#meta\":{\"index\":0},\"epoch\":{\"#bigint\":\"1\"},\"lockHeld\":false},{\"#meta\":{\"index\":1},\"epoch\":{\"#bigint\":\"-1\"},\"lockHeld\":false}]}"

private def itfRes : String :=
  exportQuintParseItf sampleItf "invEpoch" "tlc"

#guard (itfRes.splitOn "\"ok\":true").length > 1
#guard (itfRes.splitOn "\"isViolation\":true").length > 1
#guard (itfRes.splitOn "\"stateCount\":2").length > 1
#guard (itfRes.splitOn "\"schema\":\"leanpoo.counterexample.v1\"").length > 1
#guard ((exportQuintParseItf "not-json" "invEpoch" "sim").splitOn "\"ok\":false").length > 1

end LeanPoo.Tests.FFIQuintRoundtrip
