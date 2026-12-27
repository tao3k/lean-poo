/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Direct Zero-Serialization Object & Scalar FFI Verification Suite
  (`Tests/FFIRoundtrip.lean`).
-/

import LeanPoo.FFI.Exports

namespace LeanPoo.Tests.FFIRoundtrip

open LeanPoo.FFI

#guard abiVersion == 1

private def sampleGraph : LeanPoo.Prototype.C3.Graph :=
  exportC3GraphReverse
    (exportC3GraphCons "custom" ["fast", "quiet"]
      (exportC3GraphCons "quiet" ["base"]
        (exportC3GraphCons "fast" ["base"]
          (exportC3GraphCons "base" [] exportC3GraphNil))))

#guard match exportC3Linearize sampleGraph "custom" with
  | .ok xs => xs == ["custom", "fast", "quiet", "base"]
  | .error _ => false

private def cyclicGraph : LeanPoo.Prototype.C3.Graph :=
  [("a", ["b"]), ("b", ["a"])]

#guard match exportC3Linearize cyclicGraph "a" with
  | .error e => exportC4ErrorCode e == 3 && exportC4ErrorNode e == "a"
  | .ok _ => false

#guard match exportC3Linearize sampleGraph "missing" with
  | .error e => exportC4ErrorCode e == 1 && exportC4ErrorNode e == "missing"
  | .ok _ => false

#guard exportImpactNodes (exportC4GraphOfC3 sampleGraph) ["quiet"] ==
  ["quiet", "custom"]

private def sampleOblTable : Array UInt64 :=
  exportU64ArrayPush (exportU64ArrayPush (exportU64ArrayEmpty 4) 0b0001) 0b1000

#guard exportPendingMask64 sampleOblTable 0b1000 == 0b0010
#guard exportClosePending64 0b1111 0b1111 0b0010 0b0010 == 0b1111
#guard exportClosePending64 0b1111 0b1111 0b0010 0b0000 == 0
#guard (exportHash128Str "kontinuum-edvm-quaternary").length == 32

end LeanPoo.Tests.FFIRoundtrip
