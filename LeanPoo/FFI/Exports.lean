/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Zero-Serialization Direct C11 Object & Scalar ABI for `LeanPoo`
  (`LeanPoo.FFI.Exports`).

  Exports kernel-verified `LeanPoo` constructors and operations directly over
  native C scalars (`uint32_t`, `uint64_t`, `uint8_t`) and first-class
  `lean_object*` handles (`Array UInt64`, `C3.Graph`, `C4.Graph`, `List String`,
  `String`, `Except C4.Error (List String)`) — ZERO JSON AND ZERO BINARY CODEC!
-/

import LeanPoo.Prototype.C3
import LeanPoo.C4.Ranked
import LeanPoo.Proof.Invalidation
import LeanPoo.Quint.Cache
import LeanPoo.FFI.BitmaskInvalidation
import LeanPoo.FFI.EvolutionExports
import LeanPoo.FFI.EvolutionCheckpointExports

namespace LeanPoo.FFI

open LeanPoo.FFI.BitmaskInvalidation

/-- Monotonic C ABI version (`1`). -/
@[export leanpoo_ffi_abi_version]
def abiVersion : UInt32 := 1

/-- Direct unboxed scalar check (`1` if `depMask & touchedMask != 0`, else `0`). -/
@[export leanpoo_ffi_obl_affected64]
def exportOblAffected64 (depMask touchedMask : UInt64) : UInt8 :=
  if oblAffected64 depMask touchedMask then 1 else 0

/-- Direct native `Array UInt64` handle constructors for persistent obligation tables. -/
@[export leanpoo_ffi_u64_array_empty]
def exportU64ArrayEmpty (cap : USize) : Array UInt64 :=
  Array.mkEmpty cap.toNat

@[export leanpoo_ffi_u64_array_push]
def exportU64ArrayPush (arr : Array UInt64) (mask : UInt64) : Array UInt64 :=
  arr.push mask

/-- Direct native `Array UInt64` scan returning the 64-bit pending obligation mask. -/
@[export leanpoo_ffi_pending_mask64]
def exportPendingMask64 (depMasks : Array UInt64) (touchedMask : UInt64) : UInt64 :=
  computePendingMask64 depMasks touchedMask

/-- Direct unboxed fail-closed `closePending` certificate transition (`~10 ns`). -/
@[export leanpoo_ffi_close_pending64]
def exportClosePending64
    (prevCertMask fullMask pendingMask dischargedMask : UInt64) : UInt64 :=
  closePendingMask64 prevCertMask fullMask pendingMask dischargedMask

/-- Direct native `C3.Graph` & `C4.Graph` handle constructors (`0` serialization). -/
@[export leanpoo_ffi_c3_graph_nil]
def exportC3GraphNil : LeanPoo.Prototype.C3.Graph := []

@[export leanpoo_ffi_c3_graph_cons]
def exportC3GraphCons
    (name : String) (parents : List String) (g : LeanPoo.Prototype.C3.Graph) :
    LeanPoo.Prototype.C3.Graph :=
  (name, parents) :: g

@[export leanpoo_ffi_c3_graph_reverse]
def exportC3GraphReverse (g : LeanPoo.Prototype.C3.Graph) :
    LeanPoo.Prototype.C3.Graph :=
  g.reverse

@[export leanpoo_ffi_c4_graph_of_c3]
def exportC4GraphOfC3 (g : LeanPoo.Prototype.C3.Graph) : LeanPoo.C4.Graph :=
  { nodes := g.map fun (nm, ps) => { name := nm, parentOrders := [ps] } }

/-- Direct native `C3.Graph` linearization (`0` serialization). -/
@[export leanpoo_ffi_c3_linearize]
def exportC3Linearize
    (g : LeanPoo.Prototype.C3.Graph) (root : String) :
    Except LeanPoo.C4.Error (List String) :=
  LeanPoo.Prototype.C3.linearize g root

/-- Direct scalar error-code & offending-node projectors over `LeanPoo.C4.Error`. -/
@[export leanpoo_ffi_c4_error_code]
def exportC4ErrorCode (e : LeanPoo.C4.Error) : UInt32 :=
  match e with
  | .unknownNode _        => 1
  | .duplicateNode _      => 2
  | .cycle _              => 3
  | .inconsistentOrder    => 4
  | .incompatibleSuffixes => 6
  | .suffixOrderViolation => 7

@[export leanpoo_ffi_c4_error_node]
def exportC4ErrorNode (e : LeanPoo.C4.Error) : String :=
  match e with
  | .unknownNode nm   => nm
  | .duplicateNode nm => nm
  | .cycle nm         => nm
  | _                 => ""

/-- Direct native `C4.Graph` reverse-inheritance impact reachability. -/
@[export leanpoo_ffi_impact_nodes]
def exportImpactNodes
    (g : LeanPoo.C4.Graph) (changed : List String) : List String :=
  LeanPoo.Proof.invalidatedNodes g changed

/-- Direct `String -> String` 128-bit `CodeSubject` attestation digest. -/
@[export leanpoo_ffi_hash128_str]
def exportHash128Str (payload : String) : String :=
  LeanPoo.Quint.hashString128 payload

end LeanPoo.FFI
