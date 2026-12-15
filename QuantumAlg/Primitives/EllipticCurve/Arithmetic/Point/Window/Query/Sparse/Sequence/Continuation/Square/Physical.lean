/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Accumulate.Square.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame

/-! # The native negative-square child on the original bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.SubtractSquare

noncomputable section

open Execution EncodedBit

/-- Fixed original operand roles of the real X minus Y-squared child. -/
def ports : PortAssignment where
  source := .numerator
  target := .work2
  multiplier := .work1
  source_target := by decide
  source_multiplier := by decide
  target_multiplier := by decide

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The existing live E coordinate, retained outside every original selected field system. -/
def outer : EncodedBit (Placement.restEncoding physical.within ports) :=
  Placement.retainedPort physical.within ports
    (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params physical.within))
    (Call.Phase.Enable.outside physical.within ports
      (Call.Phase.Enable.capacity_pos params physical.within))

/-- The actual original-bank program retains the complete address and selector-deficit suffix. -/
def program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding capacity).width).toQuantum :=
  suffixProgram capacity
    (Point.Native.SparseAccumulate.Square.program params physical.within ports physical.odd
      (outer physical))

/-- The same physical bank and native code form the common Chain's negative-square child. -/
def code : Circuit (Call.Control.model services) ctx ctx false :=
  physical.native (program physical)

end

end Query.Sparse.SubtractSquare
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
