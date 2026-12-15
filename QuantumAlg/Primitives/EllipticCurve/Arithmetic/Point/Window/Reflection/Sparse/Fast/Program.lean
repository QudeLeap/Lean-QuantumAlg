/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Reflection.Fast.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Window

/-! # Fixed-modulus two-word reflection on the complete window bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Reflection.Sparse

noncomputable section

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)

/-- The field modulus fits the actual frame even when its physical word has slack. -/
def fastConstant : Fin (2 ^ capacity) :=
  ⟨Arithmetic.Sparse.modulus params, Nat.lt_of_lt_of_le
    (Arithmetic.Sparse.modulus_lt_capacity params)
    (Nat.pow_le_pow_right Nat.zero_lt_two within)⟩

def fastPointProgram := Native.SparseReflection.Fast.program capacity
  (Call.Phase.Enable.capacity_pos params within) (fastConstant params within)

/-- A single prefix placement keeps every original address and deficit system. -/
def fastProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding capacity).width).toQuantum :=
  (fastPointProgram params within).onBinaryPrefix (Call.Phase.Window.suffixEncoding capacity).width

end
end Reflection.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
