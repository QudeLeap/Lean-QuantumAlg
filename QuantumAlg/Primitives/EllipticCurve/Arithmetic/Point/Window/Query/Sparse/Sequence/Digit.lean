/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Hadamard
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame

/-! # The original whole-digit Hadamard -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence

noncomputable section

open Execution EncodedBit BinaryLabelEncoding
open EncodedBit.WindowLookup

/-- The original stream and address word receive H on their same existing bank. -/
def digitH {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout same (wordHadamardProgram (QubitLayout.canonical (encoding capacity).width)
      .empty (Enable.layout capacity stream width bounded).source
      (Enable.layout capacity stream width bounded).source_injective)

end

end Query.Sparse.Sequence
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
