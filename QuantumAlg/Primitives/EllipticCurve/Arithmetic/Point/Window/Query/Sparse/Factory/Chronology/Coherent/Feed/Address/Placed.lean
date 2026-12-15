/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Address
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Digit.Placement

/-! # The actual placed sparse basis supplies the table digit without a caller decoder -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma actual_query_digit_of_placed_basis {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bounded : width ≤ 15)
    (ports : Ports ctx totalBits (width + 1)) (state : Raw capacity)
    (positions : ∀ bit, ports.wires bit =
      physical.windowPlacement.position (digitBit capacity stream width bounded bit).wire) :
    RuntimeTable.index ((streamBit capacity stream).get state)
      ((selector capacity stream width bounded).addressLabelAt width 0 (by omega) 0
        (by omega) state) =
      binaryEquiv (width + 1) (bankCoordinates ports.wires ports.qubits
        (Seed.basis physical state)).1 := by
  apply actual_query_digit_of_bits capacity stream width bounded
  intro bit
  rw [measured_digit_coordinate physical stream bounded ports state bit (positions bit),
    Equiv.apply_symm_apply]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
