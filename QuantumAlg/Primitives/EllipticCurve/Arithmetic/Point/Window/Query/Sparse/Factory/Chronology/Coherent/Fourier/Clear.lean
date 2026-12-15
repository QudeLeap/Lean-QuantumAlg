/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column

/-! # The same inverse measurement clears precisely the selected actual digit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma clear_measured_digit_eq {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (Reference : Register)
    (before : (ctx.register.prod Reference).Index) (after : ctx.register.Index)
    (clear : (bankCoordinates ports.wires ports.qubits after).1 = Partner.zeroBits active)
    (sameComplement : (bankCoordinates ports.wires ports.qubits after).2 =
      (bankCoordinates ports.wires ports.qubits before.1).2) :
    clearMeasuredDigit ports Reference before = (after, before.2) := by
  let coordinates := referenceBankCoordinates ports.wires ports.qubits Reference
  apply coordinates.injective
  calc
    _ = (Partner.zeroBits active, (coordinates before).2) := coordinates.apply_symm_apply _
    _ = coordinates (after, before.2) := by
      change (Partner.zeroBits active,
        ((bankCoordinates ports.wires ports.qubits before.1).2, before.2)) =
          ((bankCoordinates ports.wires ports.qubits after).1,
            ((bankCoordinates ports.wires ports.qubits after).2, before.2))
      rw [clear, sameComplement]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
