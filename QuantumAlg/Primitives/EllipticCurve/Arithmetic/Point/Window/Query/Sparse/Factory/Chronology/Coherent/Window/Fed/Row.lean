/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Fed.PointGeometry

/-! # The selected physical basis and the recorded paid table give the original Point domain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open Query.Sparse.Source.PreparedReset Sampling

noncomputable section

private def original_fed_basis_properties
    {params : Arithmetic.Sparse.Parameters} {capacity total : Nat}
    {ctx : RuntimeCtx .quantum} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx) (index : WindowIndex total)
    (ports : Ports ctx total (selectedDigitWidth index capacity))
    (partition : S.Index ≃ (Qubits (selectedDigitWidth index capacity)).Index × Rest.Index)
    (Reference : Register) (label : (S.prod Reference).Index)
    (input numerator : Fin (2 ^ capacity))
    (branch : ((Qubits total).prod (Qubits total)).Index) :=
  let actual := fedClearedHeadBasis physical ports partition Reference input numerator label
  fun placements observed =>
    let fields := (original_fed_affine_fields physical index.stream
      (index.queryAddressBound capacity) ports placements partition Reference
      input numerator label).down
    let hasRaw := selected_affine_has_raw physical input numerator actual.1 fields
    let observedDigit := seeded_affine_selected_digit physical index ports placements branch
      actual.1 hasRaw observed
    (PLift.up fields, PLift.up observedDigit)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
