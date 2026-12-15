/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Fed.Row

/-! # The paid reader and affine certificate use the same placed query coordinate -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source EncodedBit
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def affine_fed_query_digit
    {params : Arithmetic.Sparse.Parameters} {capacity total : Nat}
    {ctx : RuntimeCtx .quantum} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx) (index : WindowIndex total)
    (ports : Ports ctx total (selectedDigitWidth index capacity))
    (partition : S.Index ≃ (Qubits (selectedDigitWidth index capacity)).Index × Rest.Index)
    (Reference : Register) (label : (S.prod Reference).Index)
    (input numerator : Fin (2 ^ capacity)) :
    Fin (2 ^ selectedDigitWidth index capacity) :=
  let basis := fedClearedHeadBasis physical ports partition Reference input numerator label
  binaryEquiv (selectedDigitWidth index capacity)
    (bankCoordinates ports.wires ports.qubits basis.1).1

private def original_fed_geometry_with_query
    {params : Arithmetic.Sparse.Parameters} {capacity total : Nat}
    {ctx : RuntimeCtx .quantum} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx) (index : WindowIndex total)
    (ports : Ports ctx total (selectedDigitWidth index capacity))
    (partition : S.Index ≃ (Qubits (selectedDigitWidth index capacity)).Index × Rest.Index)
    (Reference : Register) (label : (S.prod Reference).Index)
    (input numerator : Fin (2 ^ capacity))
    (source : ((Qubits total).prod (Qubits total)).Index) :=
  let ready := original_fed_basis_properties physical index ports partition Reference
    label input numerator source
  let digit := affine_fed_query_digit physical index ports partition Reference label
    input numerator
  fun sites (observed : digit = originalWindowQueryDigit source index capacity) =>
    ready sites observed

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
