/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.DigitMatch

/-! # The actual selected feed satisfies the original Point input fields -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def original_fed_affine_fields {params : Arithmetic.Sparse.Parameters}
    {capacity total width : Nat} {ctx : RuntimeCtx .quantum} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx) (stream : Fin 2) (bound : width ≤ 15)
    (ports : Ports ctx total (width + 1))
    (placements : ∀ bit, ports.wires bit = physical.windowPlacement.position
      (((Enable.layout capacity stream width bound).source.bit bit).wire))
    (partition : S.Index ≃ (Qubits (width + 1)).Index × Rest.Index)
    (Reference : Register)
    (input numerator : Fin (2 ^ capacity)) (reference : (S.prod Reference).Index) :=
  let fed := fedClearedHeadBasis physical ports partition Reference input numerator reference
  let matched := (original_fed_seed_raw physical stream bound ports placements partition
    Reference input numerator reference).down
  PLift.up (show SelectedAffineFields physical input numerator fed.1 from matched)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
