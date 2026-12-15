/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ChronologicalPhaseColumn

/-! # The certified native digit and released label on one measured column. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def measured_affine_geometry_equalities
    {ctx : RuntimeCtx .quantum} {total active : Nat} {ports : Ports ctx total active}
    {Reference : Register} (geometry : AffinePhaseGeometry ports Reference) :=
  let released := geometry.released
  let digit := released.nativeDigit.trans geometry.seesDigit
  let label := released.cleared.trans geometry.reaches
  (PLift.up digit, PLift.up label)

private def measured_column_from_affine_geometry
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    (Reference : Register) (geometry : AffinePhaseGeometry ports Reference)
    (operator : HilbertOperator (ctx.register.prod Reference)) (paid : Store ctx)
    (readout : Bits active)
    (action : PointColumnAction operator geometry.initial
      (clearMeasuredDigit ports Reference geometry.released.native)
      (geometry.amplitude * measuredWindowScalar ports paid readout
        (bankCoordinates ports.wires ports.qubits geometry.released.native.1).1)) :=
  let released := geometry.released
  let labels := measured_affine_geometry_equalities geometry
  let measured := @MeasuredColumnLabel.mk ctx total active ports Reference operator paid
    readout geometry.chosen geometry.initial released.native geometry.final geometry.amplitude
  PLift.up (measured labels.1.down labels.2.down action)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
