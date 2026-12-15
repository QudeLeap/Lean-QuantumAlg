/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measured.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ChronologicalPhaseColumn
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.ColumnGeometry
import all QuantumAlg.Primitives.QFT.Semiclassical.Execution.Geometry

/-! # Transport the four native fields into the affine measured column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma measured_column_of_aligned_native_action
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    (Reference : Register) (geometry : AffinePhaseGeometry ports Reference)
    (operator : HilbertOperator (ctx.register.prod Reference)) (paid : Store ctx)
    (readout : Bits active) (actual : MeasuredActionProof (ctx.register.prod Reference))
    (sameOperator : actual.operator = operator)
    (sameStart : actual.start = geometry.initial)
    (sameStop : actual.stop = clearMeasuredDigit ports Reference geometry.released.native)
    (sameCoefficient : actual.coefficient = geometry.amplitude * measuredWindowScalar ports
      paid readout (bankCoordinates ports.wires ports.qubits geometry.released.native.1).1) :
    MeasuredColumnLabel ports Reference operator paid readout geometry.chosen geometry.initial
      geometry.released.native geometry.final geometry.amplitude :=
  let aligned := align_measured_action actual sameOperator sameStart sameStop sameCoefficient
  (measured_column_from_affine_geometry ports Reference geometry operator paid readout
    aligned).down

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
