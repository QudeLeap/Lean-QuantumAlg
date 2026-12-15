/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Measured
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Actual.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Geometry.Stop.AtBasis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Inputs

/-! # Carry the measured action and its checked cleared basis as data -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] native_measure_affine_domain raw_fed_measured_window_blocks
  affine_native_result_basis

private def measured_action_at_native_inputs_with_stop
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (inputs.ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index)
    (entry : AffinePointNativeRecord (outer := outer) services History)
    (point : AffinePointNativeOutcome inputs.bank services)
    (bits : Bits (seedActiveWidth inputs.high inputs.low))
    (certified : @native_measure_affine_domain params capacity inputs.rows inputs.high inputs.low
      total before later scalarWidth outer inputs.bank inputs.ports inputs.scratch S
      inputs.coordinates services environment Reference History historyFinite state clear data
      reference entry) :
    let Ref := S.prod Reference
    let scope := @paid_inserted_frame_register outer capacity inputs.high inputs.low services Ref
    let native := affine_native_result_basis inputs.bank inputs.ports inputs.coordinates
      Reference data reference
    MeasuredActionAtNativeBasis (outer.register.prod Ref) (clearMeasuredDigit inputs.ports Ref)
      (cast (congrArg Register.Index scope.symm) native) := by
  cases inputs with
  | mk rows high low bank ports scratch coordinates =>
    exact @measured_action_with_stop_at_affine_basis params capacity rows high low total before
      later scalarWidth outer bank ports scratch S coordinates services environment Reference
      History historyFinite state clear data reference entry point bits certified

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
