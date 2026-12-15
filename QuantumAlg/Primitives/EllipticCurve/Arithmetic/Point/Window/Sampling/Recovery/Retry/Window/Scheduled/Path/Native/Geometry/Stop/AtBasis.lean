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

/-! # The measured affine action clears its actual transported native basis -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] native_measure_affine_domain raw_fed_measured_window_blocks
  affine_native_result_basis


private structure MeasuredActionAtNativeBasis (R : Register)
    (clear : R.Index → R.Index) (native : R.Index) where
  action : MeasuredActionProof R
  stopMatches : action.stop = clear native

private def certified_stop {R : Register} {operator : HilbertOperator R}
    {start : R.Index} {coefficient : ℂ} (clear : R.Index → R.Index) (native : R.Index)
    (verified : PointColumnAction operator start (clear native) coefficient) :
    MeasuredActionAtNativeBasis R clear native :=
  @MeasuredActionAtNativeBasis.mk R clear native (measured_action_proof verified) rfl

private def measured_action_with_stop_at_affine_basis {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total before later scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index)
    (entry : AffinePointNativeRecord (outer := outer) services History)
    (point : AffinePointNativeOutcome bank services) (bits : Bits (seedActiveWidth high low))
    (certified : @native_measure_affine_domain params capacity rows high low total before later
      scalarWidth outer bank ports scratch S coordinates services environment Reference History
      historyFinite state clear data reference entry) :=
  let verified := @paid_measured_original_column_at params capacity rows high low total before
    later scalarWidth outer bank ports scratch S coordinates services environment Reference
    History historyFinite state clear data reference entry point bits certified
  certified_stop (clearMeasuredDigit ports (S.prod Reference)) _ verified.down

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
