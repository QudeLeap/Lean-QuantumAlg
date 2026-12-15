/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.ActualBankBlocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Actual.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Measured
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.AffineGeometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.GeometryAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.ActionFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Geometry.Bases
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.AtCut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Ports
import all QuantumAlg.Primitives.QFT.Semiclassical.Execution.Geometry

/-! # The oriented action exposes the actual raw operator and scalar -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section


attribute [local irreducible] native_measure_affine_domain raw_fed_measured_window_blocks
  affine_native_result_basis

private def paid_weight_at_native_basis {ctx : RuntimeCtx .quantum}
    {total active : Nat} {Ref : Register}
    (ports : Ports ctx total active) (paid : Store ctx) (bits : Bits active)
    (amplitude : ℂ) (middle : (ctx.register.prod Ref).Index) : ℂ :=
  amplitude * measuredWindowScalar ports paid bits
    (bankCoordinates ports.wires ports.qubits middle.1).1

private structure MeasuredActionRawFields (R : Register)
    (raw : HilbertOperator R) (paidWeight : ℂ) where
  action : MeasuredActionProof R
  rawMatches : action.operator = raw
  weightMatches : action.coefficient = paidWeight

private def certified_raw_fields {R : Register} {raw : HilbertOperator R}
    {start stop : R.Index} {weight : ℂ}
    (verified : PointColumnAction raw start stop weight) :
    MeasuredActionRawFields R raw weight :=
  @MeasuredActionRawFields.mk R raw weight (measured_action_proof verified) rfl rfl

private def measured_action_raw_fields_at_affine_basis {params : Arithmetic.Sparse.Parameters}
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
  certified_raw_fields verified.down

private def measured_action_raw_operator {R : Register} {raw : HilbertOperator R}
    {weight : ℂ} (fields : MeasuredActionRawFields R raw weight) :
    PLift (fields.action.operator = raw) :=
  @PLift.up _ fields.rawMatches

private def measured_action_weight_at_released_basis {R : Register} {raw : HilbertOperator R}
    {weightAt : R.Index → ℂ} {native released : R.Index}
    (fields : MeasuredActionRawFields R raw (weightAt native))
    (same : released = native) : PLift (fields.action.coefficient = weightAt released) :=
  @PLift.up _ (fields.weightMatches.trans (congrArg weightAt same.symm))

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
