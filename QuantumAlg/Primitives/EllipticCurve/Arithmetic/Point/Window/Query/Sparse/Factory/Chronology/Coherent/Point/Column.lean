/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Successor
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Outcome
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands
meta import QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Column.ProofTerm

/-! # The selected actual point and inverse measurement preserve a coherent affine successor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open Query.Sparse.Source.PreparedReset

noncomputable section

private def MeasuredPointColumn {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (Reference : Register) (observed : Store ctx)
    (measured : Bits active) (point : HilbertOperator (ctx.register.prod Reference))
    (basis returned : (ctx.register.prod Reference).Index) (weight : ℂ) : Prop :=
  let digit := (bankCoordinates ports.wires ports.qubits returned.1).1
  let inverse := sourceWindowKraus ports Reference observed measured
  inverse.applyVec (point.applyVec
      (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference))) =
    (weight * measuredWindowScalar ports observed measured digit) •
      (NormalizedVector.ket (clearMeasuredDigit ports Reference returned) :
        HilbertVector (ctx.register.prod Reference))

private lemma measured_point_column_of_action {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat} (ports : Ports ctx totalBits active)
    (Reference : Register) (observed : Store ctx) (measured : Bits active)
    (point : HilbertOperator (ctx.register.prod Reference))
    (basis returned : (ctx.register.prod Reference).Index) (weight : ℂ)
    (action : point.applyVec
        (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) =
      weight • (NormalizedVector.ket returned : HilbertVector (ctx.register.prod Reference))) :
    MeasuredPointColumn ports Reference observed measured point basis returned weight := by
  unfold MeasuredPointColumn
  dsimp only
  rw [action, HilbertOperator.applyVec_smul,
    measured_inverse_column ports Reference observed measured returned, smul_smul]

private def PointColumnAction {R : Register} (operator : HilbertOperator R)
    (first last : R.Index) (weight : ℂ) : Prop :=
  operator.applyVec (NormalizedVector.ket first : HilbertVector R) =
    weight • (NormalizedVector.ket last : HilbertVector R)

private def chronologicalColumnSuccessor
    {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (Reference : Register) (basis : (ctx.register.prod Reference).Index) :
    (ctx.register.prod Reference).Index :=
  chronologicalPointSuccessor (params := params) (capacity := capacity) (scalarWidth := scalarWidth)
    (ctx := ctx) column.physical witness offset branch position Reference basis

private def ScheduledPointColumnAction
    {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (outcome : CompletePointOutcome column.physical column.source (services := services))
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (basis : (ctx.register.prod Reference).Index) : Prop :=
  let point := Inputs.pointCompleteOperator (services := services) column.physical column.source
    environment Reference original outcome
  let successor := chronologicalColumnSuccessor (params := params) (capacity := capacity)
    (scalarWidth := scalarWidth) (ctx := ctx) column witness offset branch position Reference basis
  PointColumnAction point basis successor (Inputs.originalPointWordAmplitude capacity)

private lemma chronological_point_column_action
    {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (outcome)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (basis : (ctx.register.prod Reference).Index)
    (sameModulus : Arithmetic.Sparse.modulus params = witness.curve.field.modulus)
    (sameWidth : column.physical.width = high + low)
    (offsetLegal : rawOffsetDomain witness offset)
    (good : originalFirstGoodEvent witness offset branch = true)
    (large : FirstWindowLargeOrder witness)
    (legal : ChronologicalRowDomain column.physical column.table witness offset branch position
      original.1 basis.1) :
    ScheduledPointColumnAction (params := params) (capacity := capacity)
      (scalarWidth := scalarWidth) (high := high) (low := low) (ctx := ctx) (bounded := bounded)
      column (services := services) environment Reference (History := History) original outcome
      witness offset branch position basis := by
  have native := @chronological_point_native_action params capacity scalarWidth high low ctx
    bounded column services environment Reference History original outcome witness offset branch
    position basis sameModulus sameWidth legal
  let physical : Call.Sparse.Parameters params capacity ctx := column.physical
  have successor := chronological_point_prediction_successor (params := params)
    (capacity := capacity) (scalarWidth := scalarWidth) (ctx := ctx) physical witness offset
    branch position offsetLegal good large Reference basis
  compose_original_point_column ScheduledPointColumnAction, native, successor

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
