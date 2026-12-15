/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data

/-! # Actual complete Point numerical action on the original domain -/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

private lemma window_actual_full_point_numerical_action
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (sameWidth : data.physical.width = highRemaining + lowWidth)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (outcome) (basis : (ctx.register.prod Reference).Index)
    (domain : numericalInputDomain data.physical data.table math original.1 basis.1) :
    HilbertOperator.applyVec
      (Inputs.pointCompleteOperator (services := services) data.physical data.source environment
        Reference original outcome)
      (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) =
      pointVectorPrediction data.physical math Reference basis.2 := by
  have actualAction := @Inputs.point_complete_basis_action params capacity ctx data.physical
    data.source services environment Reference History original outcome basis
  let queries := packSixQueries (fun index => data.source.Outcome (services := services) index)
    outcome.1.1.1.1.1 outcome.1.1.1.1.2 outcome.1.1.2
    outcome.2.1.1 outcome.2.2.1 outcome.2.2.2.1
  have numerical := window_full_point_numerical_vector data.physical data.fits data.table
    data.feedback math sameModulus sameWidth environment Reference original basis domain queries
    (math.initial data.physical) outcome.1.1.1.2 (math.initial data.physical)
    outcome.1.2.2.2.1.2
  exact actualAction.trans numerical

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
