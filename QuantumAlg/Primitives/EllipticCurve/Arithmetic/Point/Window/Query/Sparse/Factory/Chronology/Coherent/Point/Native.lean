/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Numerical

/-! # The complete actual point action on an original chronological row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source

noncomputable section

private lemma chronological_point_native_action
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
    (legal : ChronologicalRowDomain column.physical column.table witness offset branch position
      original.1 basis.1) :
    (Inputs.pointCompleteOperator (services := services) column.physical column.source
      environment Reference original outcome).applyVec
        (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) =
      pointVectorPrediction column.physical
        (chronologicalRowMathData column.physical witness offset branch position basis.1)
        Reference basis.2 :=
  window_actual_full_point_numerical_action column
    (chronologicalRowMathData column.physical witness offset branch position basis.1)
    sameModulus sameWidth environment Reference original outcome basis legal

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
