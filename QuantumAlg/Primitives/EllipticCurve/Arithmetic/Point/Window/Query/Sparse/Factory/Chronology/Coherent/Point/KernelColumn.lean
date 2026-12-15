/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Column.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Column

/-! # The certified measured arithmetic uses the original six-query column on the paid row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open Query.Sparse.Source.PreparedReset

noncomputable section

private lemma same_point_operator_column {R : Register} {actual named : HilbertOperator R}
    {origin target : R.Index} {weight : ℂ} (operator : actual = named)
    (action : PointColumnAction named origin target weight) :
    PointColumnAction actual origin target weight :=
  (congrArg (fun each => PointColumnAction each origin target weight) operator).mpr action

private def measured_point_kernel_operator
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (rotated : State ctx Reference (services.HiddenState × (History × Unit)))
    (original : Store ctx × (services.HiddenState × (History × Unit))) :=
  let certified := common_column_recorded_data column environment Reference rotated
  let operator := congrFun certified.property.2 original
  fun outcome => PLift.up (congrFun operator outcome)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
