/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Column.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Outcome
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Common.Chain

/-! # The certified complete column only changes the history of its original returned Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private def common_column_record_keeps_read
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (rotated : State ctx Reference (services.HiddenState × (History × Unit)))
    {shape : CShape} (read : CInputRef ctx shape) (free : CommonChainReadFree column read)
    (entry : Store ctx × (services.HiddenState × (History × Unit)))
    (outcome : CompletePointOutcome column.physical column.source (services := services)) :=
  let certified := common_column_recorded_data column environment Reference rotated
  let exactRecord := congrFun (congrFun certified.property.1 entry) outcome
  let exactStore := congrArg Prod.fst exactRecord
  let kept := (original_complete_point_read column read free entry outcome).down
  PLift.up ((congrArg (fun store : Store ctx => store.read read) exactStore).trans kept)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
