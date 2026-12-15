/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common

/-! # The native digit Hadamard in the original feedback frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

/-- Interpret the original digit Hadamard in the live feedback register. -/
private def commonFeedbackNativeOperator
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat}
    {outer tableCtx feedbackCtx : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedbackAllocation : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)))
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register) :
    UnitaryOperator (feedbackCtx.register.prod Reference) :=
  let column := bankColumnData data tableAllocation feedbackAllocation
  UnitaryOperator.prodTensor
    ((Sequence.digitH column.source.sameWires column.source.stream
      (column.source.highRemaining + column.source.lowWidth) column.source.bounded).matrix
        environment.quantum)
    (1 : UnitaryOperator Reference)

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
