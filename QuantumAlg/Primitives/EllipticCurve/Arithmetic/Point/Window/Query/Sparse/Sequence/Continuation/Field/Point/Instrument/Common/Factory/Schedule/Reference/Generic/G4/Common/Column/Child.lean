/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary

/-! # The actual feedback child before terminal path relabeling -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

/-- Evaluate the original child on its complete native terminal-frame state and supplied action. -/
private def commonFeedbackRawChildRun
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat}
    {outer tableCtx : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel)
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (operator : UnitaryOperator
      ((terminalFeedbackFrame tableCtx capacity lowWidth).1.register.prod Reference))
    {History : Type} [Fintype History]
    (state : State (terminalFeedbackFrame tableCtx capacity lowWidth).1 Reference
      (services.HiddenState × History)) :=
  let feedback := terminalFeedbackFrame tableCtx capacity lowWidth
  let column := bankColumnData data tableAllocation feedback.2
  column.common_chain_boundary_run environment Reference operator state

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
