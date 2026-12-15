/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Feedback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Path
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Child

/-! # The actual common point child on the original feedback terminal -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat}
  {outer tableCtx : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel)
  (tableAllocation : QuantumAllocationFrame outer outer tableCtx
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))

/-- Execute that original child with its actual terminal path before the lexical release. -/
private def commonFeedbackBoundaryRun
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (operator : UnitaryOperator
      ((terminalFeedbackFrame tableCtx capacity lowWidth).1.register.prod Reference))
    {History : Type} [Fintype History]
    (state : State (terminalFeedbackFrame tableCtx capacity lowWidth).1 Reference
      (services.HiddenState × History)) :
    State (terminalFeedbackFrame tableCtx capacity lowWidth).1 Reference
      (services.HiddenState ×
        (History × (data.commonFeedbackTerminalCode services tableAllocation).Path)) := by
  let child := data.commonFeedbackRawChildRun services tableAllocation environment Reference
    operator state
  let samePath := data.common_feedback_terminal_path services tableAllocation
  exact State.mapHistory child
    (fun record => (record.1, (record.2.1, cast samePath.symm record.2.2)))

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
