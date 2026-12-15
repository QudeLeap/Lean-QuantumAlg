/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Child
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.History.Execution.Equality
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Feedback

/-! # Internal execution transport across the native terminal path types -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

/-- Transport actual native child execution to the original placed code before relabeling. -/
private lemma common_feedback_native_child_execute_heq
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat}
    {outer tableCtx : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel)
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (terminalFeedbackFrame tableCtx capacity lowWidth).1 Reference
      (services.HiddenState × History)) :
    let feedback := terminalFeedbackFrame tableCtx capacity lowWidth
    HEq (data.commonFeedbackRawChildRun services tableAllocation environment Reference
      (data.commonFeedbackNativeOperator tableAllocation feedback.2 (services := services)
        environment Reference) state)
      ((data.commonFeedbackTerminalCode services tableAllocation).execute
        environment Reference state) := by
  intro feedback
  let column := bankColumnData data tableAllocation feedback.2
  have native := column.common_chain_boundary_run_native (services := services)
    environment Reference state
  have placed := data.common_feedback_child_execute services tableAllocation feedback.2
    environment Reference state
  have terminal := Circuit.execute_heq_of_code_eq
    (data.common_feedback_terminal_code_eq_placed services tableAllocation)
    environment Reference state
  simpa only [commonFeedbackRawChildRun, commonFeedbackNativeOperator] using
    (heq_of_eq native).trans ((heq_of_eq placed.symm).trans terminal.symm)

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
