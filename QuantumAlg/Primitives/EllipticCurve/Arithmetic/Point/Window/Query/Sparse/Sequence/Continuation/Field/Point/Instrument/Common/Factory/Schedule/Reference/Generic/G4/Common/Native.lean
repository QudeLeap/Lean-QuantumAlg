/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Feedback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release.Execute

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release.Finish

/-! # Original native common run through both lexical releases -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel)

private lemma common_boundary_run_native
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :
    data.common_boundary_run services environment Reference
      (fun tableAllocation feedbackAllocation =>
        let column := bankColumnData data tableAllocation feedbackAllocation
        UnitaryOperator.prodTensor
          ((Sequence.digitH column.source.sameWires column.source.stream
            (column.source.highRemaining + column.source.lowWidth) column.source.bounded).matrix
              environment.quantum)
          (1 : UnitaryOperator Reference)) state =
      (data.commonCode services).execute environment Reference state := by
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let built := data.commonTerminalPaidState services environment Reference state
  let feedback := terminalFeedbackFrame table.1 capacity lowWidth
  let current := feedbackTerminalInput capacity lowWidth Reference built
  have native := data.commonFeedbackBoundaryRun_native services table.2
    environment Reference current
  have feedbackExecution := data.common_feedback_scope_execute_terminal services table.2
    environment Reference built
  have released := (congrArg (data.commonFeedbackRelease services table.2 Reference)
    native).trans feedbackExecution.symm
  change data.commonTableFinishFromFeedback services Reference
    (data.commonFeedbackRelease services table.2 Reference
      (data.commonFeedbackBoundaryRun services table.2 environment Reference
        (data.commonFeedbackNativeOperator table.2 feedback.2 (services := services)
          environment Reference) current)) = _
  exact (congrArg (data.commonTableFinishFromFeedback services Reference) released).trans
    (data.commonTableFinishFromFeedback_execute services environment Reference state)

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
