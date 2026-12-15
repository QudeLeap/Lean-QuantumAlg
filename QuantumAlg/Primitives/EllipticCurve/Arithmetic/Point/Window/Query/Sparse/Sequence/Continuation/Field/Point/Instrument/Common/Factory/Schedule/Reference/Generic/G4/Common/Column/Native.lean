/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Child
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Path
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Transport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Feedback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.History.Path.Transport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared

/-! # Original native feedback child with its terminal path -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

/-- The native Hadamard callback executes the original terminal feedback child. -/
private lemma commonFeedbackBoundaryRun_native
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
    data.commonFeedbackBoundaryRun services tableAllocation environment Reference
      (data.commonFeedbackNativeOperator tableAllocation feedback.2 (services := services)
        environment Reference) state =
      (data.commonFeedbackTerminalCode services tableAllocation).execute
        environment Reference state := by
  intro feedback
  let column := bankColumnData data tableAllocation feedback.2
  have native := data.common_feedback_native_child_execute_heq services tableAllocation
    environment Reference state
  unfold commonFeedbackBoundaryRun
  exact eq_of_heq ((State.mapHistory_path_cast_heq
    (ctx := feedback.1) (Reference := Reference)
    (SourcePath := (column.commonChainCode (services := services)).Path)
    (TargetPath := (data.commonFeedbackTerminalCode services tableAllocation).Path)
    (data.common_feedback_terminal_path services tableAllocation).symm
    (data.commonFeedbackRawChildRun services tableAllocation environment Reference
      (data.commonFeedbackNativeOperator tableAllocation feedback.2 (services := services)
        environment Reference) state)).trans native)

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
