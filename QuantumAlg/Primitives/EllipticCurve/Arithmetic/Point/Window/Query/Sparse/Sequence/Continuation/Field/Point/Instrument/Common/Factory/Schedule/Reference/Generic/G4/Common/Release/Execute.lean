/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.OperationalEquiv
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Feedback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release.Finish
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release.Path.History
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.History.Associativity
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.History.Execution.Equality

/-! # The actual table finish after executing its original feedback program -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

/-- Executing both original programs and releasing the table recovers the exact common run. -/
private lemma commonTableFinishFromFeedback_execute
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :
    let table := terminalTableFrame outer capacity highRemaining lowWidth
    data.commonTableFinishFromFeedback services Reference
      ((data.commonFeedbackScopeCode services table.2).execute environment Reference
        (data.commonTerminalPaidState services environment Reference state)) =
      (data.commonCode services).execute environment Reference state := by
  intro table
  let pushed := AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))) state
  have sequenced := Circuit.execute_seq_associateSequenceHistory
    (data.commonPaidTableCode services table.2)
    (data.commonFeedbackScopeCode services table.2) environment Reference
    pushed
  simp only [commonTableFinishFromFeedback,
    data.common_table_terminal_history_relabel_eq_id services History,
    commonTerminalPaidState]
  refine (congrArg (data.commonTableRelease services Reference)
    (Circuit.OperationalEquiv.mapHistory_id _)).trans ?_
  refine (congrArg (data.commonTableRelease services Reference) sequenced.symm).trans ?_
  have executed := Circuit.execute_heq_of_code_eq
    (data.common_table_terminal_code_eq_seq services) environment Reference
    pushed
  refine (congrArg (data.commonTableRelease services Reference) (eq_of_heq executed.symm)).trans ?_
  exact (data.common_execute_eq_terminal_table_release services environment Reference state).symm

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
