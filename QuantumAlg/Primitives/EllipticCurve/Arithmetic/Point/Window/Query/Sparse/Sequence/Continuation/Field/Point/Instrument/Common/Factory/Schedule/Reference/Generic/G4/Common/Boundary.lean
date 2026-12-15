/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Terminal.State
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Ports
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Remainder
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Feedback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release.Finish

/-! # The actual common allocation scopes around the unique H boundary

The paid builder executes before the feedback allocation. Both original
workspace exits compute their complete state fibers, so the resulting source
run can be consumed directly by the original measured Fourier readout.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel)

/-- Execute the actual paid prefix, one boundary operation and both original lexical exits. -/
def common_boundary_run
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (operator : ∀ {tableCtx feedbackCtx : RuntimeCtx .quantum},
      QuantumAllocationFrame outer outer tableCtx
        (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))) →
      QuantumAllocationFrame tableCtx tableCtx feedbackCtx
        (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)) →
      UnitaryOperator (feedbackCtx.register.prod Reference))
    {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :
    State outer Reference
      (services.HiddenState × (History × (data.commonCode services).Path)) :=
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let built := data.commonTerminalPaidState services environment Reference state
  let feedback := terminalFeedbackFrame table.1 capacity lowWidth
  let current := feedbackTerminalInput capacity lowWidth Reference built
  let terminal := data.commonFeedbackBoundaryRun services table.2 environment Reference
    (operator table.2 feedback.2) current
  let released := data.commonFeedbackRelease services table.2 Reference terminal
  data.commonTableFinishFromFeedback services Reference released

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
