/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.ComposeRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Allocation

/-! # Both actual lexical releases preserve one complete record of the finished point bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (Reference : Register)
  {History : Type} [Fintype History]

private def finish_feedback_record
    (state :
      State (terminalFeedbackFrame (terminalTableFrame outer capacity high low).1 capacity low).1
        Reference (services.HiddenState × (History ×
          (bank.commonFeedbackTerminalCode services
            (terminalTableFrame outer capacity high low).2).Path))) :=
  let table := terminalTableFrame outer capacity high low
  let proof := pop_terminal_scope_record (model := Call.Control.model services)
    (Transport.id table.1) rfl Reference (Sampling.Storage.shapes (.shared capacity) (2 ^ low))
    (bank.commonFeedbackCellsCode services table.2) (History := History) state
  PLift.up proof

private def finish_table_record
    (state : State (terminalTableFrame outer capacity high low).1 Reference
      (services.HiddenState × (History × (bank.commonTerminalCode services).Path))) :=
  let proof := pop_terminal_scope_record (model := Call.Control.model services)
    (Transport.id outer) rfl Reference (Outer.tableShapes capacity (2 ^ (high + low + 1)))
    (bank.commonTableCellsCode services) (History := History) state
  PLift.up proof

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
