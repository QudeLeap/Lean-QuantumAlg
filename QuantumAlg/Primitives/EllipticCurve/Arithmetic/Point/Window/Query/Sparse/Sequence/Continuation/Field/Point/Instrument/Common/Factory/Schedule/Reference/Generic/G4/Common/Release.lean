/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Terminal.State

/-! # Release of the actual outer table cells -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel)

/-- Pop exactly the paid table cells from the full terminal program output. -/
private def commonTableRelease (Reference : Register) {History : Type} [Fintype History]
    (state : State (terminalTableFrame outer capacity highRemaining lowWidth).1 Reference
      (services.HiddenState × (History × (data.commonTerminalCode services).Path))) :
    State outer Reference (services.HiddenState × (History × (data.commonCode services).Path)) :=
  AllocationSource.popTerminalCircuitState (model := Call.Control.model services)
    (Transport.id outer) rfl Reference
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (data.commonTableCellsCode services) state

/-- The original complete execution is exactly the terminal run and physical table release. -/
private lemma common_execute_eq_terminal_table_release
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :
    (data.commonCode services).execute environment Reference state =
      data.commonTableRelease services Reference
        ((data.commonTerminalCode services).execute environment Reference
          (AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
            (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))) state)) :=
  AllocationSource.execute_eq_popTerminalState (model := Call.Control.model services)
    (Transport.id outer) rfl
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (data.commonTableCellsCode services) environment Reference state

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
