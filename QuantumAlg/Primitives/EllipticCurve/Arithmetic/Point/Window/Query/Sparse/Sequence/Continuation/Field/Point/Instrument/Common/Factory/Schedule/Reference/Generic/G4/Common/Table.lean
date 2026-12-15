/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Allocation.Physical

/-! # The actual paid table program before the original feedback scope -/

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

/-- Execute the original paid row builder against the actual lexical table frame. -/
private def commonPaidTableCode : Circuit (Call.Control.model services) tableCtx tableCtx :=
  let table := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row tableAllocation
  table.runtimeCircuit (model := Call.Control.model services)

/-- The original table child executes this exact paid builder before allocating feedback. -/
private lemma common_tableCode_eq_paid_seq :
    data.commonTableCode services tableAllocation =
      (data.commonPaidTableCode services tableAllocation).seq
        (withCellsWithQuantumWires (model := Call.Control.model services) tableCtx
          (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
          (data.commonFeedbackCellsCode services tableAllocation)) :=
  rfl

/-- Push the actual outer state into the table scope and run the paid builder in that scope. -/
private def commonTerminalPaidState
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :
    let table := terminalTableFrame outer capacity highRemaining lowWidth
    State table.1 Reference
      (services.HiddenState × (History × (data.commonPaidTableCode services table.2).Path)) :=
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let pushed := AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))) state
  (data.commonPaidTableCode services table.2).execute environment Reference pushed

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
