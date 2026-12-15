/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Feedback.Allocation.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Core.Execution.Instrument.Identity
import all QuantumAlg.Core.Execution.Instrument.Transport
import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks
import all QuantumAlg.Core.Execution.Instrument.Sequence.Transition

/-! # Complete common Point matrices through the original allocator scopes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel)

/-- The same feedback allocator already occurring inside the actual common table body. -/
private def commonFeedbackScopeCode {tableCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    Circuit (Call.Control.model services) tableCtx tableCtx true :=
  withCellsWithQuantumWires (model := Call.Control.model services) tableCtx
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (data.commonFeedbackCellsCode services tableAllocation)

/-- Its actual terminal child uses the original allocator frame without releasing its cells. -/
private def commonFeedbackTerminalCode {tableCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :=
  AllocationSource.terminalCircuit (model := Call.Control.model services)
    (Transport.id tableCtx) rfl
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (data.commonFeedbackCellsCode services tableAllocation)

/-- The actual terminal is exactly the original identity placement of the common child. -/
private lemma common_feedback_terminal_eq_child {tableCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    data.commonFeedbackTerminalCode services tableAllocation =
      data.commonFeedbackCode services tableAllocation
        (Sequence.terminalFeedbackFrame tableCtx capacity lowWidth).2 := rfl

/-- Pop the original feedback cells while retaining every complete child matrix fiber. -/
private def commonPopFeedbackTerminalMatrices {tableCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (Reference : Register) (History : Type) [Fintype History]
    (matrices : CircuitBlocks
      (data.commonFeedbackTerminalCode services tableAllocation) Reference History) :
    CircuitBlocks (data.commonFeedbackScopeCode services tableAllocation) Reference History :=
  AllocationSource.popTerminalCircuitBlocks (model := Call.Control.model services)
    (Transport.id tableCtx) rfl Reference
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (data.commonFeedbackCellsCode services tableAllocation) matrices

/-- Full actual feedback execution is its complete terminal execution followed by lexical pop. -/
private lemma common_feedback_scope_execute_eq_pop_terminal
    {tableCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State tableCtx Reference (services.HiddenState × History)) :
    (fun returned =>
      (((data.commonFeedbackScopeCode services tableAllocation).execute environment Reference
        state).block returned).matrix) =
      data.commonPopFeedbackTerminalMatrices services tableAllocation Reference History
        (fun returned =>
          (((data.commonFeedbackTerminalCode services tableAllocation).execute environment
            Reference
            (AllocationSource.terminalStateFrom (Transport.id tableCtx) rfl Reference
              (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)) state)).block
                returned).matrix) := by
  have actual := FeedbackAllocation.execute_eq_popTerminal services
    (Transport.id tableCtx) rfl
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (data.commonFeedbackCellsCode services tableAllocation) environment Reference state
  dsimp only [commonFeedbackScopeCode, commonFeedbackTerminalCode,
    commonPopFeedbackTerminalMatrices, withCellsWithQuantumWires]
  with_reducible_and_instances exact actual

/-- The original terminal table program is the paid builder followed by this same scope. -/
private lemma common_terminal_eq_actual_table_feedback_seq :
    data.commonTerminalCode services =
      let table := Sequence.terminalTableFrame outer capacity highRemaining lowWidth
      ((bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
        data.frame data.row table.2).runtimeCircuit (model := Call.Control.model services)).seq
          (data.commonFeedbackScopeCode services table.2) := rfl

end Query.Sparse.Sequence.BankScopeProgramData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
