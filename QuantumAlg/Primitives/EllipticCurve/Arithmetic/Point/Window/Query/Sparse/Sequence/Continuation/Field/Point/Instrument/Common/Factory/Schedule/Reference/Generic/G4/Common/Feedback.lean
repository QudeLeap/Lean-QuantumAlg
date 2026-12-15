/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Terminal.State
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Execution

/-! # The actual feedback terminal and lexical release -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence

/-- Push the actual paid state into the original feedback cells, preserving the whole input. -/
private def feedbackTerminalInput {tableCtx : RuntimeCtx .quantum}
    (capacity lowWidth : Nat) (Reference : Register)
    {Record : Type} [Fintype Record] (state : State tableCtx Reference Record) :
    State (terminalFeedbackFrame tableCtx capacity lowWidth).1 Reference Record :=
  AllocationSource.terminalStateFrom (Transport.id tableCtx) rfl Reference
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)) state

end Query.Sparse.Sequence

namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat}
  {outer tableCtx : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel)
  (tableAllocation : QuantumAllocationFrame outer outer tableCtx
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))

/-- The original feedback allocator and its complete common point child. -/
private def commonFeedbackScopeCode : Circuit (Call.Control.model services) tableCtx tableCtx :=
  withCellsWithQuantumWires (model := Call.Control.model services) tableCtx
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (data.commonFeedbackCellsCode services tableAllocation)

/-- The exact child selected by that feedback allocator at its terminal frame. -/
private def commonFeedbackTerminalCode :
    Circuit (Call.Control.model services)
      (terminalFeedbackFrame tableCtx capacity lowWidth).1
      (terminalFeedbackFrame tableCtx capacity lowWidth).1 :=
  AllocationSource.terminalCircuit (model := Call.Control.model services)
    (Transport.id tableCtx) rfl (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (data.commonFeedbackCellsCode services tableAllocation)

/-- Release precisely those feedback cells while retaining every original output path. -/
private def commonFeedbackRelease (Reference : Register) {History : Type} [Fintype History]
    (state : State (terminalFeedbackFrame tableCtx capacity lowWidth).1 Reference
      (services.HiddenState ×
        (History × (data.commonFeedbackTerminalCode services tableAllocation).Path))) :
    State tableCtx Reference
      (services.HiddenState ×
        (History × (data.commonFeedbackScopeCode services tableAllocation).Path)) :=
  AllocationSource.popTerminalCircuitState (model := Call.Control.model services)
    (Transport.id tableCtx) rfl Reference
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (data.commonFeedbackCellsCode services tableAllocation) state

/-- Terminal execution and the exact feedback release implement the original allocator. -/
private lemma common_feedback_scope_execute_terminal
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State tableCtx Reference (services.HiddenState × History)) :
    (data.commonFeedbackScopeCode services tableAllocation).execute environment Reference state =
      data.commonFeedbackRelease services tableAllocation Reference
        ((data.commonFeedbackTerminalCode services tableAllocation).execute environment Reference
          (feedbackTerminalInput capacity lowWidth Reference state)) :=
  AllocationSource.execute_eq_popTerminalState (model := Call.Control.model services)
    (Transport.id tableCtx) rfl
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (data.commonFeedbackCellsCode services tableAllocation) environment Reference state

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
