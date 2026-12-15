/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Allocation

/-! # Complete common bank matrices from its real paid table and feedback execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel)
  (Reference : Register) {History : Type} [Fintype History]

/-- Preserve every paid-table path, then release the original outer table cells. -/
private def commonCompletedBankMatrices
    (feedback :
      let table := terminalTableFrame outer capacity highRemaining lowWidth
      let tableCode := (bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
        data.frame data.row table.2).runtimeCircuit (model := Call.Control.model services)
      CircuitBlocks (data.commonFeedbackScopeCode services table.2) Reference
        (History × tableCode.Path)) :
    CircuitBlocks (data.commonCode services) Reference History :=
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let tableCode := (bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table.2).runtimeCircuit (model := Call.Control.model services)
  let combined := Instrument.sequenceBlocks tableCode
    (data.commonFeedbackScopeCode services table.2) Reference feedback
  let terminal := Instrument.CQ.transportCodeBlocks
    (data.common_terminal_eq_actual_table_feedback_seq services).symm Reference combined
  data.commonPopTerminalMatrices services Reference History terminal

/-- The actual paid-table intermediate state and complete feedback law determine this bank. -/
private lemma common_bank_execute_complete
    (environment : (Call.Control.model services).Environment)
    (state : State outer Reference (services.HiddenState × History)) :
    let table := terminalTableFrame outer capacity highRemaining lowWidth
    let tableCode := (bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
      data.frame data.row table.2).runtimeCircuit (model := Call.Control.model services)
    let initial := AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))) state
    let built := tableCode.execute environment Reference initial
    ∀ (feedback : CircuitBlocks (data.commonFeedbackScopeCode services table.2) Reference
      (History × tableCode.Path)),
      (fun returned =>
        (((data.commonFeedbackScopeCode services table.2).execute environment Reference
          built).block returned).matrix) = feedback →
      (fun returned =>
        (((data.commonCode services).execute environment Reference state).block returned).matrix) =
        data.commonCompletedBankMatrices services Reference feedback := by
  intro table tableCode initial built feedback completed
  have combined := Instrument.sequenceBlocks_actual tableCode
    (data.commonFeedbackScopeCode services table.2) environment Reference initial built rfl
    feedback completed
  have terminal := Instrument.CQ.execute_blocks_transport_code
    (data.common_terminal_eq_actual_table_feedback_seq services).symm environment Reference initial
    _ combined
  have actual := data.common_execute_eq_popTerminal services environment Reference state
  have complete := actual.trans
    (congrArg (data.commonPopTerminalMatrices services Reference History) terminal)
  simpa only [commonCompletedBankMatrices] using complete

end Query.Sparse.Sequence.BankScopeProgramData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
