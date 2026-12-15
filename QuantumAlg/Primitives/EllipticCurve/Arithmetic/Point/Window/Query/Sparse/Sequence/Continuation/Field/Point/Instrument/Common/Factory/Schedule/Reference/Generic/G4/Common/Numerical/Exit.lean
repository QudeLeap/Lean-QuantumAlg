/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Placement
import all QuantumAlg.Core.Execution.Instrument.Transport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Table

/-! # Release feedback and table cells from the full placed matrix family -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open Sequence

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer Reference (services.HiddenState × History))

private abbrev bankIdentityCode :=
  let column := bankTerminalColumnData bank
  Circuit.embed (allowAllocation := true)
    (ContextEmbedding.identity (kind := (Call.Control.model services).kind) _)
    (column.commonChainCode (services := services))

private lemma bank_feedback_terminal_eq_column :
    let table := terminalTableFrame outer capacity highRemaining lowWidth
    bankIdentityCode bank services = bank.commonFeedbackTerminalCode services table.2 :=
  rfl

private abbrev bankTerminalCode :=
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  bank.commonFeedbackTerminalCode services table.2

private abbrev BankPaidHistory (History : Type) :=
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let paid := (bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    bank.frame bank.row table.2).runtimeCircuit (model := Call.Control.model services)
  History × paid.Path

private def executedBlocks {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (code : Circuit model ctx ctx true)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    CircuitBlocks code Reference History :=
  fun returned => ((code.execute environment Reference state).block returned).matrix

private lemma executed_blocks_transport {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {code target : Circuit model ctx ctx true}
    (same : code = target) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    (expected : CircuitBlocks code Reference History)
    (correct : executedBlocks code environment Reference state = expected) :
    executedBlocks target environment Reference state =
      Instrument.CQ.transportCodeBlocks same Reference expected :=
  Instrument.CQ.execute_blocks_transport_code same environment Reference state expected correct

private def terminalActualBankBlocks :
    CircuitBlocks (bankTerminalCode bank services) Reference (BankPaidHistory bank services
      History) :=
  let source := actualBankSeedHSource bank services environment Reference state
  executedBlocks (bankTerminalCode bank services) source.environment Reference source.state

private def actualIdentityBankBlocks :=
  let source := actualBankSeedHSource bank services environment Reference state
  executedBlocks (bankIdentityCode bank services) source.environment Reference source.state

variable (placed : CircuitBlocks (bankIdentityCode bank services) Reference
  (BankPaidHistory bank services History))

private def terminalActualBankMatrices :
    CircuitBlocks (bankTerminalCode bank services) Reference (BankPaidHistory bank services
      History) :=
  Instrument.CQ.transportCodeBlocks (bank_feedback_terminal_eq_column bank services) Reference
    (History := BankPaidHistory bank services History)
    placed

private def completedBankMatricesFromIdentity :=
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let terminal := terminalActualBankMatrices bank services Reference (History := History) placed
  let feedback := bank.commonPopFeedbackTerminalMatrices services table.2 Reference _ terminal
  bank.commonCompletedBankMatrices services Reference feedback

private def ActualBankFeedbackNumericalCompletion : Prop :=
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let built := bank.commonTerminalPaidState services environment Reference state
  let terminal := terminalActualBankMatrices bank services Reference (History := History) placed
  (fun returned => (((bank.commonFeedbackScopeCode services table.2).execute environment
    Reference built).block returned).matrix) =
      bank.commonPopFeedbackTerminalMatrices services table.2 Reference _ terminal

private lemma actual_bank_transport_numerical_completion
    (identity : actualIdentityBankBlocks bank services environment Reference state = placed) :
    terminalActualBankBlocks bank services environment Reference state =
      terminalActualBankMatrices bank services Reference (History := History) placed := by
  let source := actualBankSeedHSource bank services environment Reference state
  exact executed_blocks_transport (bank_feedback_terminal_eq_column bank services)
    source.environment Reference (History := BankPaidHistory bank services History) source.state
    placed identity

private lemma actual_bank_feedback_numerical_completion
    (identity : actualIdentityBankBlocks bank services environment Reference state = placed) :
    ActualBankFeedbackNumericalCompletion bank services environment Reference state placed := by
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let paid := (bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    bank.frame bank.row table.2).runtimeCircuit (model := Call.Control.model services)
  let built : State table.1 Reference (services.HiddenState × (History × paid.Path)) :=
    bank.commonTerminalPaidState services environment Reference state
  let source := actualBankSeedHSource bank services environment Reference state
  have native := point_common_feedback_scope_of_actual_source bank services table.2 environment
    Reference built source.environment source.state rfl rfl
  have density := actual_bank_transport_numerical_completion bank services environment Reference
    state placed identity
  have carried := congrArg
    (bank.commonPopFeedbackTerminalMatrices services table.2 Reference (History × paid.Path))
    density
  unfold terminalActualBankBlocks executedBlocks at carried
  dsimp (config := { instances := true }) only
    [table, built, source, Call.Control.model, ExecutionModel.kind, CircuitBlocks]
      at native carried
  have complete := by
    with_reducible_and_instances exact native.trans carried
  dsimp (config := { instances := true }) only
    [ActualBankFeedbackNumericalCompletion, paid, BankScopeProgramData.commonPaidTableCode,
      Call.Control.model, ExecutionModel.kind, CircuitBlocks] at complete ⊢
  with_reducible_and_instances exact complete

/-- A full identity-placement law on the paid source determines both actual lexical releases. -/
private lemma actual_bank_execute_of_identity
    (identity : actualIdentityBankBlocks bank services environment Reference state = placed) :
    (fun record => (((bank.commonCode services).execute environment Reference state).block
      record).matrix) =
      completedBankMatricesFromIdentity bank services Reference (History := History) placed := by
  have feedback := actual_bank_feedback_numerical_completion bank services environment
    Reference state placed identity
  exact bank.common_bank_execute_complete services Reference environment state _ feedback

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
