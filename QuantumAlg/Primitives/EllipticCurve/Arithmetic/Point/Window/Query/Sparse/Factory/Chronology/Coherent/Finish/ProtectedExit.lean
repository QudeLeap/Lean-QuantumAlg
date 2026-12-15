/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Bank.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Workspace.Read

/-! # The actual same-record exits preserve a borrowed cell through both physical scopes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (Reference : Register)
  {History : Type} [Fintype History]

private def retag_feedback_history {Hidden Before First Terminal : Type}
    (same : Before = Terminal) (entry : Hidden × (First × Before)) :
    Hidden × (First × Terminal) :=
  (entry.1, (entry.2.1, cast same entry.2.2))

private def join_released_table_path {Hidden History Paid Feedback Terminal : Type}
    (same : Terminal = (Paid × Feedback))
    (classified : Hidden × ((History × Paid) × Feedback)) :
    Hidden × (History × Terminal) :=
  grouped_table_path same (table_pair_history classified)

private def scoped_exit_read {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {History : Type} (shapes : List CShape)
    (body : TerminalScopeBody (outer := ctx) (ctx := ctx) (model := model) shapes)
    (entry : Store (terminalFrameFrom (Transport.id ctx) rfl shapes).1 ×
      (model.HiddenState × (History ×
        (terminalCircuit (Transport.id ctx) rfl shapes body).Path))) {shape : CShape}
    (read : CInputRef ctx shape) :=
  let pop := terminalScopePopRecord (model := model) (Transport.id ctx) rfl shapes body
  let move := terminal_scope_pop_read (model := model) (Transport.id ctx) rfl read
    shapes body entry
  let same := congrArg (Store.read (pop entry).1) (Transport.liftInput_id read)
  PLift.up (same.symm.trans move)

private def scoped_exit_with_read {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {History : Type} (shapes : List CShape)
    (body : TerminalScopeBody (outer := ctx) (ctx := ctx) (model := model) shapes) :=
  let pop := terminalScopePopRecord (model := model) (Transport.id ctx) rfl
    (History := History) shapes body
  fun oldStore oldHistory =>
    let entry := (oldStore, oldHistory)
    (pop entry, fun {shape : CShape} (read : CInputRef ctx shape) =>
      scoped_exit_read shapes body entry read)

private abbrev BankExitHistory :=
  let table := terminalTableFrame outer capacity high low
  let column := bankTerminalColumnData bank
  services.HiddenState × ((History × (bank.commonPaidTableCode services table.2).Path) ×
    (column.commonChainCode (services := services)).Path)

private abbrev BankExitChildContext :=
  let table := terminalTableFrame outer capacity high low
  (terminalFeedbackFrame table.1 capacity low).1

private def original_bank_pop_steps
    (entry : Store (BankExitChildContext (outer := outer) (capacity := capacity)
      (high := high) (low := low)) × BankExitHistory bank services (History := History)) :=
  let table := terminalTableFrame outer capacity high low
  let Paid := (bank.commonPaidTableCode services table.2).Path
  let Chain := ((bankTerminalColumnData bank).commonChainCode (services := services)).Path
  let First := History × Paid
  let Terminal := (bank.commonFeedbackTerminalCode services table.2).Path
  let model := Call.Control.model services
  let firstPath : Terminal = Chain := bank.common_feedback_terminal_path services table.2
  let lastPath := bank.common_table_terminal_path services
  let first := Sampling.Storage.shapes (.shared capacity) (2 ^ low)
  let last := Outer.tableShapes capacity (2 ^ (high + low + 1))
  let popFirst := scoped_exit_with_read (model := model) (ctx := table.1) (History := First)
    first (bank.commonFeedbackCellsCode services table.2)
  let popLast := scoped_exit_with_read (model := model) (ctx := outer) (History := History)
    last (bank.commonTableCellsCode services)
  let grouped := retag_feedback_history firstPath.symm entry.2
  let afterFirst := popFirst entry.1 grouped
  let paired := join_released_table_path lastPath afterFirst.1.2
  let afterLast := popLast afterFirst.1.1 paired
  (afterFirst, afterLast)

private def original_bank_pop_agrees
    (child : State (BankExitChildContext (outer := outer) (capacity := capacity)
      (high := high) (low := low)) Reference (BankExitHistory bank services (History := History)))
    (entry : Store (BankExitChildContext (outer := outer) (capacity := capacity)
      (high := high) (low := low)) × BankExitHistory bank services (History := History)) :=
  let actual := finish_original_bank_exit bank services Reference child
  let exits := original_bank_pop_steps bank services entry
  PLift.up (show (actual.record entry).1 = exits.2.1.1 from rfl)

private def original_bank_exit_keeps_read
    (child : State (BankExitChildContext (outer := outer) (capacity := capacity)
      (high := high) (low := low)) Reference (BankExitHistory bank services (History := History)))
    {shape : CShape} (read : CInputRef outer shape)
    (entry : Store (BankExitChildContext (outer := outer) (capacity := capacity)
      (high := high) (low := low)) × BankExitHistory bank services (History := History)) :=
  let table := terminalTableFrame outer capacity high low
  let exits := original_bank_pop_steps bank services entry
  let readTable := table.2.transport.liftInput read
  let exactStore := (original_bank_pop_agrees bank services Reference child entry).down
  let exactRead := congrArg (fun store : Store outer => store.read read) exactStore
  PLift.up (exactRead.trans ((exits.2.2 read).down.trans (exits.1.2 readTable).down))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
