/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Bank.Exit

/-! # The actual completed Point releases exactly its original chosen record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

attribute [local instance] Classical.decEq

private structure RecordedScopeExit {C D : Type} [Fintype C] [Fintype D]
    {R S : Register} (input : ExecutionState C R) where
  layout : R = S
  output : ExecutionState D S
  record : C → D
  decide : DecidableEq D
  actual : output = @ExecutionState.mapClassical C D _ _ S decide
    (castScopeRegister layout input) record

private def pack_recorded_scope_exit {C D : Type} [Fintype C] [Fintype D]
    {R S : Register} {same : R = S} {input : ExecutionState C R} {output : ExecutionState D S}
    {record : C → D} {decide : DecidableEq D}
    (actual : output = @ExecutionState.mapClassical C D _ _ S decide
      (castScopeRegister same input) record) :
    RecordedScopeExit (D := D) (S := S) input where
  layout := same
  output := output
  record := record
  decide := decide
  actual := actual

private def history_scope_from_law {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Original Returned : Type} [Fintype Original] [Fintype Returned]
    (state : State ctx Reference Original) {mapped : State ctx Reference Returned}
    (update : Original → Returned) (actual : mapped = state.mapHistory update) :=
  let record (entry : Store ctx × Original) := (entry.1, update entry.2)
  let exposed : mapped = state.mapClassical record := actual
  PLift.up (scope_mapClassical_without_cast state record exposed)

private def grouped_table_path {Hidden History Paid Feedback Terminal : Type}
    (same : Terminal = (Paid × Feedback))
    (entry : Hidden × (History × (Paid × Feedback))) : Hidden × (History × Terminal) :=
  (entry.1, (entry.2.1, cast same.symm entry.2.2))

private def table_pair_history {Hidden History Paid Feedback : Type}
    (entry : Hidden × ((History × Paid) × Feedback)) :
    Hidden × (History × (Paid × Feedback)) :=
  (entry.1, (entry.2.1.1, (entry.2.1.2, entry.2.2)))

private def grouped_table_state {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Hidden History Paid Feedback Terminal : Type}
    [Fintype Hidden] [Fintype History] [Fintype Paid] [Fintype Feedback] [Fintype Terminal]
    (same : Terminal = (Paid × Feedback))
    (state : State ctx Reference (Hidden × ((History × Paid) × Feedback))) :
    State ctx Reference (Hidden × (History × Terminal)) :=
  (state.mapHistory table_pair_history).mapHistory (grouped_table_path same)

private def grouped_table_record {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Hidden History Paid Feedback Terminal : Type}
    [Fintype Hidden] [Fintype History] [Fintype Paid] [Fintype Feedback] [Fintype Terminal]
    (same : Terminal = (Paid × Feedback))
    (state : State ctx Reference (Hidden × ((History × Paid) × Feedback))) :=
  let reindex := grouped_table_path (Hidden := Hidden) (History := History) same
  let actual := State.mapHistory_comp state table_pair_history reindex
  history_scope_from_law (ctx := ctx) (Reference := Reference)
    state (reindex ∘ table_pair_history) actual

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (Reference : Register)
  {History : Type} [Fintype History]

private def canonical_table_record_exit
    (released :
      let table := terminalTableFrame outer capacity high low
      let Paid := (bank.commonPaidTableCode services table.2).Path
      State table.1 Reference (services.HiddenState × ((History × Paid) ×
        (bank.commonFeedbackScopeCode services table.2).Path))) :=
  let table := terminalTableFrame outer capacity high low
  let path := bank.common_table_terminal_path services
  let argument := grouped_table_state (ctx := table.1) (Reference := Reference) path released
  let expected := bank.commonTableFinishFromFeedback services Reference
    (History := History) released
  let reached : expected = bank.commonTableRelease services Reference argument := rfl
  let recorded := (finish_table_record bank services Reference (History := History) argument).down
  PLift.up (reached.trans recorded)

private def finish_original_bank_record
    (child :
      let table := terminalTableFrame outer capacity high low
      let feedback := terminalFeedbackFrame table.1 capacity low
      let column := bankTerminalColumnData bank
      State feedback.1 Reference (services.HiddenState ×
        ((History × (bank.commonPaidTableCode services table.2).Path) ×
          (column.commonChainCode (services := services)).Path))) :=
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  let Paid := (bank.commonPaidTableCode services table.2).Path
  let column := bankTerminalColumnData bank
  let Chain := (column.commonChainCode (services := services)).Path
  let path := bank.common_feedback_terminal_path services table.2
  let retag (entry : services.HiddenState × ((History × Paid) × Chain)) :=
    (entry.1, (entry.2.1, cast path.symm entry.2.2))
  let terminal := child.mapHistory retag
  let retagLaw : terminal = child.mapHistory retag := rfl
  let start := (history_scope_from_law (ctx := feedback.1) (Reference := Reference)
    child retag retagLaw).down
  let released := bank.commonFeedbackRelease services table.2 Reference terminal
  let matrix := (finish_feedback_record bank services Reference
    (History := History × Paid) terminal).down
  let feedbackEq := (scope_moves_from_laws start matrix).down
  let pairPath := bank.common_table_terminal_path services
  let retyped := (grouped_table_record (ctx := table.1) (Reference := Reference)
    pairPath released).down
  let tableEq := (scope_moves_from_laws feedbackEq retyped).down
  let lastExit := (canonical_table_record_exit bank services Reference released).down
  scope_moves_from_laws tableEq lastExit

private def finish_original_bank_exit
    (child :
      let table := terminalTableFrame outer capacity high low
      let feedback := terminalFeedbackFrame table.1 capacity low
      let column := bankTerminalColumnData bank
      State feedback.1 Reference (services.HiddenState ×
        ((History × (bank.commonPaidTableCode services table.2).Path) ×
          (column.commonChainCode (services := services)).Path))) :=
  let actual := (finish_original_bank_record bank services Reference child).down
  pack_recorded_scope_exit actual

private def finish_bank_exit_output_eq
    (child :
      let table := terminalTableFrame outer capacity high low
      let feedback := terminalFeedbackFrame table.1 capacity low
      let column := bankTerminalColumnData bank
      State feedback.1 Reference (services.HiddenState ×
        ((History × (bank.commonPaidTableCode services table.2).Path) ×
          (column.commonChainCode (services := services)).Path))) :=
  let exit := finish_original_bank_exit bank services Reference child
  let returned := finishBankFromChild bank services Reference child
  PLift.up (show exit.output = returned from rfl)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
