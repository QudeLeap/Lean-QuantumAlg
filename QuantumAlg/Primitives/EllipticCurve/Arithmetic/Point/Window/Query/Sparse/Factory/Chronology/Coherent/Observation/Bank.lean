/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Workspace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Allocation

/-! # Full effects across the same paid bank after its mathematical feed -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel)
  (Reference : Register) {History : Type} [Fintype History]

private lemma feedback_release_pullback
    {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (high + low + 1)))) :
    PullsBack (bank.commonFeedbackRelease services table Reference (History := History)) :=
  terminal_releases_pullback (model := Call.Control.model services) (Transport.id tableCtx) rfl
    Reference (History := History) (Sampling.Storage.shapes (.shared capacity) (2 ^ low))
    (bank.commonFeedbackCellsCode services table)

private lemma table_release_pullback :
    PullsBack (bank.commonTableRelease services Reference (History := History)) :=
  terminal_releases_pullback (model := Call.Control.model services) (Transport.id outer) rfl
    Reference (History := History) (Outer.tableShapes capacity (2 ^ (high + low + 1)))
    (bank.commonTableCellsCode services)

private lemma table_close_pullback :
    PullsBack (bank.commonTableFinishFromFeedback services Reference (History := History)) := by
  let table := terminalTableFrame outer capacity high low
  let First := (bank.commonPaidTableCode services table.2).Path
  let Last := (bank.commonFeedbackScopeCode services table.2).Path
  let relabel (entry : services.HiddenState × (History × (First × Last))) :=
    (entry.1, (entry.2.1, cast (bank.common_table_terminal_path services).symm entry.2.2))
  have release := table_release_pullback bank services Reference (History := History)
  have regroup := grouped_history_pullback (ctx := table.1) (Reference := Reference)
    (Hidden := services.HiddenState) (History := History) (First := First) (Last := Last)
  have actual := pullsBack_history (ctx := table.1) (Reference := Reference) relabel
  intro effects
  obtain ⟨beforeRelease, removed⟩ := release effects
  obtain ⟨beforeCast, recast⟩ := actual beforeRelease
  obtain ⟨pulled, grouped⟩ := regroup beforeCast
  exact ⟨pulled, fun input =>
    (removed (State.mapHistory (State.associateSequenceHistory input) relabel)).trans
      ((recast (State.associateSequenceHistory input)).trans (grouped input))⟩

variable (environment : (Call.Control.model services).Environment)

private lemma finish_bank_pullback :
    PullsBack (finishCommonBank bank services environment Reference (History := History)) := by
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  let column := bankColumnData bank table.2 feedback.2
  let built := (bank.commonPaidTableCode services table.2).Path
  let path := bank.common_feedback_terminal_path services table.2
  let castHistory (record : services.HiddenState ×
      ((History × built) × (column.commonChainCode (services := services)).Path)) :=
    (record.1, (record.2.1, cast path.symm record.2.2))
  have tableBack := table_close_pullback bank services Reference (History := History)
  have feedbackBack := feedback_release_pullback bank services Reference
    (History := History × built) table.2
  have pathBack := pullsBack_history (ctx := feedback.1) (Reference := Reference) castHistory
  have pointBack := complete_point_column_pullback column environment Reference
    (History := History × built)
  intro effects
  obtain ⟨beforeTable, tableLaw⟩ := tableBack effects
  obtain ⟨beforeFeedback, feedbackLaw⟩ := feedbackBack beforeTable
  obtain ⟨beforeCast, castLaw⟩ := pathBack beforeFeedback
  obtain ⟨pulled, pointLaw⟩ := pointBack beforeCast
  refine ⟨pulled, fun input => ?_⟩
  let finished := finishCommonColumn column environment Reference input
  let terminal := finished.mapHistory castHistory
  let returned := bank.commonFeedbackRelease services table.2 Reference terminal
  exact (tableLaw returned).trans ((feedbackLaw terminal).trans
    ((castLaw finished).trans (pointLaw input)))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
