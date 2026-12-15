/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Reflection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.State
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Core.Execution.Instrument.Comparison.Workspace.Frame
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range
import all QuantumAlg.Core.Execution.Instrument.Comparison.History.Embedded

/-! # Retain the complete window output across storage scopes and the actual inverse -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution Execution.ClassicalWorkspace EncodedBit EncodedBit.WindowLookup
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private abbrev SameStore {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (environment : model.Environment) {firstAllocation secondAllocation : Bool}
    (first : Circuit model ctx ctx firstAllocation) (second : Circuit model ctx ctx
      secondAllocation) :=
  Circuit.SameOutcomes environment (left := first) (right := second) (fun _ => ()) (fun _ => ())

attribute [local irreducible] QuantumLayout.wires QubitLayout.canonical

namespace Query.Sparse.Source.WindowProgramData

private lemma scopeComparedToPlacedChain {params : Arithmetic.Sparse.Parameters}
    {capacity high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (current : WindowProgramData params capacity high low ctx bounded)
    (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      current.physical.bank.layout.wires)
    (roles : ∀ index, (current.feedback.parity index).role = .workspace)
    (services : ClassicalOracleModel) (reflection : WindowReflection capacity)
    (environment : (Call.Control.model services).Environment) :
    SameStore environment
      (current.physicalScopedChain wires roles services reflection)
      (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx)
        (current.common_chain_with_reflection services reflection)) := by
  unfold common_chain_with_reflection
  exact Circuit.SameOutcomes.embedRightStore environment
    (current.scopedChain_sameStore wires roles services reflection environment)

end Query.Sparse.Source.WindowProgramData

namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)
  (environment : (Call.Control.model services).Environment)

private lemma feedback_sameStore {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackShapes capacity lowWidth)) :
    SameStore environment (scopedFeedback data services reflection table feedback)
      (data.common_feedback_with_reflection services reflection table feedback) := by
  let current := bankColumnData data table feedback
  let wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      current.physical.bank.layout.wires :=
    data.same.trans (data.wholeBank.symm.trans
      (column_bank_wires data table feedback).symm)
  let roles := Sampling.Storage.Frame.ofCells_parityRole feedback.cells feedback.distinct
  unfold scopedFeedback common_feedback_with_reflection
  exact current.scopeComparedToPlacedChain wires roles services reflection environment

private lemma table_sameStore {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    SameStore environment (scopedTable data services reflection table)
      (data.common_table_with_reflection services reflection table) := by
  let values := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table
  have feedback := withQuantumAllocationFrame_sameStore (model := Call.Control.model services)
    (ctx := tableCtx) environment
    (feedbackShapes capacity lowWidth)
    (scopedFeedback data services reflection table)
    (data.common_feedback_with_reflection services reflection table)
    (feedback_sameStore data services reflection environment table)
  have unchanged := Circuit.SameOutcomes.reflStore environment
    (values.runtimeCircuit (model := Call.Control.model services))
  unfold scopedTable common_table_with_reflection
  exact Circuit.SameOutcomes.seqStore environment unchanged feedback

/-- Release both actual lexical frames and keep the same complete original-banked state. -/
lemma bankWithScopedQueries_sameStore :
    SameStore environment (data.bankWithScopedQueries services reflection)
      (data.common_bank_with_reflection services reflection) := by
  unfold bankWithScopedQueries common_bank_with_reflection
  exact withQuantumAllocationFrame_sameStore (model := Call.Control.model services) (ctx := outer)
    environment
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (scopedTable data services reflection)
    (data.common_table_with_reflection services reflection)
    (table_sameStore data services reflection environment)

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
