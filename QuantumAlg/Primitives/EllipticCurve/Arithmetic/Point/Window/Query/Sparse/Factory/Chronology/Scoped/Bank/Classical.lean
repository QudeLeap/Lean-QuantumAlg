/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Resources.Complete
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.NativeResources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.Classical

/-! # Classical construction and feedback charges inside the actual lexical bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence.BankScopeProgramData

open Execution ClassicalWorkspace EncodedBit ClassicalAlgorithms.Modular
open EncodedBit.WindowLookup.RuntimeTable ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private abbrev bankOperations (services : ClassicalOracleModel) : PathCharge services :=
  fun code path =>
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight (code.resourcePool path)

/-- The actual implementation depends on the field width and the two address slices. -/
def feedbackWork (capacity high low : Nat) : Nat :=
  6 * FixedInsertion.Word.selectedCeiling capacity low high + 2 * (2 * capacity + 5)

/-- Build the table for one physical bank, then issue six measured queries. -/
def bankWork (capacity high low : Nat) : Nat :=
  TableFrame.constructionBudget capacity (high + low + 1) + feedbackWork capacity high low

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)

private lemma feedback_operations_le {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackShapes capacity lowWidth))
    (path : (scopedFeedback data services reflection table feedback).Path) :
    bankOperations services (scopedFeedback data services reflection table feedback) path ≤
      feedbackWork capacity highRemaining lowWidth := by
  let column := bankColumnData data table feedback
  let wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      column.physical.bank.layout.wires :=
    data.same.trans (data.wholeBank.symm.trans (column_bank_wires data table feedback).symm)
  let roles := Sampling.Storage.Frame.ofCells_parityRole feedback.cells feedback.distinct
  exact column.physicalScopedChain_classical_le (services := services) wires roles reflection path

private lemma builder_operations {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width window : Nat}
    (values : TableFrame ctx width (2 ^ window)) (spec : ModulusSpec width)
    (path : (values.runtimeCircuit (model := model)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((values.runtimeCircuit (model := model)).resourcePool path) ≤
        TableFrame.constructionBudget width window :=
  (congrArg (ResourcePool.weightedCount Resource.Event.classicalOperationWeight)
    (values.runtimeCircuit_resourcePool (model := model) spec path)).trans_le
    (values.circuit_classical_weight_le (model := model) spec path)

private lemma table_operations_le (spec : ModulusSpec capacity) {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    PathLimit (bankOperations services) (scopedTable data services reflection table)
      (bankWork capacity highRemaining lowWidth) := by
  intro path
  let values := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table
  let build := values.runtimeCircuit (model := Call.Control.model services)
  let rest := scoped_table_feedback data services reflection table
  have bound := table_feedback_pathBound data services reflection (bankOperations services)
    (fun _ _ _ _ _ _ => rfl) table (feedback_operations_le data services reflection table)
  have cost : bankOperations services build path.1 ≤
      TableFrame.constructionBudget capacity (highRemaining + lowWidth + 1) :=
    builder_operations (model := Call.Control.model services) values spec path.1
  exact (StoredWordInput.classicalWeight_seq build rest path).trans_le
    (Nat.add_le_add cost (bound path.2))

/-- Include the builder and the full scoped chain on every physical path, also on a tail row. -/
lemma bankWithScopedQueries_classical_le (spec : ModulusSpec capacity) :
    let code := data.bankWithScopedQueries services reflection
    ∀ path : code.Path, bankOperations services code path ≤
      bankWork capacity highRemaining lowWidth :=
  pathLimit_of_eq (bankOperations services)
    (bankWithScopedQueries_eq_tableSequence data services reflection)
    (bankTableSequence_pathBound data services reflection (bankOperations services)
      (fun _ _ _ _ _ _ => rfl) _ (table_operations_le data services reflection spec))

end

end Query.Sparse.Sequence.BankScopeProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
