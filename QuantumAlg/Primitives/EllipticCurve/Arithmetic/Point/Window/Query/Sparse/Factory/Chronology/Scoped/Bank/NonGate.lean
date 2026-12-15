/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Resources.Events
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.NativeResources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.NonGate

/-! # All table construction and query events in the lexical bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Window.Query.Sparse.Sequence.BankScopeProgramData

noncomputable section

open Execution ClassicalWorkspace EncodedBit ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open AlgorithmGate (NonGateBound)
open Query.Sparse.Source.WindowProgramData (queryChainPool)

private abbrev bankCount (event : Resource.Event (Call.Control.model .empty)) :
    PathCharge .empty :=
  fun code path => ResourcePool.count event (code.resourcePool path)

def bankQueryPool {capacity : Nat} (spec : ModulusSpec capacity) (low high : Nat) :
    ResourcePool (Call.Control.model .empty) :=
  TableFrame.envelope (Call.Control.model .empty) (high + low + 1) spec +
    queryChainPool capacity low high

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (reflection : WindowReflection capacity)

private lemma feedback_nonGate {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackShapes capacity lowWidth)) :
    NonGateBound (scopedFeedback data .empty reflection table feedback)
      (queryChainPool capacity lowWidth highRemaining) := by
  let column := bankColumnData data table feedback
  let wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      column.physical.bank.layout.wires :=
    data.same.trans (data.wholeBank.symm.trans (column_bank_wires data table feedback).symm)
  let roles := Sampling.Storage.Frame.ofCells_parityRole feedback.cells feedback.distinct
  exact column.physicalScopedChain_nonGate wires roles reflection

private lemma builder_pool {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width window : Nat}
    (values : TableFrame ctx width (2 ^ window)) (spec : ModulusSpec width)
    (path : (values.runtimeCircuit (model := model)).Path) :
    (values.runtimeCircuit (model := model)).resourcePool path ≤
      TableFrame.envelope model window spec :=
  (values.runtimeCircuit_resourcePool (model := model) spec path).trans_le
    (values.circuit_pool_le (model := model) spec path)

private lemma table_nonGate (spec : ModulusSpec capacity) {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    NonGateBound (scopedTable data .empty reflection table)
      (bankQueryPool spec lowWidth highRemaining) := by
  let values := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table
  let build := values.runtimeCircuit (model := Call.Control.model .empty)
  let rest := scoped_table_feedback data .empty reflection table
  change NonGateBound (build.seq rest) (bankQueryPool spec lowWidth highRemaining)
  unfold bankQueryPool
  refine NonGateBound.seq (NonGateBound.of_pool ?_) ?_
  · exact builder_pool (model := Call.Control.model .empty) values spec
  · intro event valid
    exact table_feedback_pathBound data .empty reflection (bankCount event)
      (fun _ _ _ _ _ _ => rfl) table
      (fun feedback => feedback_nonGate data reflection table feedback event valid)

/-- The same table is visible to every query, with the builder charged once. -/
lemma bankWithScopedQueries_nonGate (spec : ModulusSpec capacity) :
    NonGateBound (data.bankWithScopedQueries .empty reflection)
      (bankQueryPool spec lowWidth highRemaining) := by
  intro event valid
  exact pathLimit_of_eq (bankCount event)
    (bankWithScopedQueries_eq_tableSequence data .empty reflection)
    (bankTableSequence_pathBound data .empty reflection (bankCount event)
      (fun _ _ _ _ _ _ => rfl) _
      (fun table => table_nonGate data reflection spec table event valid))

end

end Window.Query.Sparse.Sequence.BankScopeProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
