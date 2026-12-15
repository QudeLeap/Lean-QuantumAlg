/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Quantum.Builder
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Allocation.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.MeasurementCount
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Column.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Pop.Physical

/-! # Physical measurements through both actual scoped bank allocations -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence.BankScopeProgramData

open Execution ClassicalWorkspace EncodedBit ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private abbrev measurement (services : ClassicalOracleModel) :
    Resource.Event (Call.Control.model services) := .measurement (2 : ℕ+)

private abbrev measurements {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (code : Circuit (Call.Control.model services) ctx ctx) (path : code.Path) : Nat :=
  ResourcePool.count (measurement services) (code.resourcePool path)

private lemma withCells_measurements {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (shapes : List CShape) (amount : Nat)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport ctx inner) → cells.TransportSeparated lift →
      ctx.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit (Call.Control.model services) inner inner)
    (count : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport ctx inner)
      (separated : cells.TransportSeparated lift) (same : ctx.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner) (path : (body cells distinct lift separated same
        extension).Path), measurements (body cells distinct lift separated same extension) path =
          amount)
    (path :
      (withCellsWithQuantumWires (model := Call.Control.model services) ctx shapes body).Path) :
    measurements (withCellsWithQuantumWires (model := Call.Control.model services) ctx shapes body)
      path = amount :=
  withCellsWithQuantumWiresFrom_property (model := Call.Control.model services)
    (Transport.id ctx) rfl shapes body
    (fun _ _ code => ∀ selected : code.Path, measurements code selected = amount)
    (fun _ _ _ _ _ _ available => available) count path

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)

private lemma feedback_measurements {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackShapes capacity lowWidth))
    (path : (scopedFeedback data services reflection table feedback).Path) :
    measurements (scopedFeedback data services reflection table feedback) path = 8 * capacity := by
  let column := bankColumnData data table feedback
  let wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      column.physical.bank.layout.wires :=
    data.same.trans (data.wholeBank.symm.trans (column_bank_wires data table feedback).symm)
  let roles := Sampling.Storage.Frame.ofCells_parityRole feedback.cells feedback.distinct
  exact column.physicalScopedChain_measurement_count (services := services)
    wires roles reflection path

private lemma builder_measurements_zero {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} {width window : Nat}
    (values : TableFrame ctx width (2 ^ window)) (spec : ModulusSpec width)
    (path : (values.runtimeCircuit (model := Call.Control.model services)).Path) :
    measurements (values.runtimeCircuit (model := Call.Control.model services)) path = 0 :=
  (congrArg (ResourcePool.count (measurement services))
    (values.runtimeCircuit_resourcePool (model := Call.Control.model services) spec path)).trans
    (Outer.QuantumAccounting.builder_count_zero (measurement services)
      (fun _ different => nomatch different) values spec path)

private lemma measurements_seq_after_zero {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (first rest : Circuit (Call.Control.model services) ctx ctx)
    {amount : Nat} (firstZero : ∀ path, measurements first path = 0)
    (restCount : ∀ path, measurements rest path = amount) :
    ∀ path : (first.seq rest).Path, measurements (first.seq rest) path = amount := by
  intro path
  exact (Circuit.resourcePool_count_seq first rest (measurement services) path).trans
    ((congrArg₂ Nat.add (firstZero path.1) (restCount path.2)).trans (Nat.zero_add _))

private abbrev scoped_table_feedback {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :=
  withCellsWithQuantumWires (model := Call.Control.model services) tableCtx
    (feedbackShapes capacity lowWidth) (fun cells distinct lift separated same extension =>
      scopedFeedback data services reflection table
        ⟨cells, distinct, lift, separated, same, extension⟩)

private lemma table_feedback_measurements {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    ∀ path : (scoped_table_feedback data services reflection table).Path,
      measurements (scoped_table_feedback data services reflection table) path = 8 * capacity :=
  withCells_measurements (services := services) (feedbackShapes capacity lowWidth) (8 * capacity)
    (fun cells distinct lift separated same extension =>
      scopedFeedback data services reflection table
        ⟨cells, distinct, lift, separated, same, extension⟩)
    (fun cells distinct lift separated same extension =>
      feedback_measurements data services reflection table
        ⟨cells, distinct, lift, separated, same, extension⟩)

private lemma table_measurements (spec : ModulusSpec capacity) {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    let code := scopedTable data services reflection table
    ∀ path : code.Path, measurements code path = 8 * capacity :=
  let values := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table
  let build := values.runtimeCircuit (model := Call.Control.model services)
  let rest := scoped_table_feedback data services reflection table
  measurements_seq_after_zero build rest
    (builder_measurements_zero (services := services) values spec)
    (table_feedback_measurements data services reflection table)

/-- The two lexical scopes and the real table builder preserve the physical chain's count. -/
lemma bankWithScopedQueries_measurement_count (spec : ModulusSpec capacity) :
    let code := data.bankWithScopedQueries services reflection
    ∀ path : code.Path, measurements code path = 8 * capacity := by
  intro code path
  exact withCells_measurements (services := services)
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (8 * capacity)
    (fun cells distinct lift separated same extension =>
      scopedTable data services reflection ⟨cells, distinct, lift, separated, same, extension⟩)
    (fun cells distinct lift separated same extension =>
      table_measurements data services reflection spec
        ⟨cells, distinct, lift, separated, same, extension⟩) path

end

end Query.Sparse.Sequence.BankScopeProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
