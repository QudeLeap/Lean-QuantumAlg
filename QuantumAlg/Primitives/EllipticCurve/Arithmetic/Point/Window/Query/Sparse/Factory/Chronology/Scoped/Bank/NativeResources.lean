/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Quantum.Builder
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Quantum.Time
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Allocation.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.NativeResources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Column.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Pop.Physical

/-! # Native accounting through the scoped bank's actual table and feedback allocations -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence.BankScopeProgramData

open Execution ClassicalWorkspace EncodedBit ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private abbrev PathCharge (services : ClassicalOracleModel) :=
  ∀ {ctx : RuntimeCtx .quantum},
    (code : Circuit (Call.Control.model services) ctx ctx) → code.Path → Nat

private abbrev WorkspaceCharge {services : ClassicalOracleModel} (charge : PathCharge services) :=
  ∀ (inner : RuntimeCtx .quantum) (key : StorageKey) (shape : CShape)
    (fresh : key ∉ inner.keys)
    (code : Circuit (Call.Control.model services) (inner.addWorkspace key shape fresh)
      (inner.addWorkspace key shape fresh)) (path : code.Path),
    charge (Circuit.workspace (model := Call.Control.model services) inner key shape fresh code)
      path = charge code path

private abbrev SerialCharge {services : ClassicalOracleModel} (charge : PathCharge services) :=
  ∀ {ctx : RuntimeCtx .quantum} (left right : Circuit (Call.Control.model services) ctx ctx)
    (path : (left.seq right).Path),
    charge (left.seq right) path = charge left path.1 + charge right path.2

private lemma withCells_pathBound {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (charge : PathCharge services) (workspace : WorkspaceCharge charge)
    (shapes : List CShape) (limit : Nat)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport ctx inner) → cells.TransportSeparated lift →
      ctx.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit (Call.Control.model services) inner inner)
    (bodyBound : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport ctx inner)
      (separated : cells.TransportSeparated lift) (same : ctx.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner) (path : (body cells distinct lift separated same
        extension).Path), charge (body cells distinct lift separated same extension) path ≤ limit)
    (path :
      (withCellsWithQuantumWires (model := Call.Control.model services) ctx shapes body).Path) :
    charge (withCellsWithQuantumWires (model := Call.Control.model services) ctx shapes body)
      path ≤ limit :=
  withCellsWithQuantumWiresFrom_property (model := Call.Control.model services)
    (Transport.id ctx) rfl shapes body
    (fun _ _ code => ∀ selected : code.Path, charge code selected ≤ limit)
    (fun _ _ key shape fresh code bounded selected =>
      (workspace _ key shape fresh code selected).trans_le (bounded selected))
    bodyBound path

private lemma seq_pathBound_after_zero {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum}
    (charge : PathCharge services) (serial : SerialCharge charge)
    (first rest : Circuit (Call.Control.model services) ctx ctx)
    {limit : Nat} (firstZero : ∀ path, charge first path = 0)
    (restBound : ∀ path, charge rest path ≤ limit) :
    ∀ path : (first.seq rest).Path, charge (first.seq rest) path ≤ limit := by
  intro path
  exact (serial first rest path).trans_le
    ((Nat.add_le_add (firstZero path.1).le (restBound path.2)).trans_eq (Nat.zero_add limit))

private abbrev scopedGateCount {services : ClassicalOracleModel} (focus : AlgorithmGate.Coordinate)
    {ctx : RuntimeCtx .quantum} (code : Circuit (Call.Control.model services) ctx ctx)
    (path : code.Path) : Nat :=
  ResourcePool.count (model := Call.Control.model services) (.gate focus) (code.resourcePool path)

private abbrev scopedQuantumTime {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (code : Circuit (Call.Control.model services) ctx ctx)
    (path : code.Path) : Nat :=
  code.quantumTime path

private lemma builder_count_zero {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} {width window : Nat}
    (spec : ModulusSpec width) (values : TableFrame ctx width (2 ^ window))
    (focus : Resource.Event (Call.Control.model services))
    (outside : ∀ coordinate, focus ≠ .classicalOperation coordinate)
    (path : (values.runtimeCircuit (model := Call.Control.model services)).Path) :
    ResourcePool.count focus
      ((values.runtimeCircuit (model := Call.Control.model services)).resourcePool path) = 0 :=
  (congrArg (ResourcePool.count focus)
    (values.runtimeCircuit_resourcePool (model := Call.Control.model services) spec path)).trans
    (Outer.QuantumAccounting.builder_count_zero focus outside values spec path)

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)

private abbrev scoped_table_feedback {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :=
  withCellsWithQuantumWires (model := Call.Control.model services) tableCtx
    (feedbackShapes capacity lowWidth) (fun cells distinct lift separated same extension =>
      scopedFeedback data services reflection table
        ⟨cells, distinct, lift, separated, same, extension⟩)

private lemma table_feedback_pathBound (charge : PathCharge services)
    (workspace : WorkspaceCharge charge) {limit : Nat} {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedbackBound : ∀ {feedbackCtx : RuntimeCtx .quantum}
      (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
        (feedbackShapes capacity lowWidth))
      (path : (scopedFeedback data services reflection table feedback).Path),
      charge (scopedFeedback data services reflection table feedback) path ≤ limit) :
    let code := scoped_table_feedback data services reflection table
    ∀ path : code.Path, charge code path ≤ limit := by
  intro code path
  exact withCells_pathBound charge workspace (feedbackShapes capacity lowWidth) limit
    (fun cells distinct lift separated same extension =>
      scopedFeedback data services reflection table ⟨cells, distinct, lift, separated, same,
        extension⟩)
    (fun cells distinct lift separated same extension =>
      feedbackBound ⟨cells, distinct, lift, separated, same, extension⟩) path

private lemma table_pathBound (charge : PathCharge services)
    (workspace : WorkspaceCharge charge) (serial : SerialCharge charge) {limit : Nat}
    (builderZero : ∀ {ctx : RuntimeCtx .quantum} {window : Nat}
      (values : TableFrame ctx capacity (2 ^ window)) path,
      charge (values.runtimeCircuit (model := Call.Control.model services)) path = 0)
    (feedbackBound : ∀ {tableCtx feedbackCtx : RuntimeCtx .quantum}
      (table : QuantumAllocationFrame outer outer tableCtx
        (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
      (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
        (feedbackShapes capacity lowWidth))
      (path : (scopedFeedback data services reflection table feedback).Path),
      charge (scopedFeedback data services reflection table feedback) path ≤ limit)
    {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    let code := scopedTable data services reflection table
    ∀ path : code.Path, charge code path ≤ limit := by
  intro code path
  let values := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table
  let build := values.runtimeCircuit (model := Call.Control.model services)
  let rest := scoped_table_feedback data services reflection table
  have zero := builderZero values
  have bounded := table_feedback_pathBound data services reflection charge workspace table
    (feedbackBound table)
  change charge (build.seq rest) path ≤ limit
  exact seq_pathBound_after_zero charge serial build rest zero bounded path

private def PathLimit {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (charge : PathCharge services) (code : Circuit (Call.Control.model services) ctx ctx)
    (limit : Nat) : Prop :=
  ∀ path, charge code path ≤ limit

private lemma pathLimit_of_eq {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (charge : PathCharge services)
    {actual accounted : Circuit (Call.Control.model services) ctx ctx}
    {limit : Nat} (same : actual = accounted) (bound : PathLimit charge accounted limit) :
    PathLimit charge actual limit :=
  same.symm ▸ bound

private def bankTableSequence : Circuit (Call.Control.model services) outer outer :=
  withCellsWithQuantumWires (model := Call.Control.model services) outer
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (fun cells distinct lift separated same extension =>
      scopedTable data services reflection ⟨cells, distinct, lift, separated, same, extension⟩)

private lemma bankWithScopedQueries_eq_tableSequence :
    data.bankWithScopedQueries services reflection = bankTableSequence data services reflection :=
  rfl

private lemma bankTableSequence_pathBound (charge : PathCharge services)
    (workspace : WorkspaceCharge charge) (limit : Nat)
    (tableBound : ∀ {tableCtx : RuntimeCtx .quantum}
      (table : QuantumAllocationFrame outer outer tableCtx
        (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))),
      PathLimit charge (scopedTable data services reflection table) limit) :
    PathLimit charge (bankTableSequence data services reflection) limit := by
  intro path
  exact withCells_pathBound charge workspace
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))) limit
    (fun cells distinct lift separated same extension =>
      scopedTable data services reflection ⟨cells, distinct, lift, separated, same, extension⟩)
    (fun cells distinct lift separated same extension =>
      tableBound ⟨cells, distinct, lift, separated, same, extension⟩) path

private lemma bank_pathBound (charge : PathCharge services)
    (workspace : WorkspaceCharge charge) (serial : SerialCharge charge) {limit : Nat}
    (builderZero : ∀ {ctx : RuntimeCtx .quantum} {window : Nat}
      (values : TableFrame ctx capacity (2 ^ window)) path,
      charge (values.runtimeCircuit (model := Call.Control.model services)) path = 0)
    (feedbackBound : ∀ {tableCtx feedbackCtx : RuntimeCtx .quantum}
      (table : QuantumAllocationFrame outer outer tableCtx
        (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
      (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
        (feedbackShapes capacity lowWidth))
      (path : (scopedFeedback data services reflection table feedback).Path),
      charge (scopedFeedback data services reflection table feedback) path ≤ limit) :
    PathLimit charge (data.bankWithScopedQueries services reflection) limit := by
  have tableBound {tableCtx : RuntimeCtx .quantum}
      (table : QuantumAllocationFrame outer outer tableCtx
        (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
      PathLimit charge (scopedTable data services reflection table) limit :=
    table_pathBound data services reflection charge workspace serial builderZero feedbackBound table
  exact pathLimit_of_eq charge (bankWithScopedQueries_eq_tableSequence data services reflection)
    (bankTableSequence_pathBound data services reflection charge workspace limit tableBound)

private lemma feedback_gateCount_le (focus : AlgorithmGate.Coordinate)
    {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackShapes capacity lowWidth))
    (path : (scopedFeedback data services reflection table feedback).Path) :
    scopedGateCount focus (scopedFeedback data services reflection table feedback) path ≤
      (bankColumnData data table feedback).physicalScopedChainGateLimit services reflection
        focus := by
  let column := bankColumnData data table feedback
  let wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      column.physical.bank.layout.wires :=
    data.same.trans (data.wholeBank.symm.trans (column_bank_wires data table feedback).symm)
  let roles := Sampling.Storage.Frame.ofCells_parityRole feedback.cells feedback.distinct
  exact column.physicalScopedChain_gateCount_le wires roles services reflection focus path

private lemma feedback_quantumTime_le {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackShapes capacity lowWidth))
    (path : (scopedFeedback data services reflection table feedback).Path) :
    (scopedFeedback data services reflection table feedback).quantumTime path ≤
      (bankColumnData data table feedback).physicalScopedChainTimeLimit reflection := by
  let column := bankColumnData data table feedback
  let wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      column.physical.bank.layout.wires :=
    data.same.trans (data.wholeBank.symm.trans (column_bank_wires data table feedback).symm)
  let roles := Sampling.Storage.Frame.ofCells_parityRole feedback.cells feedback.distinct
  exact column.physicalScopedChain_quantumTime_le wires roles services reflection path

/-- A uniform scalar chain ceiling bounds the same actual scoped bank's gate coordinate. -/
lemma bankWithScopedQueries_gateCount_le (spec : ModulusSpec capacity)
    (focus : AlgorithmGate.Coordinate) {limit : Nat}
    (bound : ∀ {tableCtx feedbackCtx : RuntimeCtx .quantum}
      (table : QuantumAllocationFrame outer outer tableCtx
        (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
      (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
        (feedbackShapes capacity lowWidth)),
      (bankColumnData data table feedback).physicalScopedChainGateLimit services reflection
        focus ≤ limit) :
    let code := data.bankWithScopedQueries services reflection
    ∀ path : code.Path, scopedGateCount focus code path ≤ limit :=
  bank_pathBound data services reflection (scopedGateCount (services := services) focus)
    (fun _ _ _ _ _ _ => rfl)
    (fun first rest path => Circuit.resourcePool_count_seq first rest (.gate focus) path)
    (fun values => builder_count_zero spec values (.gate focus) (fun _ impossible =>
      nomatch impossible))
    (fun table feedback path =>
      (feedback_gateCount_le data services reflection focus table feedback path).trans
        (bound table feedback))

/-- The paid classical table and lexical scopes keep the chain's uniform time ceiling. -/
lemma bankWithScopedQueries_quantumTime_le (spec : ModulusSpec capacity) {limit : Nat}
    (bound : ∀ {tableCtx feedbackCtx : RuntimeCtx .quantum}
      (table : QuantumAllocationFrame outer outer tableCtx
        (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
      (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
        (feedbackShapes capacity lowWidth)),
      (bankColumnData data table feedback).physicalScopedChainTimeLimit reflection ≤ limit) :
    let code := data.bankWithScopedQueries services reflection
    ∀ path : code.Path, code.quantumTime path ≤ limit :=
  bank_pathBound data services reflection (scopedQuantumTime (services := services))
    (fun _ _ _ _ _ _ => rfl)
    (fun first rest path => Circuit.quantumTime_seq first rest path.1 path.2)
    (fun values => Outer.QuantumAccounting.quantumTime_zero (values.runtimeCircuit
      (model := Call.Control.model services)) (builder_count_zero spec values))
    (fun table feedback path =>
      (feedback_quantumTime_le data services reflection table feedback path).trans
        (bound table feedback))

end

end Query.Sparse.Sequence.BankScopeProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
