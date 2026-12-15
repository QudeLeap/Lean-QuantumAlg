/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Tables
import all QuantumAlg.Core.Base.Accounting.Context.Bank
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Frame
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Allocation.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Column.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Pop.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage

/-! # The original lexical scopes for the physical sparse chain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution EncodedBit EncodedBit.WindowLookup ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private abbrev WindowReflection (capacity : Nat) :=
  UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical
    (encoding capacity).width).toQuantum

namespace Sampling.Storage.Frame

private lemma castWrite_role {kind : ProblemKind} {ctx : RuntimeCtx kind} {before after : CShape}
    (same : before = after) (reference : CWriteRef ctx before) :
    (castWrite same reference).role = reference.role := by
  cases same
  rfl

private lemma ofCells_parityRole {ctx : RuntimeCtx .quantum} {capacity parityCount : Nat}
    (cells : Cells ctx (shapes (.shared capacity) parityCount)) (distinct : cells.Distinct)
    (index : Fin parityCount) :
    ((ofCells (.shared capacity) cells distinct).parity index).role = .workspace := by
  change (parityOfCells (.shared capacity) cells index).role = .workspace
  unfold parityOfCells
  rw [castWrite_role]
  exact workspaceCells_refAt_role _ _ _

end Sampling.Storage.Frame

namespace Query.Sparse.Sequence.BankScopeProgramData

private abbrev feedbackShapes (capacity lowWidth : Nat) :=
  Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)

private lemma column_bank_wires {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer tableCtx inner : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx inner (feedbackShapes capacity lowWidth)) :
    (bankColumnData data table feedback).physical.bank.layout.wires = data.bank.layout.wires := by
  simp only [bankColumnData, bankColumnPair, feedbackAllocationData, feedbackData, feedbackPhysical,
    bankParameters, OwnedBank.underPrefix, OwnedBank.underEntries]

end Query.Sparse.Sequence.BankScopeProgramData

namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)

private def scopedFeedback {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackShapes capacity lowWidth)) :
    Circuit (Call.Control.model services) feedbackCtx feedbackCtx :=
  let current := bankColumnData data table feedback
  let wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      current.physical.bank.layout.wires :=
    data.same.trans (data.wholeBank.symm.trans (column_bank_wires data table feedback).symm)
  current.physicalScopedChain wires (Sampling.Storage.Frame.ofCells_parityRole feedback.cells
    feedback.distinct)
    services reflection

private def scopedTable {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    Circuit (Call.Control.model services) tableCtx tableCtx :=
  let values := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table
  (values.runtimeCircuit (model := Call.Control.model services)).seq
    (withCellsWithQuantumWires (model := Call.Control.model services) tableCtx
      (feedbackShapes capacity lowWidth)
      (fun cells distinct lift separated same extension => scopedFeedback data services reflection
        table
        ⟨cells, distinct, lift, separated, same, extension⟩))

/-- The original two lexical scopes contain the changed physical table queries. -/
def bankWithScopedQueries : Circuit (Call.Control.model services) outer outer :=
  withCellsWithQuantumWires (model := Call.Control.model services) outer
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (fun cells distinct lift separated same extension =>
      scopedTable data services reflection ⟨cells, distinct, lift, separated, same, extension⟩)

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
