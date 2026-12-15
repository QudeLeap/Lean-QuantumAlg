/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # A fixed physical reflection in the same shared six-query chronology -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private abbrev WindowNative (capacity : Nat) :=
  UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding capacity).width).toQuantum

namespace Query.Sparse.Source.WindowProgramData

/-- Change just the fixed reflection instruction at its original native child position. -/
private def common_chain_with_reflection {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    (services : ClassicalOracleModel) (reflection : WindowNative capacity) :
    Circuit (Call.Control.model services) ctx ctx false :=
  { data.commonChainChildren (services := services) with
    reflect := data.physical.native (services := services) reflection }.circuit

private lemma common_chain_reflection_path {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    (services : ClassicalOracleModel) (reflection : WindowNative capacity) :
    (data.common_chain_with_reflection services reflection).Path =
      (data.commonChainCode (services := services)).Path := rfl

end Query.Sparse.Source.WindowProgramData

namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (reflection : WindowNative capacity)

private def common_feedback_with_reflection {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedbackAllocation : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))) :
    Circuit (Call.Control.model services) feedbackCtx feedbackCtx :=
  .embed (ContextEmbedding.identity feedbackCtx)
    ((bankColumnData data tableAllocation feedbackAllocation).common_chain_with_reflection
      services reflection)

private def common_table_with_reflection {tableCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    Circuit (Call.Control.model services) tableCtx tableCtx :=
  let table := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row tableAllocation
  (table.runtimeCircuit (model := Call.Control.model services)).seq
    (withCellsWithQuantumWires (model := Call.Control.model services) tableCtx
      (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
      (fun cells distinct lift separated same extension =>
        data.common_feedback_with_reflection services reflection tableAllocation
          ⟨cells, distinct, lift, separated, same, extension⟩))

/-- The actual table and feedback allocators enclose the selected fixed native reflection. -/
private def common_bank_with_reflection : Circuit (Call.Control.model services) outer outer :=
  withCellsWithQuantumWires (model := Call.Control.model services) outer
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (fun cells distinct lift separated same extension =>
      data.common_table_with_reflection services reflection
        ⟨cells, distinct, lift, separated, same, extension⟩)

end Query.Sparse.Sequence.BankScopeProgramData

namespace Query.Sparse.Source

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

/-- Use the original reset, scopes, result references and semiclassical inverse in each window. -/
private def chronological_window_with_reflection (services : ClassicalOracleModel)
    (reflection : WindowNative capacity) (index : Sampling.WindowIndex (scalarWidth + 4)) :
    Circuit (Call.Control.model services)
      (chronologicalRetainedContext base capacity scalarWidth empty)
      (chronologicalRetainedContext base capacity scalarWidth empty) :=
  let data := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  let totalBits := scalarWidth + 4
  let windowWithin := chronological_window_within index capacity
  (retainedWindowReset data totalBits index.start windowWithin services).seq
    (((retainWindowBankData data totalBits).common_bank_with_reflection services reflection).seq
      (QuantumFourierTransform.Semiclassical.Window.liftedInverse
        (retainedWindowPorts data totalBits index.start windowWithin)))

end Query.Sparse.Source

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
