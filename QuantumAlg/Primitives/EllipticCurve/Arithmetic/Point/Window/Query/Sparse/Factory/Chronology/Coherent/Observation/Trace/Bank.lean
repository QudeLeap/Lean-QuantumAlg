/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Trace

/-! # Actual row building, table and feedback scopes, reset and inverse trace out one factor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence Sampling
open ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)

private abbrev FeedbackTraceTableFrame (tableCtx : RuntimeCtx .quantum) :=
  QuantumAllocationFrame outer outer tableCtx
    (Outer.tableShapes capacity (2 ^ (high + low + 1)))

private abbrev feedbackTraceShapes (capacity low : Nat) : List CShape :=
  Sampling.Storage.shapes (.shared capacity) (2 ^ low)

private lemma feedback_cells_reference_trace {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : FeedbackTraceTableFrame (outer := outer) (capacity := capacity)
      (high := high) (low := low) tableCtx)
    (cells : Cells feedbackCtx (feedbackTraceShapes capacity low))
    (distinct : cells.Distinct) (lift : Transport tableCtx feedbackCtx)
    (separated : cells.TransportSeparated lift)
    (same : tableCtx.quantumWires = feedbackCtx.quantumWires)
    (extension : WorkspacePrefix tableCtx feedbackCtx) :
    WindowReferenceTrace environment
      (bank.commonFeedbackCellsCode services table cells distinct lift separated
        same extension) := by
  let feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackTraceShapes capacity low) :=
    ⟨cells, distinct, lift, separated, same, extension⟩
  let column := bankColumnData bank table feedback
  let code := column.commonChainCode (services := services)
  exact strict_window_reference_trace environment code

private lemma feedback_scope_reference_trace {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (high + low + 1)))) :
    WindowReferenceTrace environment
      (withCellsWithQuantumWires (model := Call.Control.model services) tableCtx
        (Sampling.Storage.shapes (.shared capacity) (2 ^ low))
        (bank.commonFeedbackCellsCode services table)) := by
  let shapes := feedbackTraceShapes capacity low
  let feedback := fun {inner : RuntimeCtx .quantum} =>
    bank.commonFeedbackCellsCode services table (inner := inner)
  exact allocated_window_reference_trace environment shapes feedback
    (fun {inner} cells distinct lift separated same extension =>
      feedback_cells_reference_trace bank services environment (feedbackCtx := inner) table cells
        distinct lift separated same extension)


private lemma chronological_bank_reference_trace (spec : ModulusSpec capacity) :
    WindowReferenceTrace environment (bank.commonCode services) := by
  unfold BankScopeProgramData.commonCode
  apply allocated_window_reference_trace environment
  intro ctx cells distinct lift separated same extension
  let table : QuantumAllocationFrame outer outer ctx
      (Outer.tableShapes capacity (2 ^ (high + low + 1))) :=
    ⟨cells, distinct, lift, separated, same, extension⟩
  let row := bankTableData (highRemaining := high) (lowWidth := low) bank.frame bank.row table
  have build := paid_row_reference_trace environment row spec
  have run := feedback_scope_reference_trace bank services environment table
  exact window_reference_trace_seq environment build run

variable
  (base : RuntimeCtx .quantum) (scalarWidth : Nat) (empty : base.quantumWires = [])
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private lemma chronological_window_reference_trace (spec : ModulusSpec capacity)
    (index : WindowIndex (scalarWidth + 4)) :
    WindowReferenceTrace environment
      (chronologicalWindowCode base capacity scalarWidth empty params within odd nontrivial
        services index) := by
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd
    nontrivial index
  let scratch := chronologicalScratch base capacity scalarWidth empty
  have point := chronological_bank_reference_trace bank services environment spec
  have reset : WindowReferenceTrace environment (actualWindowResetCode ports scratch services) :=
    strict_window_reference_trace environment _
  have inverse : WindowReferenceTrace environment (sparseInverseCode ports services) :=
    strict_window_reference_trace environment _
  have native := window_reference_trace_seq environment reset
    (window_reference_trace_seq environment point inverse)
  have same := chronological_window_syntax base capacity scalarWidth empty params within
    odd nontrivial index services
  exact (congrArg (WindowReferenceTrace environment) same).mpr native

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
