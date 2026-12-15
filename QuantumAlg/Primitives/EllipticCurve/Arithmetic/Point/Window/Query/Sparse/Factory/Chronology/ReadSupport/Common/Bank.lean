/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Allocation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Builder
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Common.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Allocation

/-! # Both real allocation frames preserve the protected Store reads across a common bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence Query.Sparse.Sequence.BankScopeProgramData
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)

private lemma query_ports_avoid_lifted_input
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {tableCtx feedbackCtx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low feedbackCtx bounded)
    (transport : Transport tableCtx feedbackCtx)
    (free : Sampling.Storage.CallerFree column.feedback transport)
    {shape : CShape} (input : CInputRef tableCtx shape) :
    SparseQueryReadFree (transport.liftInput input) column.source := by
  unfold WindowProgramData.source
  constructor
  · intro bit
    simpa only [allocatedInputs] using free.output bit input
  · simpa only [allocatedInputs] using free.mask input
  · intro bit
    simpa only [allocatedInputs] using free.parity bit input
  · simpa only [allocatedInputs] using free.temporary input

private lemma write_key_not_mem_of_eq {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {shape : CShape} {left right : CWriteRef ctx shape} {keys : List StorageKey}
    (same : left = right) (outside : right.key ∉ keys) : left.key ∉ keys := by
  cases same
  exact outside

private lemma call_ports_avoid_lifted_input
    {params : Arithmetic.Sparse.Parameters} {capacity slots : Nat}
    {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity feedbackCtx)
    (feedback : Sampling.Storage.Frame feedbackCtx capacity capacity slots)
    (transport : Transport tableCtx feedbackCtx)
    (free : Sampling.Storage.CallerFree feedback transport)
    (results : physical.results = feedbackResults feedback)
    (scratch : physical.scratch = feedback.temporary)
    {shape : CShape} (input : CInputRef tableCtx shape) :
    SparseCallReadFree (transport.liftInput input) physical := by
  constructor
  · intro bit
    rw [results]
    exact free.output bit input
  · rw [results]
    exact free.mask input
  · let temporaryFree := free.temporary input
    exact write_key_not_mem_of_eq scratch temporaryFree

private lemma column_ports_avoid_lifted_input
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {tableCtx feedbackCtx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low feedbackCtx bounded)
    (transport : Transport tableCtx feedbackCtx)
    (free : Sampling.Storage.CallerFree column.feedback transport)
    (results : column.physical.results = feedbackResults column.feedback)
    (scratch : column.physical.scratch = column.feedback.temporary)
    {shape : CShape} (input : CInputRef tableCtx shape) :
    CommonChainReadFree column (transport.liftInput input) :=
  CommonChainReadFree.mk (data := column) (read := transport.liftInput input)
    (query_ports_avoid_lifted_input column transport free input)
    (call_ports_avoid_lifted_input column.physical column.feedback transport free results scratch
      input)

private abbrev feedbackFrameAt :=
  terminalFeedbackFrame (terminalTableFrame outer capacity high low).1 capacity low

private lemma terminal_column_feedback :
    let frame := feedbackFrameAt (outer := outer) (capacity := capacity) (high := high) (low := low)
    (bankTerminalColumnData bank).feedback =
      Sampling.Storage.Frame.ofCells (.shared capacity) frame.2.cells frame.2.distinct := rfl

private lemma terminal_column_call_results :
    (bankTerminalColumnData bank).physical.results =
      feedbackResults (bankTerminalColumnData bank).feedback := rfl

private lemma terminal_column_call_scratch :
    (bankTerminalColumnData bank).physical.scratch =
      (bankTerminalColumnData bank).feedback.temporary := rfl

private lemma feedback_scope_ports_free
    {shape : CShape} (read : CInputRef (terminalTableFrame outer capacity high low).1 shape) :
    let frame := terminalFeedbackFrame (terminalTableFrame outer capacity high low).1 capacity low
    let column := bankTerminalColumnData bank
    CommonChainReadFree column (frame.2.transport.liftInput read) := by
  intro frame column
  let fresh := Sampling.Storage.ofCells_callerFree (.shared capacity)
    frame.2.cells frame.2.distinct frame.2.transport frame.2.separated
  have correct : Sampling.Storage.CallerFree column.feedback frame.2.transport :=
    (congrArg (fun actual => Sampling.Storage.CallerFree actual frame.2.transport)
      (terminal_column_feedback bank)).mpr fresh
  exact column_ports_avoid_lifted_input column frame.2.transport correct
    (terminal_column_call_results bank) (terminal_column_call_scratch bank) read

private lemma actual_feedback_scope_reads
    {shape : CShape}
    (read : CInputRef (terminalTableFrame outer capacity high low).1 shape)
    (valid : shape.Value → Prop) :
    let frame := terminalTableFrame outer capacity high low
    CircuitReadSupport environment read valid (bank.commonFeedbackScopeCode services frame.2) := by
  intro table
  let shapes := Sampling.Storage.shapes (.shared capacity) (2 ^ low)
  let frame := terminalFeedbackFrame table.1 capacity low
  let column := bankTerminalColumnData bank
  let observed := frame.2.transport.liftInput read
  have free := feedback_scope_ports_free bank read
  let code := column.commonChainCode (services := services)
  have actual := actual_common_chain_read_support column observed environment valid free
  have placed := identity_embed_read_support environment observed valid code actual
  exact terminal_circuit_read_support environment shapes
    (bank.commonFeedbackCellsCode services table.2) read valid placed

private lemma actual_paid_table_reads (spec : ClassicalAlgorithms.Modular.ModulusSpec capacity)
    {shape : CShape} (read : CInputRef outer shape) (valid : shape.Value → Prop)
    (workFree : ∀ key ∈ bank.frame.workKeys, key ∉ read.storageKeys) :
    let table := terminalTableFrame outer capacity high low
    CircuitReadSupport environment (table.2.transport.liftInput read) valid
      (bank.commonPaidTableCode services table.2) := by
  intro table Reference History _ state supported
  let data := bankTableData (highRemaining := high) (lowWidth := low) bank.frame bank.row table.2
  let source := RuntimeBuilderSource.ofData data environment state
  have free := Outer.Frame.tableFrame_outputKeys_avoids_original bank.frame table.2.transport
    table.2.cells table.2.distinct table.2.separated bank.row read workFree
  exact table_builder_preserves_reads source spec (table.2.transport.liftInput read)
    valid free supported

private lemma actual_common_bank_reads (spec : ClassicalAlgorithms.Modular.ModulusSpec capacity)
    {shape : CShape} (read : CInputRef outer shape) (valid : shape.Value → Prop)
    (workFree : ∀ key ∈ bank.frame.workKeys, key ∉ read.storageKeys) :
    CircuitReadSupport environment read valid (bank.commonCode services) := by
  let shapes := Outer.tableShapes capacity (2 ^ (high + low + 1))
  let frame := terminalTableFrame outer capacity high low
  let observed := frame.2.transport.liftInput read
  have table := actual_paid_table_reads bank environment spec read valid workFree
  have feedback := actual_feedback_scope_reads bank environment observed valid
  have complete := circuit_seq_read_support environment observed valid _ _ table feedback
  have exactCode := congrArg (CircuitReadSupport environment observed valid)
    (bank.common_table_terminal_code_eq_seq services)
  exact terminal_circuit_read_support environment shapes
    (bank.commonTableCellsCode services) read valid (exactCode.mpr complete)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
