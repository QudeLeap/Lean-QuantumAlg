/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Final.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Transport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Workspace.Read

/-! # The actual same paid table record supplies the row even on a cancelled paired history -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource
open ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables Window.Source

noncomputable section

private def stored_paid_row_table_value {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {capacity scalarWidth baseCount window : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (bounded : window ≤ 16) (second : Bool) (index : Fin (baseCount + 1))
    (table : TableFrame ctx capacity (2 ^ window)) (environment : model.Environment)
    (entry : Store ctx × model.HiddenState)
    (input : divisionOperandDomain witness.curve (signedRowPoint witness second index)
      (entry.1.read (divisionBuilderOperands table))) :=
  let point := signedRowPoint witness second index
  let order := witness.instanceData.subgroupOrder
  let actual := table.circuitRecord_tableValue (model := model) witness.curve environment
    entry point order witness.instanceData.subgroupOrder_prime (original_order_large witness large)
    (signedRowPoint_order witness second index large)
    (original_window_order_bound witness large window bounded)
    input.1 input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2
  PLift.up actual.2

private lemma canonical_push_reads_caller {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (shapes : List CShape) (original : Store ctx) :
    let frame := terminalFrameFrom (Transport.id ctx) rfl shapes
    frame.2.transport.ReadsAs original
      (terminalWorkspaceStore (Transport.id ctx) rfl shapes original) := by
  intro frame shape input
  exact (terminal_workspace_push_read (Transport.id ctx) rfl input shapes original).trans
    (congrArg (Store.read original) (Transport.liftInput_id input))

private def actual_paid_row_under_feedback {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {capacity rowCount : Nat} (curve : CurveSpec capacity)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (table : TableFrame ctx capacity rowCount) (store : Store ctx)
    (paid : TableFrame.TableValue curve table point store) (shapes : List CShape) :=
  let feedback := terminalFrameFrom (Transport.id ctx) rfl shapes
  let lifted := terminalWorkspaceStore (Transport.id ctx) rfl shapes store
  PLift.up (TableFrame.TableValue.transport curve table point feedback.2.transport
    store lifted paid (canonical_push_reads_caller shapes store))

private def selected_paid_feedback_row {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {capacity scalarWidth baseCount window : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (bounded : window ≤ 16) (second : Bool) (index : Fin (baseCount + 1))
    (table : TableFrame ctx capacity (2 ^ window)) (environment : model.Environment)
    (store : Store ctx) (hidden : model.HiddenState)
    (input : divisionOperandDomain witness.curve (signedRowPoint witness second index)
      (store.read (divisionBuilderOperands table))) (shapes : List CShape) :=
  let entry : Store ctx × model.HiddenState := (store, hidden)
  let point := signedRowPoint witness second index
  let paid := (stored_paid_row_table_value (model := model) witness large bounded second
    index table environment entry input).down
  let actual := (table.circuitRecord (model := model) witness.curve.field environment entry).1.1
  actual_paid_row_under_feedback witness.curve point table actual paid shapes

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
