/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Frame
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Transport
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Tables
import all QuantumAlg.Core.Base.Accounting.Context.Bank
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage

/-! # The original lexical table and feedback data -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence

open Execution EncodedBit EncodedBit.WindowLookup ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
      {ctx feedbackCtx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
      (within : Arithmetic.Sparse.width params ≤ capacity)
      (odd : Arithmetic.Sparse.modulus params % 2 = 1)
      (nontrivial : 1 < Arithmetic.Sparse.modulus params)
      (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
        ctx.quantumLayout.wires)
  (bank : OwnedBank ctx)
  (wholeBank : bank.layout.wires = ctx.quantumLayout.wires)
variable
    (stream : Fin 2) (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (lift : Transport ctx feedbackCtx)
    (feedbackSame : ctx.quantumLayout.wires = feedbackCtx.quantumLayout.wires)
    (extension : WorkspacePrefix ctx feedbackCtx)
    (feedback : Sampling.Storage.Frame feedbackCtx capacity capacity (2 ^ lowWidth))

private def feedbackPhysical : Call.Sparse.Parameters params capacity feedbackCtx :=
  bankParameters within odd nontrivial (same.trans feedbackSame)
    (bank.underPrefix extension) (wholeBank.trans feedbackSame)
    (feedbackResults feedback) feedback.temporary stream (highRemaining + lowWidth) bounded

private def feedbackInputs : Query.Sparse.Inputs capacity feedbackCtx :=
  @allocatedInputs capacity highRemaining lowWidth feedbackCtx (same.trans feedbackSame)
    stream bounded fits (table.transport lift) feedback

def feedbackData :
    Call.Sparse.Parameters params capacity feedbackCtx × Query.Sparse.Inputs capacity feedbackCtx :=
  (feedbackPhysical within odd nontrivial same bank wholeBank stream bounded feedbackSame
    extension feedback,
    feedbackInputs same stream bounded fits table lift feedbackSame feedback)

end

section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
      {ctx inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}
      (within : Arithmetic.Sparse.width params ≤ capacity)
      (odd : Arithmetic.Sparse.modulus params % 2 = 1)
      (nontrivial : 1 < Arithmetic.Sparse.modulus params)
      (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
        ctx.quantumLayout.wires)
  (bank : OwnedBank ctx)
  (wholeBank : bank.layout.wires = ctx.quantumLayout.wires)
variable
    (stream : Fin 2) (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (allocation : QuantumAllocationFrame ctx ctx inner
      (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)))

def feedbackAllocationData :=
  feedbackData within odd nontrivial same bank wholeBank stream bounded fits table
    allocation.transport allocation.layoutWires allocation.extension
    (Sampling.Storage.Frame.ofCells (.shared capacity) allocation.cells allocation.distinct)

end

variable {capacity rowCount highRemaining lowWidth : Nat} {outer inner : RuntimeCtx .quantum}
      (frame : Outer.Frame outer capacity rowCount) (row : Fin rowCount)
      (allocation : QuantumAllocationFrame outer outer inner
        (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))

def bankTableData :=
  Outer.Frame.tableFrame frame allocation.transport allocation.cells allocation.distinct
    allocation.separated row

end

end Query.Sparse.Sequence
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
