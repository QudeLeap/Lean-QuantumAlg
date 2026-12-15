/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal

/-! # The actual ordered digit position through both classical allocation frames -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

namespace Query.Sparse.Source

private lemma ordered_wire_position_value {leftCount rightCount : Nat}
    (left : QuantumLayout leftCount) (right : QuantumLayout rightCount)
    (same : left.wires = right.wires) (index : Fin leftCount) :
    (positionsOfEqualWires left right same index).val = index.val := rfl

private lemma sparse_placement_position_value {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (wire : Fin (encoding capacity).width) :
    (physical.windowPlacement.position wire).val = wire.val := rfl

/-- The actual column's native digit wire is the original wire through the two real frames. -/
private lemma actual_bank_column_digit_position
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat}
    {outer tableCtx feedbackCtx : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedbackAllocation : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)))
    (bit : Fin (highRemaining + lowWidth + 1)) :
    positionsOfEqualWires tableCtx.quantumLayout feedbackCtx.quantumLayout
        feedbackAllocation.layoutWires
        (positionsOfEqualWires outer.quantumLayout tableCtx.quantumLayout
          tableAllocation.layoutWires (commonWindowWire data bit)) =
      (Sequence.bankColumnData data tableAllocation
        feedbackAllocation).physical.windowPlacement.position
        (digitBit capacity data.stream (highRemaining + lowWidth) data.bounded bit).wire := by
  apply Fin.ext
  simp only [commonWindowWire, ordered_wire_position_value, sparse_placement_position_value]

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
