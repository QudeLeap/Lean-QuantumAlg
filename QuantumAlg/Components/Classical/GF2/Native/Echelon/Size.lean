/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native.Echelon
import all QuantumAlg.Components.Classical.GF2.Native.Load.Size
import all QuantumAlg.Components.Classical.GF2.Native.Pivot.Size

/-!
# Independent static size of complete echelon construction

The bound includes loading, every pivot-record initializer and all fixed
column passes. No hidden sample or selected path enters the formula.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {rowCount width : Nat}

/-- The real pivot-row initialization includes every vector write and its lexical cell. -/
lemma clearPivotRows_size (rows : CWriteRef ctx (.fixedVector width (.unsignedWord rowCount))) :
    (clearPivotRows (model := model) rows).size = 2 * width + 2 := by
  simp only [clearPivotRows, placedPivotRowsClear, pivotRowsClearBody,
    Circuit.circuit_workspace_size, Circuit.forRange_size]
  change 1 + (width + 1 + ∑ _column : Fin width, 1) = _
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_one]
  omega

/-- All original initialization and column-search nodes contribute before execution. -/
lemma reduceMatrix_size_le
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (used : CWriteRef ctx (.unsignedWord rowCount))
    (rows : CWriteRef ctx (.fixedVector width (.unsignedWord rowCount)))
    (columns : CWriteRef ctx (.unsignedWord width)) :
    (reduceMatrix (model := model) matrix used rows columns).size ≤
      width * (rowCount * (4 * rowCount + 34) + 10) + 2 * width + 8 := by
  have traversal := Circuit.forRange_size_le width (rowCount * (4 * rowCount + 34) + 9)
    (reduceColumn (model := model) matrix used rows columns)
    (reduceColumn_size_le (model := model) matrix used rows columns)
  simp only [reduceMatrix, Circuit.circuit_seq_size, clearPivotRows_size]
  change 1 + 1 + (1 + 1 + (1 + (2 * width + 2) +
    (Circuit.forRange width (reduceColumn (model := model) matrix used rows columns)).size)) ≤ _
  nlinarith only [traversal]

/-- The independent loading-and-reduction formula retains the joining sequence node. -/
lemma loadAndReduce_size_le (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (used : CWriteRef ctx (.unsignedWord rowCount))
    (rows : CWriteRef ctx (.fixedVector width (.unsignedWord rowCount)))
    (columns : CWriteRef ctx (.unsignedWord width)) :
    (loadAndReduce (model := model) input matrix used rows columns).size ≤
      rowCount * (6 * width + 7) +
        width * (rowCount * (4 * rowCount + 34) + 10) + 2 * width + 10 := by
  have reduced := reduceMatrix_size_le (model := model) matrix used rows columns
  simp only [loadAndReduce, Circuit.circuit_seq_size, loadMatrix_size]
  omega

end

end QuantumAlg.ClassicalRoutines.GF2.Native
