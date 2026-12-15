/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native.Pivot
import all QuantumAlg.Components.Classical.GF2.Native.Pivot.Materialize.Size
import all QuantumAlg.Components.Classical.GF2.Native.Eliminate.Size

/-!
# Independent static bounds for fixed-arm pivot search

All three decisions store both arms. The expanded row traversal includes
every row body; both lexical latches and the no-pivot arm remain counted.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {rowCount width : Nat}

variable (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
  (used : CWriteRef ctx (.unsignedWord rowCount))
  (rows : CWriteRef ctx (.fixedVector width (.unsignedWord rowCount)))
  (columns : CWriteRef ctx (.unsignedWord width)) (found sink : CWriteRef ctx .bit)

/-- Markers, both materializers and the complete elimination pass all contribute. -/
lemma selectPivot_size_le (row : Fin rowCount) (column : Fin width) :
    (selectPivot (model := model) matrix used rows columns found sink row column).size ≤
      4 * rowCount + 27 := by
  have eliminated := gf2EliminateWithPivot_size_le (model := model) matrix row column
  simp only [selectPivot, Circuit.circuit_seq_size, materializePivotRow_size,
    materializePivotColumn_size]
  change 1 + 1 + (1 + 1 + (1 + 11 + (1 + 9 +
    (eliminateWithPivot (model := model) matrix row column).size))) ≤ _
  omega

/-- Every fixed matrix, used and found arm is counted before any stored bit is read. -/
lemma pivotProbeRow_size_le (row : Fin rowCount) (column : Fin width) :
    (pivotProbeRow (model := model) matrix used rows columns found sink row column).size ≤
      4 * rowCount + 33 := by
  have selected := selectPivot_size_le matrix used rows columns found sink row column
  simp only [pivotProbeRow, pivotFoundChoice, pivotUsedChoice, pivotMatrixChoice,
    Circuit.circuit_ifBit_size, Circuit.circuit_id_size]
  change 1 + 1 + (1 + 1 + (1 +
    (selectPivot (model := model) matrix used rows columns found sink row column).size + 1)) ≤ _
  omega

/-- Clear and absent decisions surround the complete statically expanded row traversal. -/
lemma reduceColumnBody_size_le (column : Fin width) :
    (reduceColumnBody (model := model) matrix used rows columns found sink column).size ≤
      rowCount * (4 * rowCount + 34) + 7 := by
  have traversal := Circuit.forRange_size_le rowCount (4 * rowCount + 33)
    (fun row => pivotProbeRow (model := model) matrix used rows columns found sink row column)
    (fun row => pivotProbeRow_size_le matrix used rows columns found sink row column)
  simp only [reduceColumnBody, Circuit.circuit_seq_size, Circuit.circuit_ifBit_size,
    pivotAbsentChoice, Circuit.circuit_id_size]
  change 1 + 1 + (1 + (Circuit.forRange rowCount
    (fun row => pivotProbeRow (model := model)
      matrix used rows columns found sink row column)).size + (1 + 1 + 1)) ≤ _
  nlinarith only [traversal]

/-- Both lexical latches add one syntax node each around the complete column pass. -/
lemma reduceColumn_size_le (column : Fin width) :
    (reduceColumn (model := model) matrix used rows columns column).size ≤
      rowCount * (4 * rowCount + 34) + 9 := by
  simp only [reduceColumn, scopedPivotSearch, placedPivotSearch,
    Circuit.circuit_workspace_size]
  have body := reduceColumnBody_size_le (model := model)
    (pivotSearchWrite matrix) (pivotSearchWrite used) (pivotSearchWrite rows)
    (pivotSearchWrite columns) (pivotLatch (pivotSinkContext ctx))
    ((pivotLatch ctx).underWorkspace (pivotSinkContext ctx).canonicalFreshKey .bit
      (pivotSinkContext ctx).canonicalFreshKey_fresh) column
  omega

end

end QuantumAlg.ClassicalRoutines.GF2.Native
