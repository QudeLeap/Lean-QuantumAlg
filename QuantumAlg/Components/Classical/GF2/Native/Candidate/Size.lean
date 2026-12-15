/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native.Candidate
import all QuantumAlg.Components.Classical.GF2.Native.Pivot.Materialize.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-!
# Exact static size of fixed-arm candidate construction

The coefficient and pivot selectors include both stored arms. Both ordered
ranges expand all children, independently of which pivot bits are later read.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {rowCount width : Nat}

/-- The complete coefficient control stores its identity and nine-node materializer. -/
lemma candidateCoefficient_size (candidate : CWriteRef ctx (.unsignedWord width))
    (column : Fin width) (flag : CWriteRef ctx .bit) :
    (candidateCoefficient (model := model) candidate column flag).size = 11 := rfl

/-- Both row-local operations precede the complete coefficient control. -/
lemma candidateRowBody_size
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (free candidate zero work : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) (row : Fin rowCount) (column : Fin width) :
    (candidateRowBody (model := model) matrix free candidate zero work flag row column).size =
      15 := rfl

/-- Both lexical cells are included in the stored selected-row program. -/
lemma candidateRowSelected_size
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (free candidate zero : CWriteRef ctx (.unsignedWord width))
    (row : Fin rowCount) (column : Fin width) :
    (candidateRowSelected (model := model) matrix free candidate zero row column).size = 17 := rfl

/-- The outer fixed control stores the complete selected row and the identity alternative. -/
lemma candidatePivotRow_size
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (rows : CWriteRef ctx (.fixedVector width (.unsignedWord rowCount)))
    (free candidate zero : CWriteRef ctx (.unsignedWord width))
    (row : Fin rowCount) (column : Fin width) :
    (candidatePivotRow (model := model) matrix rows free candidate zero row column).size = 19 := rfl

/-- Every column and row, including both terminal range identities, is charged. -/
lemma buildCandidate_size
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (rows : CWriteRef ctx (.fixedVector width (.unsignedWord rowCount)))
    (free candidate zero : CWriteRef ctx (.unsignedWord width)) :
    (buildCandidate (model := model) matrix rows free candidate zero).size =
      width * (20 * rowCount + 2) + 3 := by
  simp only [buildCandidate, Circuit.circuit_seq_size, Circuit.forRange_size,
    candidatePivotRow_size, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  change 1 + 1 + (width + 1 + width * (rowCount + 1 + rowCount * 19)) = _
  ring

end

end QuantumAlg.ClassicalRoutines.GF2.Native
