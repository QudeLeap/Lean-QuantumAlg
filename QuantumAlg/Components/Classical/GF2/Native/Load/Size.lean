/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native.Load
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-!
# Exact static size of sample-matrix loading

Each row counts its clear, structural bit decoder, matrix write and lexical
loader. The expanded row traversal charges every stored instruction.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {rowCount width : Nat}

/-- The two surrounding native instructions and their sequence nodes are retained. -/
lemma rowBody_size (input : CInputRef ctx (.bits width)) (row : Fin rowCount)
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (loader : CWriteRef ctx (.unsignedWord width)) :
    (rowBody (model := model) input row matrix loader).size = 6 * width + 5 := by
  simp only [rowBody, Circuit.circuit_seq_size, TerminalDecode.into_size]
  change 1 + 1 + (1 + (6 * width + 1) + 1) = _
  omega

/-- A complete row includes the lexical decoder cell. -/
lemma loadRow_size (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width))) (row : Fin rowCount) :
    (loadRow (model := model) input matrix row).size = 6 * width + 6 := by
  simp only [loadRow, placedRow, Circuit.circuit_workspace_size, rowBody_size]
  omega

/-- Every row body and its sequencing node contribute independently of the sample values. -/
lemma loadMatrix_size (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width))) :
    (loadMatrix (model := model) input matrix).size = rowCount * (6 * width + 7) + 1 := by
  simp only [loadMatrix, Circuit.forRange_size, loadRow_size, Finset.sum_const,
    Finset.card_fin, smul_eq_mul]
  ring

end

end QuantumAlg.ClassicalRoutines.GF2.Native
