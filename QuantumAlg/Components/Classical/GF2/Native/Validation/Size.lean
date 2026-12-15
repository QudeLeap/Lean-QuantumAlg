/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native.Validation
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-!
# Static size of sample validation with fixed Boolean arms

All stored column and row bodies contribute, including the unselected identity
arms. The two lexical bits and the terminal success update are counted even
when a traversal contains no rows or columns.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

open Execution
open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {rowCount width : Nat}

/-- The two native bit instructions and their sequence contribute three nodes. -/
lemma validationColumn_size (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (candidate : CWriteRef ctx (.unsignedWord width)) (parity product : CWriteRef ctx .bit)
    (row : Fin rowCount) (column : Fin width) :
    (validationColumn (model := model) input candidate parity product row column).size = 3 := rfl

/-- Both the two-instruction failure arm and the identity arm are stored. -/
lemma validationParityCheck_size (parity success : CWriteRef ctx .bit) :
    (validationParityCheck (model := model) parity success).size = 5 := rfl

/-- All column instances, the initial clear and both parity arms are counted. -/
lemma validationRowBody_size (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (candidate : CWriteRef ctx (.unsignedWord width))
    (success parity product : CWriteRef ctx .bit) (row : Fin rowCount) :
    (validationRowBody (model := model) input candidate success parity product row).size =
      4 * width + 9 := by
  simp only [validationRowBody, Circuit.circuit_seq_size, Circuit.forRange_size,
    validationColumn_size, validationParityCheck_size, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  change 1 + 1 + (1 + (width + 1 + width * 3) + 5) = _
  omega

/-- Each actual row retains its two lexical allocation nodes. -/
lemma validateRow_size (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (candidate : CWriteRef ctx (.unsignedWord width)) (success : CWriteRef ctx .bit)
    (row : Fin rowCount) :
    (validateRow (model := model) input candidate success row).size = 4 * width + 11 := by
  simp only [validateRow, scopedValidationRow, placedValidationRow,
    Circuit.circuit_workspace_size, validationRowBody_size]
  omega

/-- The current-success check stores the full row and its identity alternative. -/
lemma validationSample_size (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (candidate : CWriteRef ctx (.unsignedWord width)) (success : CWriteRef ctx .bit)
    (row : Fin rowCount) :
    (validationSample (model := model) input candidate success row).size = 4 * width + 13 := by
  simp only [validationSample, Circuit.circuit_ifBit_size, validationRowChoice,
    validateRow_size, Circuit.circuit_id_size]
  omega

/-- The complete stored validation includes every row and the final success self-AND. -/
lemma validateSamples_size (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (candidate : CWriteRef ctx (.unsignedWord width)) (success : CWriteRef ctx .bit) :
    (validateSamples (model := model) input candidate success).size =
      rowCount * (4 * width + 14) + 3 := by
  simp only [validateSamples, Circuit.circuit_seq_size, Circuit.forRange_size,
    validationSample_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  change 1 + (rowCount + 1 + rowCount * (4 * width + 13)) + 1 = _
  simp only [Nat.mul_add]
  omega

end

end QuantumAlg.ClassicalRoutines.GF2.Native
