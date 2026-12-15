/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.State.Density

/-!
# Unitary equality on the positive classical blocks of a joint state

Two controlled unitaries give the same complete state when their operators
agree on every positive-mass block. Zero-mass blocks vanish by positivity;
no normalization or restriction on external-reference correlations is needed.
-/

namespace QuantumAlg.ExecutionState

noncomputable section

/-- Operator equality on all positive blocks preserves the complete subnormalized state. -/
public lemma applyUnitary_congr_on_positive {Classical : Type} [Fintype Classical]
    {register : Register} (state : ExecutionState Classical register)
    (first second : Classical → UnitaryOperator register)
    (same : ∀ entry, 0 < (state.block entry).mass → first entry = second entry) :
    state.applyUnitary first = state.applyUnitary second := by
  apply ExecutionState.ext
  intro entry
  by_cases positive : 0 < (state.block entry).mass
  · exact congrArg (fun operator => DensityOperator.applyUnitary operator (state.block entry))
      (same entry positive)
  · have empty := state.block_eq_zero_of_mass_eq_zero entry
      (le_antisymm (le_of_not_gt positive) (state.block entry).mass_nonneg)
    apply DensityOperator.ext
    simp only [ExecutionState.applyUnitary_block, DensityOperator.applyUnitary_matrix,
      empty, DensityOperator.zero_matrix, Matrix.mul_zero, Matrix.zero_mul]

end

end QuantumAlg.ExecutionState
