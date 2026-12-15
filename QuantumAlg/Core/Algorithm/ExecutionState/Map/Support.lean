/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-!
# Equality of classical updates on positive quantum blocks

Classical updates may merge labels. Agreement on the positive input blocks
suffices for equality of the full output state, including every merged fiber
and all correlations inside its quantum register. Zero mass needs no promise.
-/

namespace QuantumAlg.ExecutionState

noncomputable section

/-- Equal updates on positive blocks have identical complete classical-quantum pushforwards. -/
public lemma mapClassical_congr_on_positive {C D : Type} [Fintype C] [Fintype D] [DecidableEq D]
    {register : Register} (state : ExecutionState C register) (left right : C → D)
    (same : ∀ entry, 0 < (state.block entry).mass → left entry = right entry) :
    state.mapClassical left = state.mapClassical right := by
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  change (∑ entry, if left entry = result then (state.block entry).matrix else 0) =
    ∑ entry, if right entry = result then (state.block entry).matrix else 0
  apply Finset.sum_congr rfl
  intro entry _
  by_cases positive : 0 < (state.block entry).mass
  · rw [same entry positive]
  · have empty := state.block_eq_zero_of_mass_eq_zero entry
      (le_antisymm (le_of_not_gt positive) (state.block entry).mass_nonneg)
    simp only [empty, DensityOperator.zero_matrix, ite_self]

end

end QuantumAlg.ExecutionState
