/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Source fibers of nonzero classical pushforward entries

A nonzero matrix entry of a grouped classical output has a contributing
original fiber at exactly the same pair of quantum indices. Those indices may
include an arbitrary external reference. The statement does not require
normalization, independence, or an injective classical record function.
-/

namespace QuantumAlg.ExecutionState

noncomputable section

/-- A nonzero output entry comes from an original fiber with the same quantum row and column. -/
public lemma mapClassical_matrix_entry_ne_zero_source
    {C D : Type} [Fintype C] [Fintype D] [DecidableEq D] {R : Register}
    (state : ExecutionState C R) (update : C → D) (result : D)
    (row column : R.Index)
    (nonzero : ((state.mapClassical update).block result).matrix row column ≠ 0) :
    ∃ original, update original = result ∧ (state.block original).matrix row column ≠ 0 := by
  classical
  by_contra absent
  apply nonzero
  rw [mapClassical_block_matrix, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro original _
  by_cases selected : update original = result
  · have zero : (state.block original).matrix row column = 0 := by
      by_contra present
      exact absent ⟨original, selected, present⟩
    simp only [ite_eq_left selected, zero]
  · simp only [ite_eq_right selected, Matrix.zero_apply]

/-- Vanishing on the entire source fiber forces the corresponding output entry to vanish. -/
private lemma mapClassical_zero_of_fiber
    {C D : Type} [Fintype C] [Fintype D] [DecidableEq D] {R : Register}
    {state : ExecutionState C R} {update : C → D} {result : D}
    {row column : R.Index}
    (vanish : ∀ original, update original = result →
      (state.block original).matrix row column = 0) :
    ((state.mapClassical update).block result).matrix row column = 0 := by
  by_contra nonzero
  obtain ⟨original, same, contributes⟩ :=
    mapClassical_matrix_entry_ne_zero_source state update result row column nonzero
  exact contributes (vanish original same)

end

end QuantumAlg.ExecutionState
