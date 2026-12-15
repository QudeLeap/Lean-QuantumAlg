/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.State.Density.BasisSupport

/-! # Live diagonal conjugation sources and their actual operator columns. -/

noncomputable section

namespace QuantumAlg.DensityOperator

lemma conjugation_diagonal_source {R : Register} (state : DensityOperator R)
    (operator : HilbertOperator R) (row : R.Index)
    (nonzero : (operator * state.matrix * operator.conjTranspose) row row ≠ 0) :
    ∃ basis, state.matrix basis basis ≠ 0 ∧ operator row basis ≠ 0 := by
  classical
  by_contra absent
  apply nonzero
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro column _
  have productZero : (operator * state.matrix) row column = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro basis _
    by_cases diagonal : state.matrix basis basis = 0
    · rw [row_zero_of_diagonal_zero state basis diagonal column, mul_zero]
    · have coefficient : operator row basis = 0 := by
        by_contra live
        exact absent ⟨basis, diagonal, live⟩
      rw [coefficient, zero_mul]
  rw [productZero, zero_mul]

/-- Every nonzero density diagonal has positive mass, including subnormalized inputs. -/
lemma mass_pos_of_diagonal_ne_zero {R : Register} (density : DensityOperator R)
    (basis : R.Index) (nonzero : density.matrix basis basis ≠ 0) : 0 < density.mass := by
  by_contra absent
  have zero : density.mass = 0 := le_antisymm (le_of_not_gt absent) density.mass_nonneg
  have vanished := density.eq_zero_of_mass_eq_zero zero
  exact nonzero (congrArg (fun image : DensityOperator R => image.matrix basis basis) vanished)


end QuantumAlg.DensityOperator

end
