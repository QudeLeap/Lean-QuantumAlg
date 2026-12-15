/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Finite uniform means and the square-root average inequality

These statements concern a finite classical index set. There is no hypothesis
that a caller's quantum state or a Store/Reference fiber is normalized.
-/

namespace QuantumAlg.FiniteAverage

noncomputable section

open scoped BigOperators

/-- The uniform finite mean; applications requiring division use a nonempty set. -/
def mean {ι : Type*} (indices : Finset ι) (value : ι → ℝ) : ℝ :=
  (∑ index ∈ indices, value index) / (indices.card : ℝ)

lemma card_pos {ι : Type*} (indices : Finset ι) (nonempty : indices.Nonempty) :
    (0 : ℝ) < (indices.card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)

lemma mean_nonneg {ι : Type*} (indices : Finset ι) (value : ι → ℝ)
    (nonnegative : ∀ index ∈ indices, 0 ≤ value index) : 0 ≤ mean indices value := by
  exact div_nonneg (Finset.sum_nonneg nonnegative) (Nat.cast_nonneg _)

lemma mean_mono {ι : Type*} (indices : Finset ι) (first second : ι → ℝ)
    (bounded : ∀ index ∈ indices, first index ≤ second index) :
    mean indices first ≤ mean indices second :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum bounded) (Nat.cast_nonneg _)

lemma mean_const_sub_mul {ι : Type*} (indices : Finset ι)
    (nonempty : indices.Nonempty) (constant factor : ℝ) (value : ι → ℝ) :
    mean indices (fun index => constant - factor * value index) =
      constant - factor * mean indices value := by
  have nonzero : (indices.card : ℝ) ≠ 0 := ne_of_gt (card_pos indices nonempty)
  unfold mean
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [sub_div, mul_div_cancel_left₀ constant nonzero, mul_div_assoc]

/-- Finite Cauchy-Schwarz gives the square-root Jensen inequality for the mean. -/
lemma mean_sqrt_le_sqrt_mean {ι : Type*} (indices : Finset ι)
    (nonempty : indices.Nonempty) (value : ι → ℝ)
    (nonnegative : ∀ index ∈ indices, 0 ≤ value index) :
    mean indices (fun index => Real.sqrt (value index)) ≤
      Real.sqrt (mean indices value) := by
  have positive := card_pos indices nonempty
  have nonzero : (indices.card : ℝ) ≠ 0 := ne_of_gt positive
  have squares : (∑ index ∈ indices, Real.sqrt (value index) ^ 2) =
      ∑ index ∈ indices, value index := by
    apply Finset.sum_congr rfl
    intro index member
    exact Real.sq_sqrt (nonnegative index member)
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq indices
    (fun index => Real.sqrt (value index)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at cauchy
  rw [squares] at cauchy
  apply Real.le_sqrt_of_sq_le
  unfold mean
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos positive)).2
  calc
    (∑ index ∈ indices, Real.sqrt (value index)) ^ 2 ≤
        (∑ index ∈ indices, value index) * (indices.card : ℝ) := by
      simpa only [mul_one] using cauchy
    _ = ((∑ index ∈ indices, value index) / (indices.card : ℝ)) *
        (indices.card : ℝ) ^ 2 := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ nonzero]

end

end QuantumAlg.FiniteAverage
