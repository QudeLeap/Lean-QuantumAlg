/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Init
import all QuantumAlg.Core.Base.State.Normalized
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Normalized uniform states on finite initial ranges -/

namespace QuantumAlg.FiniteCyclicDLP

noncomputable section

/-- One over the square root of a positive finite range size. -/
public def invSqrtOrder (order : Nat) : ℂ :=
  (Real.sqrt (order : ℝ) : ℂ)⁻¹

lemma norm_sq_invSqrtOrder {order : Nat} (horder : 0 < order) :
    ‖invSqrtOrder order‖ ^ 2 = ((order : ℝ)⁻¹) := by
  rw [invSqrtOrder, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (order : ℝ))]

/-- The source state: equal amplitude on the first `order` computational
basis labels and zero amplitude on unused power-of-two labels. -/
def rangeUniformState (order width : Nat) (horder : 0 < order)
    (hfits : order ≤ 2 ^ width) : NormalizedVector (Qubits width) :=
  NormalizedVector.ofVector
    (WithLp.toLp 2 fun i =>
      if i.val < order then invSqrtOrder order else 0)
    (by
      rw [EuclideanSpace.norm_eq]
      have hsum :
          ∑ i : Fin (2 ^ width),
              ‖if i.val < order then invSqrtOrder order else 0‖ ^ 2 = 1 := by
        simp_rw [apply_ite, ite_pow, norm_zero,
          zero_pow (by omega : 2 ≠ 0)]
        rw [← Finset.sum_filter]
        rw [Finset.sum_const, Fin.card_filter_val_lt,
          min_eq_right hfits, nsmul_eq_mul,
          norm_sq_invSqrtOrder horder]
        field_simp
      rw [hsum, Real.sqrt_one])

@[simp]
lemma rangeUniformState_apply {order width : Nat} (horder : 0 < order)
    (hfits : order ≤ 2 ^ width) (i : Fin (2 ^ width)) :
    rangeUniformState order width horder hfits i =
      if i.val < order then invSqrtOrder order else 0 :=
  rfl

end

end QuantumAlg.FiniteCyclicDLP
