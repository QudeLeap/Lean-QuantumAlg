/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Init
import Mathlib.Analysis.Complex.Basic

/-! # Actual earlier records may choose each later normalized arithmetic factor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open scoped BigOperators

noncomputable section

private lemma norm_sq_of_recorded_product {First Last : Type} [Fintype First] [Fintype Last]
    (first : First → ℂ) (last : First → Last → ℂ)
    (firstMass : ∑ outcome, ‖first outcome‖ ^ 2 = 1)
    (conditionalMass : ∀ outcome, ∑ next, ‖last outcome next‖ ^ 2 = 1) :
    (∑ outcome : First × Last, ‖first outcome.1 * last outcome.1 outcome.2‖ ^ 2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, conditionalMass, mul_one]
  exact firstMass

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
