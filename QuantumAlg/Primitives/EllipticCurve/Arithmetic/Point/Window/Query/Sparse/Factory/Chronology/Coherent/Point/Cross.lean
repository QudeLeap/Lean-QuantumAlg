/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Mass

/-! # Summing the actual paid arithmetic outcomes preserves the same-mask Fourier cross term -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open scoped BigOperators

noncomputable section

private lemma weighted_arithmetic_cross (arithmetic left right : ℂ) :
    star (arithmetic * left) * (arithmetic * right) =
      ((‖arithmetic‖ ^ 2 : ℝ) : ℂ) * (star left * right) := by
  have normalization : arithmetic * star arithmetic = ((‖arithmetic‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← normalization, star_mul]
  ring

private lemma complete_point_same_mask_cross {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    (left right : ℂ) :
    (∑ _outcome : CompletePointOutcome physical source (services := services),
      star (Inputs.originalPointWordAmplitude capacity * left) *
        (Inputs.originalPointWordAmplitude capacity * right)) = star left * right := by
  simp only [weighted_arithmetic_cross]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, chronological_point_recorded_mass physical source,
    Complex.ofReal_one, one_mul]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
