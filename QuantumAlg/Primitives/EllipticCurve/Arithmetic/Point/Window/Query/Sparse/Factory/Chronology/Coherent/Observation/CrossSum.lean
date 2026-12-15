/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Cross

/-! # Finite same-mask cross terms with one normalized arithmetic factor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open scoped BigOperators

noncomputable section

private lemma normalized_weighted_cross {Mask : Type} [Fintype Mask]
    (weight : Mask → ℂ) (left right : ℂ)
    (normal : ∑ mask, ‖weight mask‖ ^ 2 = 1) :
    (∑ mask : Mask, star (weight mask * left) * (weight mask * right)) =
      star left * right := by
  simp only [weighted_arithmetic_cross]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, normal, Complex.ofReal_one, one_mul]

private lemma one_frequency_retained_cross {Mask : Type} [Fintype Mask]
    (event : Bool) (overlap : Mask → Prop) (admissible : Prop)
    [DecidablePred overlap] [Decidable admissible]
    (weight : Mask → ℂ) (left right : ℂ)
    (normal : ∑ mask, ‖weight mask‖ ^ 2 = 1)
    (retained : ∀ mask, event = true → (overlap mask ↔ admissible)) :
    (∑ mask : Mask, if event = true ∧ overlap mask then
      star (weight mask * left) * (weight mask * right) else 0) =
      if event = true ∧ admissible then star left * right else 0 := by
  by_cases selected : event = true
  · by_cases same : admissible
    · rw [ite_eq_left ⟨selected, same⟩]
      refine Eq.trans ?_ (normalized_weighted_cross weight left right normal)
      apply Finset.sum_congr rfl
      intro mask _
      exact ite_eq_left ⟨selected, (retained mask selected).mpr same⟩
    · have different (mask : Mask) : ¬ overlap mask :=
        fun matched => same ((retained mask selected).mp matched)
      simp [selected, same, different]
  · simp [selected]

private lemma complete_same_mask_outcomes {Frequency Mask : Type}
    [Fintype Frequency] [Fintype Mask]
    (event : Frequency → Bool) (overlap : Frequency → Mask → Prop) (admissible : Prop)
    [∀ frequency, DecidablePred (overlap frequency)] [Decidable admissible]
    (weight : Frequency → Mask → ℂ) (left right : Frequency → ℂ)
    (normal : ∀ frequency, ∑ mask, ‖weight frequency mask‖ ^ 2 = 1)
    (retained : ∀ frequency mask, event frequency = true →
      (overlap frequency mask ↔ admissible)) :
    (∑ frequency : Frequency, ∑ mask : Mask,
      if event frequency = true ∧ overlap frequency mask then
        star (weight frequency mask * left frequency) * (weight frequency mask * right frequency)
      else 0) =
      ∑ frequency : Frequency,
        if event frequency = true ∧ admissible then star (left frequency) * right frequency
        else 0 :=
  Finset.sum_congr rfl fun frequency _ =>
    one_frequency_retained_cross (event frequency) (overlap frequency) admissible
      (weight frequency) (left frequency) (right frequency) (normal frequency)
      (retained frequency)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
