/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Span

/-! # A single physical effect can be certified by the exact records from each supported test -/

namespace QuantumAlg.Execution

open scoped BigOperators ComplexOrder

noncomputable section

private lemma quadratic_of_pair_entries {R : Register}
    (left right : R.Index) (actual expected : HilbertOperator R) (test : HilbertVector R)
    (supported : ∀ row, row ≠ left ∧ row ≠ right → test row = 0)
    (same : ∀ row column, (row = left ∨ row = right) → (column = left ∨ column = right) →
      actual row column = expected row column) :
    HilbertOperator.quadraticWeight actual test = HilbertOperator.quadraticWeight expected test
      := by
  classical
  unfold HilbertOperator.quadraticWeight
  apply congrArg Complex.re
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro row _
  by_cases kept : row = left ∨ row = right
  · apply congrArg (fun value : ℂ => value * star (test row))
    simp only [HilbertOperator.applyVec_apply]
    apply Finset.sum_congr rfl
    intro column _
    by_cases belongs : column = left ∨ column = right
    · rw [same row column kept belongs]
    · rw [supported column ⟨fun equal => belongs (Or.inl equal),
          fun equal => belongs (Or.inr equal)⟩, mul_zero, mul_zero]
  · simp only [supported row ⟨fun equal => kept (Or.inl equal), fun equal => kept (Or.inr equal)⟩,
      star_zero, mul_zero]

private lemma actual_pair_entry_of_same_test_weights {R : Register}
    (left right : R.Index) (physical predicted : Effect R)
    (simulate : ∀ test : NormalizedVector R,
      (∀ row, row ≠ left ∧ row ≠ right → test row = 0) →
      ∃ matrices : HilbertOperator R,
        HilbertOperator.quadraticWeight physical.matrix test =
          HilbertOperator.quadraticWeight matrices test ∧
        ∀ row column, (row = left ∨ row = right) → (column = left ∨ column = right) →
          matrices row column = predicted.matrix row column) :
    physical.matrix left right = predicted.matrix left right := by
  apply actual_matrix_entry_from_normalized_pair_span left right physical.matrix predicted.matrix
    physical.positive.isHermitian predicted.positive.isHermitian
  intro test supported
  obtain ⟨record, weights, entries⟩ := simulate test supported
  exact weights.trans (quadratic_of_pair_entries left right record predicted.matrix test
    supported entries)

end

end QuantumAlg.Execution
