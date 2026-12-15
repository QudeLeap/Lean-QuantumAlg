/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Span
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Born

/-! # The original same-mask argument uses good entries of the same physical pulled effect -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open scoped BigOperators ComplexOrder

noncomputable section

attribute [local instance] Classical.decEq

private def recordedEventMatrix {R : Register} {Frequency Mask : Type}
    [Fintype Frequency] [Fintype Mask] (event : Frequency → Bool)
    (operator : Frequency → Mask → HilbertOperator R) : HilbertOperator R :=
  ∑ frequency, ∑ mask, (operator frequency mask).conjTranspose *
    (recordEventEffect R event frequency).matrix * operator frequency mask

private lemma recorded_event_matrix_positive {R : Register} {Frequency Mask : Type}
    [Fintype Frequency] [Fintype Mask] (event : Frequency → Bool)
    (operator : Frequency → Mask → HilbertOperator R) :
    (recordedEventMatrix event operator).PosSemidef := by
  unfold recordedEventMatrix
  apply Matrix.posSemidef_sum
  intro frequency _
  apply Matrix.posSemidef_sum
  intro mask _
  exact (recordEventEffect R event frequency).positive.conjTranspose_mul_mul_same _

private lemma same_mask_on_pair_span
    {width : Nat} {R Output Reference : Register} {Mask : Type} [Fintype Mask]
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (pulled : Effect R) (basis : BranchIndex width Reference → R.Index)
    (left right : BranchIndex width Reference)
    (operators : Branch width → Mask → HilbertOperator R)
    (arithmeticWeight : Branch width → Mask → ℂ)
    (labels : Branch width → Mask → BranchIndex width Reference → R.Index)
    (weight : ∀ vector : NormalizedVector R,
      (∀ index, index ≠ basis left ∧ index ≠ basis right → vector index = 0) →
      HilbertOperator.quadraticWeight pulled.matrix vector =
        HilbertOperator.quadraticWeight (recordedEventMatrix event operators) vector)
    (leftColumn : RecordedFourierColumn basis operators arithmeticWeight labels left)
    (rightColumn : RecordedFourierColumn basis operators arithmeticWeight labels right)
    (normal : ∀ frequency, ∑ mask, ‖arithmeticWeight frequency mask‖ ^ 2 = 1)
    (sameLabels : ∀ frequency mask, event frequency = true →
      (labels frequency mask left = labels frequency mask right ↔
        evaluate left.1 = evaluate right.1 ∧ left.2 = right.2)) :
    pulled.matrix (basis left) (basis right) =
      (branchEffect width Output evaluate event Reference).matrix left right := by
  let expected := recordedEventMatrix event operators
  have actual := actual_matrix_entry_from_normalized_pair_span (basis left) (basis right)
    pulled.matrix expected pulled.positive.isHermitian
    (recorded_event_matrix_positive event operators).isHermitian weight
  refine actual.trans ?_
  unfold expected recordedEventMatrix
  simp only [Matrix.sum_apply]
  refine (Finset.sum_congr rfl fun frequency _ => Finset.sum_congr rfl fun mask _ => ?_).trans
    (same_mask_fourier_cross evaluate event arithmeticWeight labels left right normal sameLabels)
  exact (event_column_cross (operators frequency mask) (event frequency)
    (basis left) (basis right) (labels frequency mask left) (labels frequency mask right)
    (maskedFourierAmplitude arithmeticWeight left frequency mask)
    (maskedFourierAmplitude arithmeticWeight right frequency mask)
    (leftColumn frequency mask) (rightColumn frequency mask)).trans (ite_decisions_irrel _ _ _ _)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
