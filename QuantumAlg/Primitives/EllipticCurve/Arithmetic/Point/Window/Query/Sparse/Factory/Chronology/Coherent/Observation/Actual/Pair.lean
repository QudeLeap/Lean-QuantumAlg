/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.ByTest
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Born

/-! # A pair of good physical columns agrees with the source observable on its own records -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

private lemma same_mask_recorded_entry {width : Nat} {R Output Reference : Register}
    {Mask : Type} [Fintype Mask]
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index)
    (left right : BranchIndex width Reference)
    (operators : Branch width → Mask → HilbertOperator R)
    (arithmetic : Branch width → Mask → ℂ)
    (labels : Branch width → Mask → BranchIndex width Reference → R.Index)
    (leftColumn : RecordedFourierColumn basis operators arithmetic labels left)
    (rightColumn : RecordedFourierColumn basis operators arithmetic labels right)
    (normal : ∀ frequency, ∑ mask, ‖arithmetic frequency mask‖ ^ 2 = 1)
    (same : ∀ frequency mask, event frequency = true →
      (labels frequency mask left = labels frequency mask right ↔
        evaluate left.1 = evaluate right.1 ∧ left.2 = right.2)) :
    (recordedEventMatrix event operators) (basis left) (basis right) =
      (branchEffect width Output evaluate event Reference).matrix left right := by
  unfold recordedEventMatrix
  simp only [Matrix.sum_apply]
  refine (Finset.sum_congr rfl fun frequency _ => Finset.sum_congr rfl fun mask _ => ?_).trans
    (same_mask_fourier_cross evaluate event arithmetic labels left right normal same)
  exact (event_column_cross (operators frequency mask) (event frequency)
    (basis left) (basis right) (labels frequency mask left) (labels frequency mask right)
    (maskedFourierAmplitude arithmetic left frequency mask)
    (maskedFourierAmplitude arithmetic right frequency mask)
    (leftColumn frequency mask) (rightColumn frequency mask)).trans (ite_decisions_irrel _ _ _ _)

private structure ActualPairTest {width : Nat} {R Output Reference : Register}
    (Mask : Type) [Fintype Mask]
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index) (left right : BranchIndex width Reference)
    (physical : Effect R) (test : NormalizedVector R) where
  operator : Branch width → Mask → HilbertOperator R
  arithmetic : Branch width → Mask → ℂ
  label : Branch width → Mask → BranchIndex width Reference → R.Index
  weight : HilbertOperator.quadraticWeight physical.matrix test =
    HilbertOperator.quadraticWeight (recordedEventMatrix event operator) test
  columns : ∀ row, row = left ∨ row = right →
    RecordedFourierColumn basis operator arithmetic label row
  normalized : ∀ frequency, ∑ mask, ‖arithmetic frequency mask‖ ^ 2 = 1
  fiber : ∀ row column, (row = left ∨ row = right) → (column = left ∨ column = right) →
    ∀ frequency mask, event frequency = true →
      (label frequency mask row = label frequency mask column ↔
        evaluate row.1 = evaluate column.1 ∧ row.2 = column.2)

private lemma actual_same_mask_entry_by_tests {width : Nat} {R Output Reference : Register}
    {Mask : Type} [Fintype Mask]
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index) (injective : Function.Injective basis)
    (left right : BranchIndex width Reference) (physical : Effect R)
    (real : ∀ test : NormalizedVector R,
      (∀ row, row ≠ basis left ∧ row ≠ basis right → test row = 0) →
      ActualPairTest Mask evaluate event basis left right physical test) :
    physical.matrix (basis left) (basis right) =
      (branchEffect width Output evaluate event Reference).matrix left right := by
  let ideal := branchEffect width Output evaluate event Reference
  let predicted : Effect R := Effect.extend basis injective ideal
  have same := actual_pair_entry_of_same_test_weights (basis left) (basis right)
    physical predicted (by
      intro test supported
      let actual := real test supported
      refine ⟨recordedEventMatrix event actual.operator, actual.weight, ?_⟩
      intro row column rowMem columnMem
      have pick : ∀ index, (index = basis left ∨ index = basis right) →
          ∃ label, basis label = index ∧ (label = left ∨ label = right) := by
        intro index membership
        rcases membership with first | last
        · exact ⟨left, first.symm, Or.inl rfl⟩
        · exact ⟨right, last.symm, Or.inr rfl⟩
      obtain ⟨first, rfl, firstMem⟩ := pick row rowMem
      obtain ⟨last, rfl, lastMem⟩ := pick column columnMem
      have certified := same_mask_recorded_entry evaluate event basis first last actual.operator
        actual.arithmetic actual.label (actual.columns first firstMem)
        (actual.columns last lastMem) actual.normalized (actual.fiber first last firstMem lastMem)
      exact certified.trans (Effect.extend_matrix_image basis injective ideal first last).symm)
  exact same.trans (Effect.extend_matrix_image basis injective ideal left right)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
