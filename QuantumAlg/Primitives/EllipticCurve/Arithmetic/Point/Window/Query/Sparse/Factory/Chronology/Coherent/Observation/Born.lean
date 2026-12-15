/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ColumnSum
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Same.Mask

/-! # The measured matrix of one actual effect on good branches with the same returned mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

variable {width : Nat} {R Output Reference : Register} {Mask : Type} [Fintype Mask]

private def maskedFourierAmplitude (weight : Branch width → Mask → ℂ)
    (input : BranchIndex width Reference) (frequency : Branch width) (mask : Mask) : ℂ :=
  weight frequency mask * readoutCoefficient width frequency input.1

private def RecordedFourierColumn
    (inputBasis : BranchIndex width Reference → R.Index)
    (operator : Branch width → Mask → HilbertOperator R)
    (weight : Branch width → Mask → ℂ)
    (label : Branch width → Mask → BranchIndex width Reference → R.Index)
    (input : BranchIndex width Reference) : Prop :=
  ∀ frequency mask, RecordedColumn (operator frequency mask) (inputBasis input)
    (label frequency mask input) (maskedFourierAmplitude weight input frequency mask)

private def maskedFourierInterference (event : Branch width → Bool)
    (weight : Branch width → Mask → ℂ)
    (label : Branch width → Mask → BranchIndex width Reference → R.Index)
    (left right : BranchIndex width Reference) : ℂ :=
  ∑ frequency : Branch width, ∑ mask : Mask,
    if event frequency = true ∧ label frequency mask left = label frequency mask right then
      star (maskedFourierAmplitude weight left frequency mask) *
        maskedFourierAmplitude weight right frequency mask else 0

section RecordedFourierEntry

variable (event : Branch width → Bool) (effect : Effect R)
  (inputBasis : BranchIndex width Reference → R.Index)
  (left right : BranchIndex width Reference)
  (operator : Branch width → Mask → HilbertOperator R)
  (weight : Branch width → Mask → ℂ)
  (label : Branch width → Mask → BranchIndex width Reference → R.Index)

private lemma recorded_fourier_matrix_entry
    (matrix : effect.matrix = ∑ frequency : Branch width, ∑ mask : Mask,
      (operator frequency mask).conjTranspose *
        (recordEventEffect R event frequency).matrix *
        operator frequency mask)
    (leftColumn : RecordedFourierColumn inputBasis operator weight label left)
    (rightColumn : RecordedFourierColumn inputBasis operator weight label right) :
    effect.matrix (inputBasis left) (inputBasis right) =
      maskedFourierInterference event weight label left right := by
  let leftOutput := fun frequency mask => label frequency mask left
  let rightOutput := fun frequency mask => label frequency mask right
  let leftPhase := maskedFourierAmplitude weight left
  let rightPhase := maskedFourierAmplitude weight right
  have recorded := recorded_event_column_sum (Classical.decEq R.Index) effect event operator
    matrix (inputBasis left) (inputBasis right) leftOutput rightOutput leftPhase rightPhase
    leftColumn rightColumn
  delta maskedFourierInterference
  refine recorded.trans ?_
  apply Finset.sum_congr rfl
  intro frequency _
  apply Finset.sum_congr rfl
  intro mask _
  dsimp only [leftOutput, rightOutput, leftPhase, rightPhase]
  exact ite_decisions_irrel _ _ _ _

end RecordedFourierEntry

private lemma normalized_masked_fourier_interference
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (weight : Branch width → Mask → ℂ)
    (label : Branch width → Mask → BranchIndex width Reference → R.Index)
    (left right : BranchIndex width Reference)
    (normal : ∀ frequency, ∑ mask, ‖weight frequency mask‖ ^ 2 = 1)
    (sameLabels : ∀ frequency mask, event frequency = true →
      (label frequency mask left = label frequency mask right ↔
        evaluate left.1 = evaluate right.1 ∧ left.2 = right.2)) :
    maskedFourierInterference event weight label left right =
      (branchEffect width Output evaluate event Reference).matrix left right := by
  have normalized := same_mask_fourier_cross evaluate event weight label left right
    normal sameLabels
  delta maskedFourierInterference maskedFourierAmplitude
  refine Eq.trans ?_ normalized
  apply Finset.sum_congr rfl
  intro frequency _
  apply Finset.sum_congr rfl
  intro mask _
  exact ite_decisions_irrel _ _ _ _

private lemma same_mask_pullback_matrix
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (effect : Effect R)
    (inputBasis : BranchIndex width Reference → R.Index) (left right : BranchIndex width Reference)
    (operator : Branch width → Mask → HilbertOperator R)
    (weight : Branch width → Mask → ℂ)
    (label : Branch width → Mask → BranchIndex width Reference → R.Index)
    (matrix : effect.matrix = ∑ frequency : Branch width, ∑ mask : Mask,
      (operator frequency mask).conjTranspose *
        (recordEventEffect R event frequency).matrix *
        operator frequency mask)
    (leftColumn : RecordedFourierColumn inputBasis operator weight label left)
    (rightColumn : RecordedFourierColumn inputBasis operator weight label right)
    (normal : ∀ frequency, ∑ mask, ‖weight frequency mask‖ ^ 2 = 1)
    (sameLabels : ∀ frequency mask, event frequency = true →
      (label frequency mask left = label frequency mask right ↔
        evaluate left.1 = evaluate right.1 ∧ left.2 = right.2)) :
    effect.matrix (inputBasis left) (inputBasis right) =
      (branchEffect width Output evaluate event Reference).matrix left right := by
  have observed := recorded_fourier_matrix_entry event effect inputBasis left right operator
    weight label matrix leftColumn rightColumn
  have exactSum := normalized_masked_fourier_interference evaluate event weight label left right
    normal sameLabels
  exact observed.trans exactSum

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
