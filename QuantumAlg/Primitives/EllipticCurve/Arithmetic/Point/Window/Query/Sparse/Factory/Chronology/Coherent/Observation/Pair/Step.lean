/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Base
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.PhaseColumn

/-! # A checked window advances two supported labels through every actual live record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open scoped BigOperators

noncomputable section

private lemma action_column_zero_away {R : Register} (operator : HilbertOperator R)
    (input output : R.Index) (weight : ℂ) (actual : PointColumnAction operator input output weight)
    (row : R.Index) (away : row ≠ output) :
    operator row input = 0 := by
  unfold PointColumnAction at actual
  have coordinate := congrArg (fun vector : HilbertVector R => vector row) actual
  rw [HilbertOperator.applyVec_ket, PiLp.smul_apply, smul_eq_mul,
    NormalizedVector.ket_apply, ite_eq_right away, mul_zero] at coordinate
  exact coordinate

private lemma conditioned_matrix_entry_zero {R : Register} (matrix : HilbertOperator R)
    (row column : R.Index) (condition : Prop) (decision : Decidable condition)
    (zero : matrix row column = 0) :
    (@ite (HilbertOperator R) condition decision matrix 0) row column = 0 := by
  by_cases next : condition
  · rw [ite_eq_left next]
    exact zero
  · simp only [ite_eq_right next, Matrix.zero_apply]

private lemma observed_pair_column_entry_zero {R : Register} (density : DensityOperator R)
    (operator : HilbertOperator R) (left right nextLeft nextRight row column : R.Index)
    (sources : PairRowSupport density.matrix left right)
    (first second : ℂ) (rowLeft : row ≠ nextLeft) (rowRight : row ≠ nextRight)
    (leftAction : 0 < density.mass → PointColumnAction operator left nextLeft first)
    (rightAction : 0 < density.mass → PointColumnAction operator right nextRight second) :
    (operator * density.matrix * operator.conjTranspose) row column = 0 := by
  by_cases live : 0 < density.mass
  · exact retained_pair_column_support density.matrix operator left right nextLeft nextRight
      sources (action_column_zero_away operator left nextLeft first (leftAction live))
      (action_column_zero_away operator right nextRight second (rightAction live))
      row column rowLeft rowRight
  · have empty := density.eq_zero_of_mass_eq_zero
      (le_antisymm (le_of_not_gt live) density.mass_nonneg)
    rw [empty]
    simp only [DensityOperator.zero_matrix, mul_zero, zero_mul, Matrix.zero_apply]

private lemma pair_support_matrix_sum_entry_zero {R : Register} {Original Outcome : Type}
    [Fintype Original] [Fintype Outcome]
    (term : Original → Outcome → HilbertOperator R) (row column : R.Index)
    (zero : ∀ original outcome, term original outcome row column = 0) :
    (∑ original, ∑ outcome, term original outcome) row column = 0 := by
  simp only [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun original _ =>
    Finset.sum_eq_zero fun outcome _ => zero original outcome

section AlignedPairMatrix

variable {Original Outcome Returned : Type} [Fintype Original] [Fintype Outcome] [Fintype Returned]
variable {R : Register} {state : ExecutionState Original R} {returned : ExecutionState Returned R}
variable (step : AlignedMeasuredColumn (Outcome := Outcome) state returned)

private abbrev alignedPairMatrixTerm (entry : Returned) (original : Original)
    (outcome : Outcome) : HilbertOperator R :=
  @ite (HilbertOperator R) (step.kernel.record original outcome = entry)
    (step.kernel.decide _ _)
    (step.kernel.operator original outcome * (state.block original).matrix *
      (step.kernel.operator original outcome).conjTranspose) 0

private lemma aligned_record_matrix_entry_zero
    (entry : Returned) (row column : R.Index)
    (zero : ∀ original outcome, alignedPairMatrixTerm step entry original outcome row column = 0) :
    (returned.block entry).matrix row column = 0 := by
  let blockMatrix := fun live : ExecutionState Returned R => (live.block entry).matrix
  let matrixEntry := fun matrix : HilbertOperator R => matrix row column
  have output := congrArg blockMatrix step.exactOutput
  have aligned := output.symm.trans (step.kernel.actual entry)
  have observed := congrArg matrixEntry aligned
  exact observed.trans (pair_support_matrix_sum_entry_zero
    (alignedPairMatrixTerm step entry) row column zero)

end AlignedPairMatrix

private lemma aligned_record_pair_support
    {Original Outcome Returned : Type} [Fintype Original] [Fintype Outcome] [Fintype Returned]
    {R : Register} {state : ExecutionState Original R} {returned : ExecutionState Returned R}
    (step : AlignedMeasuredColumn (Outcome := Outcome) state returned)
    (left right nextLeft nextRight : R.Index)
    (leftWeight rightWeight : Original → Outcome → ℂ)
    (sources : ∀ entry : Original, PairRowSupport (state.block entry).matrix left right)
    (first : ∀ entry outcome, 0 < (state.block entry).mass →
      PointColumnAction (step.kernel.operator entry outcome) left nextLeft
        (leftWeight entry outcome))
    (second : ∀ entry outcome, 0 < (state.block entry).mass →
      PointColumnAction (step.kernel.operator entry outcome) right nextRight
        (rightWeight entry outcome)) :
    ∀ entry : Returned, PairRowSupport (returned.block entry).matrix nextLeft nextRight := by
  intro entry row column leftAway rightAway
  refine aligned_record_matrix_entry_zero step entry row column ?_
  intro original outcome
  let decision := step.kernel.decide (step.kernel.record original outcome) entry
  let operator := step.kernel.operator original outcome
  let zero := observed_pair_column_entry_zero (state.block original) operator left right nextLeft
    nextRight row column (sources original) (leftWeight original outcome)
    (rightWeight original outcome) leftAway rightAway (first original outcome)
    (second original outcome)
  exact conditioned_matrix_entry_zero _ row column _ decision zero

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
