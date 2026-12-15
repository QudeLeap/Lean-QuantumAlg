/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.ZeroRecord

/-! # Pair-supported densities pass through the same actual measured columns and reset support -/

namespace QuantumAlg.Execution

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

private def PairRowSupport {R : Register} (matrix : HilbertOperator R)
    (left right : R.Index) : Prop :=
  ∀ row column, row ≠ left → row ≠ right → matrix row column = 0

private lemma pure_pair_row_support {R : Register} (vector : NormalizedVector R)
    (left right : R.Index)
    (support : ∀ row, row ≠ left ∧ row ≠ right → vector row = 0) :
    PairRowSupport (DensityOperator.ofPure vector).matrix left right := by
  intro row column notLeft notRight
  rw [DensityOperator.ofPure_matrix, support row ⟨notLeft, notRight⟩, zero_mul]

private lemma singleton_pair_row_support {C : Type} [Fintype C] {R : Register}
    (decision : DecidableEq C) (original : C) (vector : NormalizedVector R)
    (left right : R.Index)
    (support : ∀ row, row ≠ left ∧ row ≠ right → vector row = 0) (returned : C) :
    PairRowSupport ((@ExecutionState.ofValue C _ R decision original
      (DensityOperator.ofPure vector)).block returned).matrix left right := by
  by_cases present : returned = original
  · rw [ExecutionState.ofValue_block, ite_eq_left present]
    exact pure_pair_row_support vector left right support
  · rw [ExecutionState.ofValue_block, ite_eq_right present]
    intro row column _ _
    simp only [DensityOperator.zero_matrix, Matrix.zero_apply]

private lemma positive_singleton_record_eq {C : Type} [Fintype C] {R : Register}
    (decision : DecidableEq C) (original returned : C) (density : DensityOperator R)
    (positive : 0 <
      ((@ExecutionState.ofValue C _ R decision original density).block returned).mass) :
    returned = original := by
  by_contra different
  rw [ExecutionState.ofValue_block, ite_eq_right different, DensityOperator.zero_mass] at positive
  exact (lt_irrefl 0) positive

private lemma retained_pair_column_support {R : Register}
    (matrix operator : HilbertOperator R) (left right outLeft outRight : R.Index)
    (support : PairRowSupport matrix left right)
    (leftColumn : ∀ row, row ≠ outLeft → operator row left = 0)
    (rightColumn : ∀ row, row ≠ outRight → operator row right = 0) :
    PairRowSupport (operator * matrix * operator.conjTranspose) outLeft outRight := by
  intro row column notLeft notRight
  have zero intermediate : (operator * matrix) row intermediate = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro original _
    by_cases first : original = left
    · subst original
      rw [leftColumn row notLeft, zero_mul]
    · by_cases last : original = right
      · subst original
        rw [rightColumn row notRight, zero_mul]
      · rw [support original intermediate first last, mul_zero]
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro intermediate _
  rw [zero intermediate, zero_mul]

private lemma pair_states_have_wire_support {ctx : RuntimeCtx .quantum}
    {Reference : Register} {Record : Type} [Fintype Record]
    (state : State ctx Reference Record)
    (left right : (ctx.register.prod Reference).Index) (wire : Fin ctx.systemCount)
    (value : Fin (ctx.quantumLayout.wire wire).dimension)
    (leftValue : left.1 wire = value) (rightValue : right.1 wire = value)
    (support : ∀ entry, PairRowSupport (state.block entry).matrix left right) :
    QuditShift.WireSupported wire value state := by
  intro entry first last refFirst refLast different
  have absentLeft : (first, refFirst) ≠ left := by
    intro equal
    exact different ((congrArg (fun basis => basis.1 wire) equal).trans leftValue)
  have absentRight : (first, refFirst) ≠ right := by
    intro equal
    exact different ((congrArg (fun basis => basis.1 wire) equal).trans rightValue)
  exact support entry (first, refFirst) (last, refLast) absentLeft absentRight

private lemma recorded_pair_row_support
    {Original Outcome Returned : Type} [Fintype Original] [Fintype Outcome]
    [Fintype Returned] [DecidableEq Returned] {R : Register}
    (initial : ExecutionState Original R) (output : ExecutionState Returned R)
    (record : Original → Outcome → Returned)
    (operator : Original → Outcome → HilbertOperator R)
    (left right : Original → R.Index) (afterLeft afterRight : Returned → R.Index)
    (carry : ∀ result, (output.block result).matrix = ∑ source, ∑ outcome,
      if record source outcome = result then
        operator source outcome * (initial.block source).matrix *
          (operator source outcome).conjTranspose else 0)
    (supported : ∀ source, PairRowSupport (initial.block source).matrix
      (left source) (right source))
    (leftColumn : ∀ source outcome row, row ≠ afterLeft (record source outcome) →
      operator source outcome row (left source) = 0)
    (rightColumn : ∀ source outcome row, row ≠ afterRight (record source outcome) →
      operator source outcome row (right source) = 0)
    (result : Returned) :
    PairRowSupport (output.block result).matrix (afterLeft result) (afterRight result) := by
  intro row column notLeft notRight
  rw [carry, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun source _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun outcome _ => ?_
  by_cases found : record source outcome = result
  · rw [ite_eq_left found]
    have stays := retained_pair_column_support (initial.block source).matrix
      (operator source outcome) (left source) (right source)
      (afterLeft (record source outcome)) (afterRight (record source outcome))
      (supported source) (leftColumn source outcome) (rightColumn source outcome)
    exact stays row column
      (fun same => notLeft (same.trans (congrArg afterLeft found)))
      (fun same => notRight (same.trans (congrArg afterRight found)))
  · simp only [ite_eq_right found, Matrix.zero_apply]

end

end QuantumAlg.Execution
