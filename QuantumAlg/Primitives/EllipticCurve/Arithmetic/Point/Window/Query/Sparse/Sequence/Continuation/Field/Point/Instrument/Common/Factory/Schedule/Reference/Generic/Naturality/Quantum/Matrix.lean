/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Execution.Instrument.Reference
import all QuantumAlg.Core.Measure.Instrument

/-! # Local operations commute with a unitary on the external reference -/

namespace QuantumAlg

noncomputable section

attribute [local instance] Classical.decEq

namespace DensityOperator

/-- A reference unitary acts on each complete local row/column block. -/
private lemma referenceUnitary_block {R Reference : Register}
    (operator : UnitaryOperator Reference) (state : DensityOperator (R.prod Reference))
    (left right : R.Index) (refLeft refRight : Reference.Index) :
    (applyUnitary (UnitaryOperator.prodTensor (1 : UnitaryOperator R) operator) state).matrix
      (left, refLeft) (right, refRight) =
    ((operator : HilbertOperator Reference) *
      state.matrix.submatrix (fun i => (left, i)) (fun j => (right, j)) *
      (operator : HilbertOperator Reference).conjTranspose) refLeft refRight := by
  simp only [applyUnitary_matrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    UnitaryOperator.prodTensor_apply]
  change (∑ b : R.Index × Reference.Index,
    (∑ a : R.Index × Reference.Index,
      ((1 : HilbertOperator R) left a.1 * operator refLeft a.2) * state.matrix a b) *
      star ((1 : HilbertOperator R) right b.1 * operator refRight b.2)) = _
  simp [Fintype.sum_prod_type, Matrix.one_apply, apply_ite]

/-- Actual local unitary conjugation commutes with conjugation on the external reference. -/
private lemma local_reference_unitary {R Reference : Register}
    (localOperator : UnitaryOperator R) (reference : UnitaryOperator Reference)
    (state : DensityOperator (R.prod Reference)) :
    applyUnitary (UnitaryOperator.prodTensor localOperator (1 : UnitaryOperator Reference))
        (applyUnitary (UnitaryOperator.prodTensor (1 : UnitaryOperator R) reference) state) =
      applyUnitary (UnitaryOperator.prodTensor (1 : UnitaryOperator R) reference)
        (applyUnitary
          (UnitaryOperator.prodTensor localOperator (1 : UnitaryOperator Reference)) state) := by
  have localMatrix :
      (UnitaryOperator.prodTensor localOperator (1 : UnitaryOperator Reference) :
        HilbertOperator (R.prod Reference)) =
      Execution.Instrument.referenceLift Reference (localOperator : HilbertOperator R) := by
    ext row column
    simp only [UnitaryOperator.prodTensor_apply, Execution.Instrument.referenceLift]
    change localOperator row.1 column.1 * (1 : HilbertOperator Reference) row.2 column.2 = _
    simp only [Matrix.one_apply]
  have referenceMatrix :
      (UnitaryOperator.prodTensor (1 : UnitaryOperator R) reference :
        HilbertOperator (R.prod Reference)) =
      Execution.Instrument.referenceAction R (reference : HilbertOperator Reference) := by
    ext row column
    simp only [UnitaryOperator.prodTensor_apply, Execution.Instrument.referenceAction]
    change (1 : HilbertOperator R) row.1 column.1 * reference row.2 column.2 = _
    simp only [Matrix.one_apply]
  apply DensityOperator.ext
  simp only [applyUnitary_matrix]
  rw [localMatrix, referenceMatrix]
  exact Execution.Instrument.reference_conjugation _ _ _

/-- Every actual local measurement branch commutes with the full reference unitary. -/
private lemma local_measurement_reference_unitary
    {R Reference : Register} {Outcome : Type} [DecidableEq Outcome]
    (readout : R.Index → Outcome) (outcome : Outcome)
    (reference : UnitaryOperator Reference) (state : DensityOperator (R.prod Reference)) :
    ZMeasurement.branch (R := R.prod Reference) (fun basis => readout basis.1) outcome
        (applyUnitary (UnitaryOperator.prodTensor (1 : UnitaryOperator R) reference) state) =
      applyUnitary (UnitaryOperator.prodTensor (1 : UnitaryOperator R) reference)
        (ZMeasurement.branch (R := R.prod Reference)
          (fun basis => readout basis.1) outcome state) := by
  apply DensityOperator.ext
  ext row column
  rcases row with ⟨left, refLeft⟩
  rcases column with ⟨right, refRight⟩
  simp only [ZMeasurement.branch_matrix, referenceUnitary_block]
  by_cases selected : readout left = outcome ∧ readout right = outcome
  · simp only [selected, and_self, ite_true, Matrix.mul_apply, Matrix.submatrix_apply,
      ZMeasurement.branch_matrix]
  · simp only [selected, ite_false, Matrix.mul_apply, Matrix.submatrix_apply,
      ZMeasurement.branch_matrix, mul_zero, zero_mul, Finset.sum_const_zero]

end DensityOperator

namespace ExecutionState

/-- An actual record-selected local unitary retains the full external-reference action. -/
lemma local_reference_unitary {C : Type} [Fintype C] {R Reference : Register}
    (state : ExecutionState C (R.prod Reference)) (program : C → UnitaryOperator R)
    (reference : UnitaryOperator Reference) :
    (state.applyUnitary (fun _ =>
      UnitaryOperator.prodTensor (1 : UnitaryOperator R) reference)).applyUnitary
        (fun value => UnitaryOperator.prodTensor (program value) (1 : UnitaryOperator Reference)) =
      (state.applyUnitary (fun value =>
        UnitaryOperator.prodTensor (program value) (1 : UnitaryOperator Reference))).applyUnitary
          (fun _ => UnitaryOperator.prodTensor (1 : UnitaryOperator R) reference) := by
  apply ExecutionState.ext
  intro value
  simp only [applyUnitary_block]
  exact DensityOperator.local_reference_unitary (program value) reference (state.block value)

/-- Every retained actual measurement outcome keeps the same reference action. -/
lemma local_measurement_reference_unitary
    {C Outcome : Type} [Fintype C] [Fintype Outcome] [DecidableEq Outcome]
    {R Reference : Register} (state : ExecutionState C (R.prod Reference))
    (readout : R.Index → Outcome) (reference : UnitaryOperator Reference) :
    (state.applyUnitary (fun _ =>
      UnitaryOperator.prodTensor (1 : UnitaryOperator R) reference)).measureZ
        (fun basis => readout basis.1) =
      (state.measureZ (fun basis => readout basis.1)).applyUnitary
        (fun _ => UnitaryOperator.prodTensor (1 : UnitaryOperator R) reference) := by
  apply ExecutionState.ext
  rintro ⟨value, outcome⟩
  simp only [measureZ_block, applyUnitary_block]
  exact DensityOperator.local_measurement_reference_unitary readout outcome reference
    (state.block value)

end ExecutionState

end

end QuantumAlg
