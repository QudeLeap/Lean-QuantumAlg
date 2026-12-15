/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Gate.Basic
import all QuantumAlg.Core.Base.Gate.Basic
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex

/-!
# Exact actions on complete families of basis labels

A common complex coefficient in every selected matrix column determines the
action on arbitrary finite coherent sums. Repeated labels and arbitrary
amplitudes are allowed. Composition and changes of basis retain the exact
coefficient. The register may include an arbitrary external reference.
-/

@[expose] public section

namespace QuantumAlg

noncomputable section

open scoped BigOperators

namespace HilbertVector

/-- The complete coherent sum associated with a finite family of basis labels. -/
def ketFamily {R : Register} {Index : Type} [Fintype Index]
    (labels : Index → R.Index) (amplitude : Index → ℂ) : HilbertVector R :=
  ∑ index, amplitude index • (NormalizedVector.ket (R := R) (labels index)).vec

/-- Expanding a basis family retains every amplitude, including repeated labels. -/
lemma ketFamily_def {R : Register} {Index : Type} [Fintype Index]
    (labels : Index → R.Index) (amplitude : Index → ℂ) :
    ketFamily labels amplitude =
      ∑ index, amplitude index • (NormalizedVector.ket (R := R) (labels index)).vec := rfl

end HilbertVector

namespace HilbertOperator

/-- An exact common complex coefficient relates every specified input and output column. -/
def BasisAction {R : Register} {Index : Type} (operator : HilbertOperator R)
    (coefficient : ℂ) (initial final : Index → R.Index) : Prop :=
  ∀ index, HilbertOperator.applyVec (R := R) operator
      (NormalizedVector.ket (R := R) (initial index)).vec =
    coefficient • (NormalizedVector.ket (R := R) (final index)).vec

/-- Exact column actions extend to the full coherent sum without normalization assumptions. -/
lemma basisAction_coherent {R : Register} {Index : Type} [Fintype Index]
    {operator : HilbertOperator R} {coefficient : ℂ} {initial final : Index → R.Index}
    (action : BasisAction operator coefficient initial final) (amplitude : Index → ℂ) :
    HilbertOperator.applyVec (R := R) operator (HilbertVector.ketFamily initial amplitude) =
      coefficient • HilbertVector.ketFamily final amplitude := by
  unfold HilbertVector.ketFamily
  rw [applyVec_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [applyVec_smul, action index]
  exact smul_comm _ _ _

/-- Two actual column actions compose through the same complete intermediate labels. -/
lemma basisAction_seq {R : Register} {Index : Type}
    {first second : HilbertOperator R} {firstCoefficient secondCoefficient : ℂ}
    {initial middle final : Index → R.Index}
    (firstAction : BasisAction first firstCoefficient initial middle)
    (secondAction : BasisAction second secondCoefficient middle final) :
    BasisAction (second * first) (firstCoefficient * secondCoefficient) initial final := by
  intro index
  rw [mul_applyVec, firstAction index, applyVec_smul, secondAction index, smul_smul]

private lemma vector_reindex_smul {R S : Register} (basis : R.Index ≃ S.Index)
    (coefficient : ℂ) (state : HilbertVector R) :
    HilbertVector.reindex basis (coefficient • state) =
      coefficient • HilbertVector.reindex basis state := by
  apply WithLp.ofLp_injective
  funext index
  rfl

private lemma matrix_reindex_applyVec {R S : Register} (basis : R.Index ≃ S.Index)
    (operator : HilbertOperator R) (state : HilbertVector R) :
    HilbertOperator.applyVec (R := S) (Matrix.reindex basis basis operator)
        (HilbertVector.reindex basis state) =
      HilbertVector.reindex basis (HilbertOperator.applyVec (R := R) operator state) := by
  apply WithLp.ofLp_injective
  funext output
  simp only [applyVec_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    HilbertVector.reindex_apply]
  rw [← Equiv.sum_comp basis
    (fun input => operator (basis.symm output) (basis.symm input) * state (basis.symm input))]
  simp only [Equiv.symm_apply_apply]

/-- A common basis change transports the operator and every complete column with exact phase. -/
lemma basisAction_reindex {R S : Register} {Index : Type} (basis : R.Index ≃ S.Index)
    {operator : HilbertOperator R} {coefficient : ℂ} {initial final : Index → R.Index}
    (action : BasisAction operator coefficient initial final) :
    BasisAction (Matrix.reindex basis basis operator : HilbertOperator S) coefficient
      (fun index => basis (initial index)) (fun index => basis (final index)) := by
  intro index
  have transported := matrix_reindex_applyVec basis operator
    (NormalizedVector.ket (R := R) (initial index)).vec
  simpa only [HilbertVector.reindex_ket, vector_reindex_smul] using
    transported.trans (congrArg (HilbertVector.reindex basis) (action index))

/-- Pull back an exact column family while retaining its original input labels. -/
lemma basisAction_pullback {R S : Register} {Index : Type} (basis : R.Index ≃ S.Index)
    {operator : HilbertOperator S} {coefficient : ℂ}
    {initial : Index → R.Index} {final : Index → S.Index}
    (action : BasisAction operator coefficient (fun index => basis (initial index)) final) :
    BasisAction (Matrix.reindex basis.symm basis.symm operator : HilbertOperator R) coefficient
      initial (fun index => basis.symm (final index)) := by
  have transported := basisAction_reindex basis.symm action
  intro index
  simpa only [Equiv.symm_apply_apply] using transported index

end HilbertOperator

end

end QuantumAlg
