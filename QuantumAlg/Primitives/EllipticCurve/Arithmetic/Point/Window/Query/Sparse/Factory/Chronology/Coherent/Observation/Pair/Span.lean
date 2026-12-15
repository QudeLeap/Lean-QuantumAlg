/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Matrix
import all QuantumAlg.Core.Base.Gate.Effect.Extension

/-! # Polarization of entries of the same physical observable on two supported basis vectors -/

namespace QuantumAlg.Execution

noncomputable section

open scoped BigOperators

attribute [local instance] Classical.decEq

private def basisCompression {R S : Register} (embed : S.Index → R.Index)
    (matrix : HilbertOperator R) : HilbertOperator S :=
  (Effect.extensionMatrix embed).conjTranspose * matrix * Effect.extensionMatrix embed

private lemma basis_compression_entry {R S : Register} (embed : S.Index → R.Index)
    (matrix : HilbertOperator R) (left right : S.Index) :
    basisCompression embed matrix left right = matrix (embed left) (embed right) := by
  simp [basisCompression, Effect.extensionMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_ite_eq', ite_mul, mul_ite, eq_comm]

private lemma basis_compression_hermitian {R S : Register} (embed : S.Index → R.Index)
    (matrix : HilbertOperator R) (hermitian : matrix.IsHermitian) :
    (basisCompression embed matrix).IsHermitian := by
  change matrix.conjTranspose = matrix at hermitian
  change (basisCompression embed matrix).conjTranspose = basisCompression embed matrix
  simp only [basisCompression, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hermitian]
  exact (Matrix.mul_assoc _ _ _).symm

private lemma basis_compression_apply {R S : Register} (embed : S.Index → R.Index)
    (matrix : HilbertOperator R) (vector : HilbertVector S) :
    (basisCompression embed matrix).applyVec vector =
      WithLp.toLp 2 (fun index => matrix.applyVec (Effect.extensionVector embed vector)
        (embed index)) := by
  unfold HilbertOperator.applyVec basisCompression
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Effect.extensionMatrix_mulVec]
  exact congrArg (WithLp.toLp 2)
    (Effect.extensionMatrix_conjTranspose_mulVec embed
      (matrix.applyVec (Effect.extensionVector embed vector)))

private lemma extension_inner_restriction {R S : Register} (embed : S.Index → R.Index)
    (source : HilbertVector S) (target : HilbertVector R) :
    inner ℂ (Effect.extensionVector embed source) target =
      inner ℂ source (WithLp.toLp 2 fun index => target (embed index)) := by
  classical
  unfold Effect.extensionVector
  rw [sum_inner]
  have right : inner ℂ source (WithLp.toLp 2 fun index => target (embed index)) =
      ∑ index, star (source index) * target (embed index) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [right]
  apply Finset.sum_congr rfl
  intro index _
  rw [inner_smul_left]
  change star (source index) *
    inner ℂ (EuclideanSpace.single (embed index) (1 : ℂ)) target = _
  rw [EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]

private lemma basis_compression_quadratic {R S : Register} (embed : S.Index → R.Index)
    (matrix : HilbertOperator R) (vector : HilbertVector S) :
    HilbertOperator.quadraticWeight (basisCompression embed matrix) vector =
      HilbertOperator.quadraticWeight matrix (Effect.extensionVector embed vector) := by
  unfold HilbertOperator.quadraticWeight
  rw [basis_compression_apply]
  exact congrArg Complex.re (extension_inner_restriction embed vector
    (matrix.applyVec (Effect.extensionVector embed vector))).symm

private def pairedBasis {R : Register} (left right : R.Index) : Register where
  Index := { index : R.Index // index = left ∨ index = right }
  fintype := inferInstance
  decEq := inferInstance

private lemma paired_basis_outside {R : Register} (left right : R.Index)
    (vector : HilbertVector (pairedBasis left right)) (index : R.Index)
    (outside : index ≠ left ∧ index ≠ right) :
    Effect.extensionVector (R := R) (S := pairedBasis left right) Subtype.val vector index = 0 := by
  refine (@Effect.extensionVector_apply R (pairedBasis left right) Subtype.val vector
    index).trans ?_
  apply Finset.sum_eq_zero
  intro supported _
  refine ite_eq_right ?_
  intro equal
  rcases supported.property with first | second
  · exact outside.1 (equal.symm.trans first)
  · exact outside.2 (equal.symm.trans second)

private lemma actual_matrix_entry_from_pair_span {R : Register}
    (left right : R.Index) (actual predicted : HilbertOperator R)
    (hermitian : actual.IsHermitian) (sound : predicted.IsHermitian)
    (quadratic : ∀ vector : HilbertVector R,
      (∀ index : R.Index, index ≠ left ∧ index ≠ right → vector index = 0) →
      HilbertOperator.quadraticWeight actual vector =
        HilbertOperator.quadraticWeight predicted vector) :
    actual left right = predicted left right := by
  let embed : (pairedBasis left right).Index → R.Index := Subtype.val
  have agrees := hermitian_matrix_of_quadratic_agreement
    (basisCompression embed actual) (basisCompression embed predicted)
    (basis_compression_hermitian embed actual hermitian)
    (basis_compression_hermitian embed predicted sound) (by
      intro vector
      rw [basis_compression_quadratic, basis_compression_quadratic]
      exact quadratic (Effect.extensionVector embed vector)
        (paired_basis_outside left right vector))
  let first : (pairedBasis left right).Index := ⟨left, .inl rfl⟩
  let second : (pairedBasis left right).Index := ⟨right, .inr rfl⟩
  have entries := congrFun (congrFun agrees first) second
  exact (basis_compression_entry embed actual first second).symm.trans
    (entries.trans (basis_compression_entry embed predicted first second))

private lemma actual_matrix_entry_from_normalized_pair_span {R : Register}
    (left right : R.Index) (actual predicted : HilbertOperator R)
    (hermitian : actual.IsHermitian) (sound : predicted.IsHermitian)
    (quadratic : ∀ vector : NormalizedVector R,
      (∀ index : R.Index, index ≠ left ∧ index ≠ right → vector index = 0) →
      HilbertOperator.quadraticWeight actual vector =
        HilbertOperator.quadraticWeight predicted vector) :
    actual left right = predicted left right := by
  apply actual_matrix_entry_from_pair_span left right actual predicted hermitian sound
  intro vector supported
  by_cases absent : vector = 0
  · rw [absent]
    simp only [HilbertOperator.quadraticWeight, inner_zero_left]
  · let unit : NormalizedVector R := NormalizedVector.ofNeZero vector absent
    have normalized : ∀ index : R.Index, index ≠ left ∧ index ≠ right → unit index = 0 := by
      intro index outside
      change (((‖vector‖ : ℂ)⁻¹ • vector) : HilbertVector R) index = 0
      rw [PiLp.smul_apply, supported index outside, smul_zero]
    have reconstruct := NormalizedVector.norm_smul_coe_ofNeZero vector absent
    have same := quadratic unit normalized
    calc
      _ = HilbertOperator.quadraticWeight actual ((‖vector‖ : ℂ) • unit.vec) :=
        congrArg (HilbertOperator.quadraticWeight actual) reconstruct.symm
      _ = ‖vector‖ ^ 2 * HilbertOperator.quadraticWeight actual unit.vec :=
        quadratic_real_smul actual ‖vector‖ unit.vec
      _ = ‖vector‖ ^ 2 * HilbertOperator.quadraticWeight predicted unit.vec :=
        congrArg (fun weight : ℝ => ‖vector‖ ^ 2 * weight) same
      _ = HilbertOperator.quadraticWeight predicted ((‖vector‖ : ℂ) • unit.vec) :=
        (quadratic_real_smul predicted ‖vector‖ unit.vec).symm
      _ = _ := congrArg (HilbertOperator.quadraticWeight predicted) reconstruct

end

end QuantumAlg.Execution
