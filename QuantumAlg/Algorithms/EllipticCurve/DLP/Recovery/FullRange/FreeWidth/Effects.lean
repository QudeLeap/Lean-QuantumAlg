/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.FullRange.Geometry
import all QuantumAlg.Core.Base.Gate.Effect.Embedding
import all QuantumAlg.Core.Base.Gate.Effect.Extension
import all QuantumAlg.Core.Base.Gate.Effect.Unitary
import all QuantumAlg.Core.Execution.Measurement.Effect
import all QuantumAlg.Primitives.QFT.Mathematics
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Effects

/-!
# Complete finite-output ideal Fourier experiments at a free physical width

The evaluation map names a finite mathematical output basis. It need not be
injective: both full physical source labels and every Reference coordinate are
retained by the oracle embedding. No known-order width or executable circuit is
selected by this mathematical construction.
-/

namespace QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

open scoped BigOperators ComplexOrder

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma extension_inner_right {R S : Register} (embedding : S.Index → R.Index)
    (vector : HilbertVector S) (other : HilbertVector R) :
    inner ℂ (Effect.extensionVector embedding vector) other =
      inner ℂ vector (WithLp.toLp 2 (fun index => other (embedding index))) := by
  classical
  simp only [Effect.extensionVector, sum_inner, inner_smul_left]
  simp [PiLp.inner_apply, RCLike.inner_apply, NormalizedVector.ket_apply, mul_comm]

private lemma compress_weight_subnormalized {R S : Register}
    (embedding : S.Index → R.Index) (injective : Function.Injective embedding)
    (effect : Effect R) (vector : HilbertVector S) (bounded : ‖vector‖ ≤ 1) :
    (Effect.compress embedding injective effect).weight
        (DensityOperator.ofSubnormalizedVector vector bounded) =
      effect.weight (DensityOperator.ofSubnormalizedVector
        (Effect.extensionVector embedding vector)
        (by rw [Effect.norm_extensionVector embedding injective]; exact bounded)) := by
  rw [Effect.weight_ofSubnormalizedVector, Effect.weight_ofSubnormalizedVector]
  unfold HilbertOperator.quadraticWeight
  rw [Effect.compress_matrix, Effect.submatrix_applyVec]
  exact congrArg Complex.re (extension_inner_right embedding vector
    (effect.matrix.applyVec (Effect.extensionVector embedding vector))).symm

/-- Oracle extension and Fourier conjugation preserve the complete coherent weight. -/
lemma branchEffect_weight (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (Reference : Register)
    (vector : HilbertVector ((Geometry.branchRegister width).prod Reference))
    (bounded : ‖vector‖ ≤ 1) :
    (branchEffect width Output evaluate event Reference).weight
        (DensityOperator.ofSubnormalizedVector vector bounded) =
      (readoutEffect width Output event Reference).weight
        (DensityOperator.applyUnitary (readoutOperator width Output Reference)
          (DensityOperator.ofSubnormalizedVector
            (Effect.extensionVector (oracleEmbedding width Output evaluate Reference) vector)
            (by
              rw [Effect.norm_extensionVector _
                (oracleEmbedding_injective width Output evaluate Reference)]
              exact bounded))) := by
  unfold branchEffect
  rw [compress_weight_subnormalized, Effect.weight_pullbackUnitary]

/-- The event's weight sums all output and Reference coordinates, without truncation. -/
lemma readoutEffect_weight_subnormalized (width : Nat) (Output : Register)
    (event : Branch width → Bool) (Reference : Register)
    (state : HilbertVector (outputRegister width Output Reference)) (bounded : ‖state‖ ≤ 1) :
    (readoutEffect width Output event Reference).weight
        (DensityOperator.ofSubnormalizedVector state bounded) =
      ∑ output, if readoutEvent width Output event Reference output = true then
        ‖state output‖ ^ 2 else 0 := by
  have sameDecision : instDecidableEqBool = Classical.decEq Bool := Subsingleton.elim _ _
  rw [sameDecision]
  simp only [Effect.weight, readoutEffect, ZMeasurement.projector, Matrix.diagonal_mul,
    Matrix.trace, Matrix.diag, DensityOperator.ofSubnormalizedVector_matrix,
    ite_mul, one_mul, zero_mul]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro output _
  split_ifs
  · simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] using
      Complex.normSq_eq_norm_sq (state output)
  · rfl

lemma readoutEffect_weight_pure (width : Nat) (Output : Register)
    (event : Branch width → Bool) (Reference : Register)
    (state : NormalizedVector (outputRegister width Output Reference)) :
    (readoutEffect width Output event Reference).weight (DensityOperator.ofPure state) =
      ∑ output, if readoutEvent width Output event Reference output = true then
        ‖state output‖ ^ 2 else 0 := by
  simpa only [DensityOperator.ofSubnormalizedVector_of_normalized] using
    readoutEffect_weight_subnormalized width Output event Reference state.vec
      (by rw [state.norm_eq_one])

end

end QuantumAlg.EllipticCurve.FullRange.FreeWidth
