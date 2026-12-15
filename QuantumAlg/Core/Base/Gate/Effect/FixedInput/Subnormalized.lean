/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Gate.Effect.BasisSlice
import all QuantumAlg.Core.Base.State.Density.Vector
import all QuantumAlg.Core.Base.Tensor.Certified

/-! # The fixed physical ket preserves the unnormalized reference weight -/

namespace QuantumAlg.Effect

noncomputable section

variable {R Reference : Register}

lemma fixedKet_prodTensor_norm_le_one (label : R.Index)
    (vector : HilbertVector Reference) (bounded : ‖vector‖ ≤ 1) :
    ‖HilbertVector.prodTensor (NormalizedVector.ket (R := R) label).vec vector‖ ≤ 1 := by
  rw [HilbertVector.norm_prodTensor, (NormalizedVector.ket (R := R) label).norm_eq_one, one_mul]
  exact bounded

/-- Compress only the fixed physical ket, retaining all reference coherences and their mass. -/
lemma basisSliceEffect_weight_of_subnormalized (effect : Effect (R.prod Reference))
    (label : R.Index) (vector : HilbertVector Reference) (bounded : ‖vector‖ ≤ 1) :
    (effect.basisSliceEffect label).weight (DensityOperator.ofSubnormalizedVector vector bounded) =
      effect.weight
        (DensityOperator.ofSubnormalizedVector
          (HilbertVector.prodTensor (NormalizedVector.ket (R := R) label).vec vector)
          (fixedKet_prodTensor_norm_le_one label vector bounded)) := by
  let input := DensityOperator.ofSubnormalizedVector
    (HilbertVector.prodTensor (NormalizedVector.ket (R := R) label).vec vector)
    (fixedKet_prodTensor_norm_le_one label vector bounded)
  have factor (left right : R.Index) (refLeft refRight : Reference.Index) :
      input.matrix (left, refLeft) (right, refRight) =
        NormalizedVector.ket (R := R) label left *
          input.matrix (label, refLeft) (label, refRight) *
            star (NormalizedVector.ket (R := R) label right) := by
    simp only [input, DensityOperator.ofSubnormalizedVector_matrix,
      HilbertVector.prodTensor_apply, NormalizedVector.ket_apply]
    by_cases sameLeft : left = label <;> by_cases sameRight : right = label <;>
      simp [sameLeft, sameRight]
  have sliced : input.basisSlice label = DensityOperator.ofSubnormalizedVector vector bounded := by
    apply DensityOperator.ext
    ext left right
    simp only [input, DensityOperator.basisSlice_matrix,
      DensityOperator.ofSubnormalizedVector_matrix, HilbertVector.prodTensor_apply,
      NormalizedVector.ket_apply, ite_true, one_mul]
  exact ((weight_basisSlice_of_factor effect input label factor).trans
    (congrArg (fun state => (effect.basisSliceEffect label).weight state) sliced)).symm

end

end QuantumAlg.Effect
