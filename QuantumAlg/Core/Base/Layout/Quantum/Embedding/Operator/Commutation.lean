/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Base.Layout.Quantum.Append.Embedding.Entries
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Append
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Composition
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Operator
import all QuantumAlg.Core.Base.Tensor.Certified

/-! # Unitaries on disjoint physical selections commute in the full layout -/

namespace QuantumAlg.QuantumLayout.Embedding

open scoped Kronecker

noncomputable section

private lemma product_sides_commute {Left Right : Register}
    (first : UnitaryOperator Left) (second : UnitaryOperator Right) :
    UnitaryOperator.prodTensor first (1 : UnitaryOperator Right) *
        UnitaryOperator.prodTensor (1 : UnitaryOperator Left) second =
      UnitaryOperator.prodTensor (1 : UnitaryOperator Left) second *
        UnitaryOperator.prodTensor first (1 : UnitaryOperator Right) := by
  apply Subtype.ext
  change
    ((first : HilbertOperator Left) ⊗ₖ (1 : HilbertOperator Right)) *
        ((1 : HilbertOperator Left) ⊗ₖ (second : HilbertOperator Right)) =
      ((1 : HilbertOperator Left) ⊗ₖ (second : HilbertOperator Right)) *
        ((first : HilbertOperator Left) ⊗ₖ (1 : HilbertOperator Right))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

private lemma append_lifts_commute {leftCount rightCount : Nat}
    (left : QuantumLayout leftCount) (right : QuantumLayout rightCount)
    (separate : List.Disjoint left.identities right.identities)
    (first : UnitaryOperator left.register) (second : UnitaryOperator right.register) :
    (appendLeftEmbedding left right separate).liftOperator first *
        (appendRightEmbedding left right separate).liftOperator second =
      (appendRightEmbedding left right separate).liftOperator second *
        (appendLeftEmbedding left right separate).liftOperator first := by
  let coordinates := (appendBasisEquiv left right separate).symm
  have placedLeft :
      (appendLeftEmbedding left right separate).liftOperator first =
        UnitaryOperator.reindex coordinates
          (UnitaryOperator.prodTensor first (1 : UnitaryOperator right.register)) := by
    apply Subtype.ext
    ext row column
    rw [appendLeftEmbedding_lift_entry]
    change _ = UnitaryOperator.prodTensor first (1 : UnitaryOperator right.register)
      (appendBasisEquiv left right separate row) (appendBasisEquiv left right separate column)
    rw [UnitaryOperator.unitaryOperator_prodTensor_apply]
    rfl
  have placedRight :
      (appendRightEmbedding left right separate).liftOperator second =
        UnitaryOperator.reindex coordinates
          (UnitaryOperator.prodTensor (1 : UnitaryOperator left.register) second) := by
    apply Subtype.ext
    ext row column
    rw [appendRightEmbedding_lift_entry]
    change _ = UnitaryOperator.prodTensor (1 : UnitaryOperator left.register) second
      (appendBasisEquiv left right separate row) (appendBasisEquiv left right separate column)
    rw [UnitaryOperator.unitaryOperator_prodTensor_apply]
    exact mul_comm _ _
  rw [placedLeft, placedRight, ← UnitaryOperator.unitaryOperator_reindex_mul,
    ← UnitaryOperator.unitaryOperator_reindex_mul, product_sides_commute]

/-- Full-layout placement preserves commutation for genuinely disjoint physical supports. -/
lemma liftOperator_commute_of_disjoint {leftCount rightCount ambientCount : Nat}
    {left : QuantumLayout leftCount} {right : QuantumLayout rightCount}
    {ambient : QuantumLayout ambientCount}
    (firstPlacement : Embedding left ambient) (secondPlacement : Embedding right ambient)
    (separate : Disjoint firstPlacement.selection secondPlacement.selection)
    (first : UnitaryOperator left.register) (second : UnitaryOperator right.register) :
    Commute (firstPlacement.liftOperator first) (secondPlacement.liftOperator second) := by
  let together := append firstPlacement secondPlacement separate
  have equation := congrArg together.liftOperator
    (append_lifts_commute left right
      (embedding_identities_disjoint firstPlacement secondPlacement separate) first second)
  simp only [embedding_lift_mul, embedding_lift_compose, together] at equation
  rw [embedding_append_left, embedding_append_right] at equation
  exact equation

end

end QuantumAlg.QuantumLayout.Embedding
