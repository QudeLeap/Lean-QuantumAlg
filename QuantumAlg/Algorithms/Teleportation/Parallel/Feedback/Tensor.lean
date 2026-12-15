/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Execution
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Base.Tensor.Certified

/-!
# Exact tensor matrices of the existing physical correction branches

The two union placements refer to the same original complementary systems.
Their actual lifted matrices therefore form the tensor product in the left
view's exact coordinates. This is a full complex matrix identity, including
all phases and off-diagonal entries; no input product-state condition is used.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution Gate.ClassicalMask
open scoped Kronecker

noncomputable section

private lemma prodTensor_mul {Left Right : Register}
    (firstLeft secondLeft : UnitaryOperator Left)
    (firstRight secondRight : UnitaryOperator Right) :
    UnitaryOperator.prodTensor firstLeft firstRight *
        UnitaryOperator.prodTensor secondLeft secondRight =
      UnitaryOperator.prodTensor (firstLeft * secondLeft) (firstRight * secondRight) := by
  apply Subtype.ext
  change ((firstLeft : HilbertOperator Left) ⊗ₖ (firstRight : HilbertOperator Right)) *
      ((secondLeft : HilbertOperator Left) ⊗ₖ (secondRight : HilbertOperator Right)) =
    ((firstLeft : HilbertOperator Left) * (secondLeft : HilbertOperator Left)) ⊗ₖ
      ((firstRight : HilbertOperator Right) * (secondRight : HilbertOperator Right))
  exact (Matrix.mul_kronecker_mul _ _ _ _).symm

private lemma right_lift {left right : RuntimeCtx .quantum}
    (separate : RuntimeCtx.StorageDisjoint left right) (operator : UnitaryOperator right.register) :
    Tree.liftSelectedOperator (ContextEmbedding.alongUnionRight left right separate) operator =
      UnitaryOperator.reindex (ContextEmbedding.alongUnion left right separate).basis.symm
        (UnitaryOperator.prodTensor (1 : UnitaryOperator left.register) operator) := by
  apply Subtype.ext
  funext row column
  change operator
      ((ContextEmbedding.alongUnionRight left right separate).basis row).1
      ((ContextEmbedding.alongUnionRight left right separate).basis column).1 *
        (1 : HilbertOperator left.register)
          ((ContextEmbedding.alongUnionRight left right separate).basis row).2
          ((ContextEmbedding.alongUnionRight left right separate).basis column).2 =
    (1 : HilbertOperator left.register)
        ((ContextEmbedding.alongUnion left right separate).basis row).1
        ((ContextEmbedding.alongUnion left right separate).basis column).1 *
      operator ((ContextEmbedding.alongUnion left right separate).basis row).2
        ((ContextEmbedding.alongUnion left right separate).basis column).2
  rw [ContextEmbedding.contextEmbedding_union_basis_swap_value,
    ContextEmbedding.contextEmbedding_union_basis_swap_value]
  exact mul_comm _ _

private lemma reindex_prod_mul {Left Right Ambient : Register}
    (basis : (Left.prod Right).Index ≃ Ambient.Index)
    (first : UnitaryOperator Left) (second : UnitaryOperator Right) :
    UnitaryOperator.reindex basis (UnitaryOperator.prodTensor 1 second) *
        UnitaryOperator.reindex basis (UnitaryOperator.prodTensor first 1) =
      UnitaryOperator.reindex basis (UnitaryOperator.prodTensor first second) := by
  rw [← UnitaryOperator.unitaryOperator_reindex_mul, prodTensor_mul, one_mul, mul_one]

/-- The two actual complementary lifts form one full tensor matrix in the same physical basis. -/
lemma union_lift_product {left right : RuntimeCtx .quantum}
    (separate : RuntimeCtx.StorageDisjoint left right)
    (first : UnitaryOperator left.register) (second : UnitaryOperator right.register) :
    Tree.liftSelectedOperator (ContextEmbedding.alongUnionRight left right separate) second *
        Tree.liftSelectedOperator (ContextEmbedding.alongUnion left right separate) first =
      UnitaryOperator.reindex (ContextEmbedding.alongUnion left right separate).basis.symm
        (UnitaryOperator.prodTensor first second) := by
  rw [right_lift]
  exact reindex_prod_mul (Left := left.register) (Right := right.register)
    (ContextEmbedding.alongUnion left right separate).basis.symm first second

/-- The real selected parallel node has the full tensor matrix of its two real child stores. -/
lemma pair_selectedOperator {left right : RuntimeCtx .quantum}
    (separate : RuntimeCtx.StorageDisjoint left right) (first : Tree left) (second : Tree right)
    (operator : UnitaryOperator (Qubits 1)) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store (left.disjointUnion right separate)) :
    Tree.nativeSelectedOperator operator environment (.pair separate first second) store =
      UnitaryOperator.reindex (ContextEmbedding.alongUnion left right separate).basis.symm
        (UnitaryOperator.prodTensor
          (Tree.nativeSelectedOperator operator environment first
            ((ContextEmbedding.alongUnion left right separate).store store).1)
          (Tree.nativeSelectedOperator operator environment second
            ((ContextEmbedding.alongUnionRight left right separate).store store).1)) :=
  union_lift_product separate _ _

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
