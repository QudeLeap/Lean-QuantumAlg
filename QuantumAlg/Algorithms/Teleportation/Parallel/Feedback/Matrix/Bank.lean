/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Block.Matrix
import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Tensor
import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Paths
import all QuantumAlg.Algorithms.Teleportation.Parallel.Native.Matrices

/-!
# The actual two correction banks in their recursively split physical coordinates

The basis follows the same physical union split as the existing parallel tree.
Each child Store is the real split Store, and both banks see the same original
measured cells. Their full complex product has the original block correction
on each factor, including every cross-block and off-diagonal coherence.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution Gate.ClassicalMask

noncomputable section

/-- Decode complete physical blocks using the actual tree's recursive union basis. -/
def partitionBinaryBasis (count : Nat) :
    (selected : List (Fin count)) →
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup) →
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) →
    (partitionContext count selected keys physical).register.Index ≃
      (Qubits (Parallel.width selected.length)).Index
  | [], _, _ =>
      { toFun := fun _ => 0
        invFun := fun _ => fun index : Fin 0 => Fin.elim0 index
        left_inv := fun _ => funext (fun index : Fin 0 => Fin.elim0 index)
        right_inv := by
          intro index
          change (0 : Fin 1) = index
          apply Fin.ext
          have bounded : index.val < 1 := index.isLt
          omega }
  | block :: selected, keys, physical =>
      let tailCtx := partitionContext count selected (tailKeys count block selected keys)
        (tailPhysical count block selected physical)
      let separate := tailSeparate count block selected keys physical
      ((ContextEmbedding.alongUnion (Block.context count block) tailCtx separate).basis.trans
        ((Block.binaryBasis count block).prodCongr
          (partitionBinaryBasis count selected (tailKeys count block selected keys)
            (tailPhysical count block selected physical)))).trans
        (prodEquiv (m := 3) (n := Parallel.width selected.length))

private lemma reindex_prodTensor {First Second Left Right : Register}
    (first : First.Index ≃ Left.Index) (second : Second.Index ≃ Right.Index)
    (left : UnitaryOperator First) (right : UnitaryOperator Second) :
    UnitaryOperator.reindex (first.prodCongr second) (UnitaryOperator.prodTensor left right) =
      UnitaryOperator.prodTensor (UnitaryOperator.reindex first left)
        (UnitaryOperator.reindex second right) := by
  apply Subtype.ext
  rfl

private lemma reindex_prodEquiv {leftWidth rightWidth : Nat}
    (left : UnitaryOperator (Qubits leftWidth)) (right : UnitaryOperator (Qubits rightWidth)) :
    UnitaryOperator.reindex (prodEquiv (m := leftWidth) (n := rightWidth))
        (UnitaryOperator.prodTensor left right) = left.tensor right := by
  apply Subtype.ext
  rfl

private lemma reindex_split {Whole Parts Blocks Result : Register}
    (split : Whole.Index ≃ Parts.Index) (blocks : Parts.Index ≃ Blocks.Index)
    (result : Blocks.Index ≃ Result.Index) (operator : UnitaryOperator Parts) :
    UnitaryOperator.reindex ((split.trans blocks).trans result)
        (UnitaryOperator.reindex split.symm operator) =
      UnitaryOperator.reindex result (UnitaryOperator.reindex blocks operator) := by
  rw [← UnitaryOperator.unitaryOperator_reindex_trans,
    ← UnitaryOperator.unitaryOperator_reindex_trans]
  exact congrArg (fun middle : UnitaryOperator Parts =>
    UnitaryOperator.reindex result (UnitaryOperator.reindex blocks middle))
      (UnitaryOperator.unitaryOperator_reindex_cancel split.symm operator)

private lemma correction_matrix_kernel {Whole Left Right : Register}
    {leftWidth rightWidth : Nat} (split : Whole.Index ≃ (Left.prod Right).Index)
    (leftBasis : Left.Index ≃ (Qubits leftWidth).Index)
    (rightBasis : Right.Index ≃ (Qubits rightWidth).Index)
    (wholeZ wholeX : UnitaryOperator Whole) (leftZ leftX : UnitaryOperator Left)
    (rightZ rightX : UnitaryOperator Right)
    (zEquation : wholeZ = UnitaryOperator.reindex split.symm (leftZ.prodTensor rightZ))
    (xEquation : wholeX = UnitaryOperator.reindex split.symm (leftX.prodTensor rightX)) :
    UnitaryOperator.reindex
        ((split.trans (leftBasis.prodCongr rightBasis)).trans
          (prodEquiv (m := leftWidth) (n := rightWidth))) (wholeZ * wholeX) =
      (UnitaryOperator.reindex leftBasis (leftZ * leftX)).tensor
        (UnitaryOperator.reindex rightBasis (rightZ * rightX)) := by
  rw [zEquation, xEquation, ← UnitaryOperator.unitaryOperator_reindex_mul, prodTensor_mul]
  have splitEquation := reindex_split
    (Whole := Whole) (Parts := Left.prod Right)
    (Blocks := (Qubits leftWidth).prod (Qubits rightWidth))
    (Result := Qubits (leftWidth + rightWidth))
    split (leftBasis.prodCongr rightBasis) (prodEquiv (m := leftWidth) (n := rightWidth))
    ((leftZ * leftX).prodTensor (rightZ * rightX))
  have blocksEquation :=
    reindex_prodTensor leftBasis rightBasis (leftZ * leftX) (rightZ * rightX)
  let relabelBlocks :
      UnitaryOperator ((Qubits leftWidth).prod (Qubits rightWidth)) →
        UnitaryOperator (Qubits (leftWidth + rightWidth)) :=
    UnitaryOperator.reindex
      (R := (Qubits leftWidth).prod (Qubits rightWidth))
      (S := Qubits (leftWidth + rightWidth))
      (prodEquiv (m := leftWidth) (n := rightWidth))
  have transported := congrArg relabelBlocks blocksEquation
  exact splitEquation.trans (transported.trans
    (reindex_prodEquiv (UnitaryOperator.reindex leftBasis (leftZ * leftX))
      (UnitaryOperator.reindex rightBasis (rightZ * rightX))))

/-- Two actual parallel nodes compose in their real union basis before any concrete tree unfolds. -/
private lemma pair_correction_matrix {left right : RuntimeCtx .quantum}
    {leftWidth rightWidth : Nat} (separate : RuntimeCtx.StorageDisjoint left right)
    (firstZ firstX : Tree left) (secondZ secondX : Tree right)
    (leftBasis : left.register.Index ≃ (Qubits leftWidth).Index)
    (rightBasis : right.register.Index ≃ (Qubits rightWidth).Index)
    {oracles : OracleModel} (environment : oracles.Interpretation)
    (store : Store (left.disjointUnion right separate)) :
    UnitaryOperator.reindex
        (((ContextEmbedding.alongUnion left right separate).basis.trans
          (leftBasis.prodCongr rightBasis)).trans
            (prodEquiv (m := leftWidth) (n := rightWidth)))
        (Tree.nativeSelectedOperator Gate.ZOp environment (.pair separate firstZ secondZ) store *
          Tree.nativeSelectedOperator Gate.XOp environment (.pair separate firstX secondX) store) =
      (UnitaryOperator.reindex leftBasis
        (Tree.nativeSelectedOperator Gate.ZOp environment firstZ
            ((ContextEmbedding.alongUnion left right separate).store store).1 *
          Tree.nativeSelectedOperator Gate.XOp environment firstX
            ((ContextEmbedding.alongUnion left right separate).store store).1)).tensor
        (UnitaryOperator.reindex rightBasis
          (Tree.nativeSelectedOperator Gate.ZOp environment secondZ
              ((ContextEmbedding.alongUnionRight left right separate).store store).1 *
            Tree.nativeSelectedOperator Gate.XOp environment secondX
              ((ContextEmbedding.alongUnionRight left right separate).store store).1)) := by
  exact correction_matrix_kernel
    (Whole := (left.disjointUnion right separate).register)
    (Left := left.register) (Right := right.register)
    (ContextEmbedding.alongUnion left right separate).basis leftBasis rightBasis
    (Tree.nativeSelectedOperator Gate.ZOp environment (.pair separate firstZ secondZ) store)
    (Tree.nativeSelectedOperator Gate.XOp environment (.pair separate firstX secondX) store)
    (Tree.nativeSelectedOperator Gate.ZOp environment firstZ
      ((ContextEmbedding.alongUnion left right separate).store store).1)
    (Tree.nativeSelectedOperator Gate.XOp environment firstX
      ((ContextEmbedding.alongUnion left right separate).store store).1)
    (Tree.nativeSelectedOperator Gate.ZOp environment secondZ
      ((ContextEmbedding.alongUnionRight left right separate).store store).1)
    (Tree.nativeSelectedOperator Gate.XOp environment secondX
      ((ContextEmbedding.alongUnionRight left right separate).store store).1)
    (pair_selectedOperator separate firstZ secondZ Gate.ZOp environment store)
    (pair_selectedOperator separate firstX secondX Gate.XOp environment store)

/-- The full Z-after-X bank is the original tensor correction in the actual tree coordinates. -/
lemma partition_correction_matrix (count : Nat) (selected : List (Fin count))
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup)
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) {oracles : OracleModel}
    (environment : oracles.Interpretation) :
    ∀ (store : Store (partitionContext count selected keys physical))
      (original : Store (Parallel.context count)),
      ReadsOriginalCells count store original →
      UnitaryOperator.reindex (partitionBinaryBasis count selected keys physical)
          (Tree.nativeSelectedOperator Gate.ZOp environment
              (partitionTree count selected keys physical 0) store *
            Tree.nativeSelectedOperator Gate.XOp environment
              (partitionTree count selected keys physical 1) store) =
        operatorBank selected.length (fun index =>
          (1 : UnitaryOperator (Qubits 2)).tensor
            (teleportCorrection
              (decide ((original.read
                (.storage (Block.cell count (selected.get index) 0))).toFin = 1))
              (decide ((original.read
                (.storage (Block.cell count (selected.get index) 1))).toFin = 1)))) := by
  induction selected with
  | nil =>
      intro _store _original _actual
      change UnitaryOperator.reindex _ (1 * 1) = 1
      rw [one_mul, UnitaryOperator.unitaryOperator_reindex_one]
  | cons block selected ih =>
      intro store original actual
      let tailCtx := partitionContext count selected (tailKeys count block selected keys)
        (tailPhysical count block selected physical)
      let separate := tailSeparate count block selected keys physical
      let leftStore := ((ContextEmbedding.alongUnion
        (Block.context count block) tailCtx separate).store store).1
      let rightStore := ((ContextEmbedding.alongUnionRight
        (Block.context count block) tailCtx separate).store store).1
      have leftReads : ReadsOriginalCells count leftStore original :=
        readsOriginalCells_left count separate store original actual
      have rightReads : ReadsOriginalCells count rightStore original :=
        readsOriginalCells_right count separate store original actual
      have pairMatrix := pair_correction_matrix (left := Block.context count block)
        (right := tailCtx) (leftWidth := 3) (rightWidth := Parallel.width selected.length) separate
        (Block.tree count block 0) (Block.tree count block 1)
        (partitionTree count selected (tailKeys count block selected keys)
          (tailPhysical count block selected physical) 0)
        (partitionTree count selected (tailKeys count block selected keys)
          (tailPhysical count block selected physical) 1)
        (Block.binaryBasis count block)
        (partitionBinaryBasis count selected (tailKeys count block selected keys)
          (tailPhysical count block selected physical)) environment store
      refine pairMatrix.trans ?_
      exact congrArg₂
        (fun (left : UnitaryOperator (Qubits 3))
          (right : UnitaryOperator (Qubits (Parallel.width selected.length))) => left.tensor right)
        (Block.correction_matrix count block environment leftStore original leftReads)
        (ih (tailKeys count block selected keys) (tailPhysical count block selected physical)
          rightStore original rightReads)

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
