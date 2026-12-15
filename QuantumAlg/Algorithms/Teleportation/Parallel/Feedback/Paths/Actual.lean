/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Paths
import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Execution

/-!
# The actual two-bank paths encode the original stored measured results

The whole-tree induction starts from the real grouping Store and follows
both real physical Store splits. The path bijection sends each actual new
path to precisely the old branch selected by the same original result cells.
Neither disabled outcomes nor zero-weight records are removed.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution Gate.ClassicalMask

noncomputable section

private lemma partitionPathEquiv_selected (count : Nat) (selected : List (Fin count))
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup)
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) (side : Fin 2)
    (operator : UnitaryOperator (Qubits 1)) (oracles : OracleModel)
    (operations : ClassicalOpModel) :
    ∀ (services : ClassicalOracleModel)
      (store : Store (partitionContext count selected keys physical))
      (original : Store (Parallel.context count)),
      ReadsOriginalCells count store original →
      partitionPathEquiv count selected keys physical side operator oracles operations services
          (Tree.nativeSelectedPath operator oracles operations
            (partitionTree count selected keys physical side) services store) =
        fun index => decide ((original.read
          (.storage (Block.cell count (selected.get index) side))).toFin = 1) := by
  induction selected with
  | nil =>
      intro _services _store _original _actual
      funext index
      exact Fin.elim0 index
  | cons block selected ih =>
      intro services store original actual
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
      funext index
      refine Fin.cases ?_ (fun remaining => ?_) index
      · change sumBit (Tree.nativeSelectedPath operator oracles operations
          (Block.tree count block side) services leftStore) =
          decide ((original.read (.storage (Block.cell count block side))).toFin = 1)
        rw [block_selectedPath count block side operator oracles operations services
          leftStore original leftReads]
        exact sumBit.apply_symm_apply _
      · change partitionPathEquiv count selected (tailKeys count block selected keys)
          (tailPhysical count block selected physical) side operator oracles operations .empty
          (Tree.nativeSelectedPath operator oracles operations
            (partitionTree count selected (tailKeys count block selected keys)
              (tailPhysical count block selected physical) side) .empty rightStore) remaining =
          decide ((original.read
            (.storage (Block.cell count (selected.get remaining) side))).toFin = 1)
        exact congrFun (ih (tailKeys count block selected keys)
          (tailPhysical count block selected physical) .empty rightStore original rightReads)
            remaining

private lemma orderedBlockIndex_get (count : Nat) (index : Fin (blocks count).length) :
    (blocks count).get index = orderedBlockIndex count index := by
  exact (List.get_ofFn (id : Fin count → Fin count) index).trans (Fin.ext rfl)

/-- Every actual bank path decodes to exactly its corresponding original measured cells. -/
lemma bankPathEquiv_selected (count : Nat) (side : Fin 2)
    (operator : UnitaryOperator (Qubits 1)) (oracles : OracleModel)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (original : Store (Parallel.context count)) :
    bankPathEquiv count side operator oracles operations services
        (Tree.nativeSelectedPath operator oracles operations (tree count side) services
          ((view count).store original)) =
      fun block => decide ((original.read (.storage (Block.cell count block side))).toFin = 1) := by
  have actual := partitionPathEquiv_selected count (blocks count)
    (keys_nodup count _ (blocks_nodup count))
    (physical_nodup count _ (blocks_nodup count)) side operator oracles operations
    services ((view count).store original) original (readsOriginalCells_view count original)
  refine (congrArg (fun values : Fin (blocks count).length → Bool =>
    (Equiv.arrowCongr (orderedBlockIndex count) (Equiv.refl Bool)) values) actual).trans ?_
  funext block
  change decide ((original.read (.storage (Block.cell count
      ((blocks count).get ((orderedBlockIndex count).symm block)) side))).toFin = 1) = _
  rw [orderedBlockIndex_get, Equiv.apply_symm_apply]

private lemma finiteValue_decode (value : CShape.Value (.finite 2)) :
    CShape.Value.finite (if decide (value.toFin = 1) then 1 else 0) = value := by
  cases value with
  | finite value => fin_cases value <;> rfl

/-- The real complete new path is the real old branch path of the same original Store. -/
lemma originalPathEquiv_selected (count : Nat) (original : Store (Parallel.context count)) :
    originalPathEquiv count (selectedPath count .empty .empty .empty original) =
      ⟨original.read (resultInput count), ()⟩ := by
  change originalValuePath count
      (outcomeBits count
        (bankPathEquiv count 1 Gate.XOp .empty .empty .empty
          (Tree.nativeSelectedPath Gate.XOp .empty .empty (tree count 1) .empty
            ((view count).store original)),
        bankPathEquiv count 0 Gate.ZOp .empty .empty .empty
          (Tree.nativeSelectedPath Gate.ZOp .empty .empty (tree count 0) .empty
            ((view count).store original)))) = _
  rw [bankPathEquiv_selected, bankPathEquiv_selected]
  apply congrArg (fun value => (⟨value, ()⟩ : OriginalCorrectionPath count))
  change CShape.Value.fixedVector (fun block =>
      CShape.Value.product
        (.finite (if decide ((original.read (.storage (Block.cell count block 0))).toFin = 1)
          then 1 else 0))
        (.finite (if decide ((original.read (.storage (Block.cell count block 1))).toFin = 1)
          then 1 else 0))) =
    CShape.Value.fixedVector (fun block =>
      CShape.Value.product (original.read (.storage (Block.cell count block 0)))
        (original.read (.storage (Block.cell count block 1))))
  apply congrArg CShape.Value.fixedVector
  funext block
  exact congrArg₂ CShape.Value.product (finiteValue_decode _) (finiteValue_decode _)

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
