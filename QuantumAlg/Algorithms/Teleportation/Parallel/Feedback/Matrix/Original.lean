/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Matrix.Coordinates

/-!
# The complete original Bob correction from the two real fixed banks

Both arbitrary matrix coordinates follow the actual physical grouping and
all recursive subsystem splits. The original stored measurement cells select
the same Z-after-X operator on every Bob system. The resulting equality is
an equality of full complex matrices, including their relative phases and
all off-diagonal entries across different blocks.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution Gate.ClassicalMask
open scoped BigOperators

noncomputable section

private lemma reindex_entry {Source Target : Register} (basis : Source.Index ≃ Target.Index)
    (operator : UnitaryOperator Source) (row column : Source.Index) :
    UnitaryOperator.reindex basis operator (basis row) (basis column) = operator row column := by
  change operator (basis.symm (basis row)) (basis.symm (basis column)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma stored_first (count : Nat) (store : Store (Parallel.context count))
    (block : Fin count) :
    (storedBits (store.read (resultInput count)) block).1 =
      decide ((store.read (.storage (Block.cell count block 0))).toFin = 1) := by
  change decide ((store.read (.storage (Block.cell count block 0))).toFin.val = 1) = _
  simp only [Fin.ext_iff]
  rfl

private lemma stored_second (count : Nat) (store : Store (Parallel.context count))
    (block : Fin count) :
    (storedBits (store.read (resultInput count)) block).2 =
      decide ((store.read (.storage (Block.cell count block 1))).toFin = 1) := by
  change decide ((store.read (.storage (Block.cell count block 1))).toFin.val = 1) = _
  simp only [Fin.ext_iff]
  rfl

private def blockCorrection (count : Nat) (store : Store (Parallel.context count))
    (block : Fin count) : UnitaryOperator (Qubits 3) :=
  (1 : UnitaryOperator (Qubits 2)).tensor
    (teleportCorrection
      (decide ((store.read (.storage (Block.cell count block 0))).toFin = 1))
      (decide ((store.read (.storage (Block.cell count block 1))).toFin = 1)))

private lemma partition_matrix_entry (count : Nat) (selected : List (Fin count))
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup)
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) {oracles : OracleModel}
    (environment : oracles.Interpretation)
    (store : Store (partitionContext count selected keys physical))
    (original : Store (Parallel.context count))
    (actual : ReadsOriginalCells count store original)
    (row column : (partitionContext count selected keys physical).register.Index) :
    (Tree.nativeSelectedOperator Gate.ZOp environment
        (partitionTree count selected keys physical 0) store *
      Tree.nativeSelectedOperator Gate.XOp environment
        (partitionTree count selected keys physical 1) store) row column =
      ∏ index : Fin selected.length,
        blockCorrection count original (selected.get index)
          (bankBinaryBasis selected.length
            (partitionBinaryBasis count selected keys physical row) index)
          (bankBinaryBasis selected.length
            (partitionBinaryBasis count selected keys physical column) index) := by
  let basis := partitionBinaryBasis count selected keys physical
  have matrix := congrArg
    (fun operator : UnitaryOperator (Qubits (Parallel.width selected.length)) =>
      operator (basis row) (basis column))
    (partition_correction_matrix count selected keys physical environment store original actual)
  rw [reindex_entry] at matrix
  have tensor := operatorBank_entry selected.length
    (fun index => blockCorrection count original (selected.get index))
    (bankBinaryBasis selected.length (basis row))
    (bankBinaryBasis selected.length (basis column))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at tensor
  exact matrix.trans tensor

/-- The two real fixed banks implement the original complete Bob matrix on the same systems. -/
lemma selectedOperator_eq_original (count : Nat)
    (environment : OracleModel.empty.Interpretation)
    (store : Store (Parallel.context count)) :
    selectedOperator count environment store =
      (selectedCorrection count (store.read (resultInput count))).matrix environment := by
  apply Subtype.ext
  funext row column
  have grouped := partition_matrix_entry count (blocks count)
    (keys_nodup count _ (blocks_nodup count))
    (physical_nodup count _ (blocks_nodup count)) environment
    ((view count).store store) store (readsOriginalCells_view count store)
    (physicalBasis count row) (physicalBasis count column)
  rw [full_bank_coordinates, full_bank_coordinates] at grouped
  simp only [orderedBlockIndex_get] at grouped
  have original := PhysicalNative.correction_matrix_entry count
    (store.read (resultInput count)) (PhysicalNative.contextBankBasis count row)
    (PhysicalNative.contextBankBasis count column) environment
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at original
  simp only [stored_first, stored_second] at original
  change (bodyOperator count environment ((view count).store store))
    (physicalBasis count row) (physicalBasis count column) = _
  refine grouped.trans (Eq.trans ?_ original.symm)
  exact (orderedBlockIndex count).prod_comp (fun block =>
    blockCorrection count store block (PhysicalNative.contextBankBasis count row block)
      (PhysicalNative.contextBankBasis count column block))

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
