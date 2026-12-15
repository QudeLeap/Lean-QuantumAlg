/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Matrix.Values
import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Paths.Actual
import all QuantumAlg.Algorithms.Teleportation.Parallel.Native.Matrices

/-!
# Complete bank coordinates on the actual original physical wires

The induction follows both factors of each real physical split. The final
ordered block enumeration then identifies the recursively decoded labels
with the original physical-bank labels, for arbitrary full input labels.
No dimensional equality alone identifies any subsystem or basis value.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution

noncomputable section

private lemma bankBinaryBasis_prod (count : Nat) (first : Fin 8)
    (rest : (Qubits (Parallel.width count)).Index) :
    bankBinaryBasis (count + 1) (prodEquiv (first, rest)) =
      Fin.cons first (bankBinaryBasis count rest) := by
  change Fin.cons (α := fun _ : Fin (count + 1) => Fin 8)
    ((prodEquiv (m := 3) (n := Parallel.width count)).symm
      (prodEquiv (first, rest))).1
    (bankBinaryBasis count ((prodEquiv (m := 3) (n := Parallel.width count)).symm
      (prodEquiv (first, rest))).2) = _
  rw [Equiv.symm_apply_apply]

/-- The recursive split decodes exactly the selected original complete physical triples. -/
lemma partitionBinaryBasis_actual (count : Nat) (selected : List (Fin count))
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup)
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) :
    ∀ (value : (partitionContext count selected keys physical).register.Index)
      (original : (Parallel.context count).register.Index),
      SamePhysicalValues value original →
      bankBinaryBasis selected.length (partitionBinaryBasis count selected keys physical value) =
        fun index => PhysicalNative.contextBankBasis count original (selected.get index) := by
  induction selected with
  | nil =>
      intro _value _original _actual
      funext index
      exact Fin.elim0 index
  | cons block selected ih =>
      intro value original actual
      let tailCtx := partitionContext count selected (tailKeys count block selected keys)
        (tailPhysical count block selected physical)
      let separate := tailSeparate count block selected keys physical
      let placement := ContextEmbedding.alongUnion (Block.context count block) tailCtx separate
      have headValues : SamePhysicalValues (placement.basis value).1 original :=
        samePhysicalValues_local separate value original actual
      have tailValues : SamePhysicalValues (placement.basis value).2 original :=
        samePhysicalValues_frame placement value original actual
      have tail := ih (tailKeys count block selected keys)
        (tailPhysical count block selected physical) (placement.basis value).2 original tailValues
      change bankBinaryBasis (selected.length + 1)
        (prodEquiv (Block.binaryBasis count block (placement.basis value).1,
          partitionBinaryBasis count selected (tailKeys count block selected keys)
            (tailPhysical count block selected physical) (placement.basis value).2)) = _
      rw [bankBinaryBasis_prod]
      funext index
      refine Fin.cases ?_ (fun remaining => ?_) index
      · change Block.binaryBasis count block (placement.basis value).1 =
          PhysicalNative.contextBankBasis count original block
        exact block_binaryBasis_actual count block _ original headValues
      · change bankBinaryBasis selected.length
          (partitionBinaryBasis count selected (tailKeys count block selected keys)
            (tailPhysical count block selected physical) (placement.basis value).2) remaining =
          PhysicalNative.contextBankBasis count original (selected.get remaining)
        exact congrFun tail remaining

/-- The actual grouping cast and every recursive block split retain the original physical labels. -/
lemma full_bank_coordinates (count : Nat) (original : (Parallel.context count).register.Index) :
    bankBinaryBasis (blocks count).length
        (partitionBinaryBasis count (blocks count)
          (keys_nodup count _ (blocks_nodup count))
          (physical_nodup count _ (blocks_nodup count)) (physicalBasis count original)) =
      fun index => PhysicalNative.contextBankBasis count original (orderedBlockIndex count index) :=
  (partitionBinaryBasis_actual count (blocks count)
    (keys_nodup count _ (blocks_nodup count))
    (physical_nodup count _ (blocks_nodup count)) (physicalBasis count original) original
    (samePhysicalValues_view (view count) original)).trans
      (funext fun index => congrArg (PhysicalNative.contextBankBasis count original)
        (orderedBlockIndex_get count index))

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
