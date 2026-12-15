/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Matrix.Bank
import all QuantumAlg.Algorithms.Teleportation.Parallel.Coordinates.Physical
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Execution.Context.Layout.View

/-!
# Original physical values through the real grouping and recursive block splits

The complete ordered physical-wire equality produces the value relation for
the actual grouping cast. Both physical factors of every actual union split
inherit it. Thus each decoded block label is the label of those same original
systems, including Alice's two systems and Bob, for arbitrary complete labels.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution

noncomputable section

/-- An internal relation observing each finite value on the identical complete physical wire. -/
def SamePhysicalValues {localCtx original : RuntimeCtx .quantum}
    (localValue : localCtx.register.Index) (originalValue : original.register.Index) : Prop :=
  ∀ (localIndex : Fin localCtx.systemCount) (originalIndex : Fin original.systemCount),
    localCtx.quantumLayout.wire localIndex = original.quantumLayout.wire originalIndex →
      (localValue localIndex).val = (originalValue originalIndex).val

private def wireValues (wires : List QuantumWire) : Type :=
  (index : Fin wires.length) → Fin (wires.get index).dimension

private lemma cast_wire_value {left right : List QuantumWire} (same : left = right)
    (value : wireValues left) (index : Fin left.length) :
    ((Equiv.cast (congrArg wireValues same) value)
      (finCongr (congrArg List.length same) index)).val = (value index).val := by
  cases same
  rfl

/-- The actual role-preserving view cast retains the value on every original physical system. -/
lemma samePhysicalValues_view {original viewed : RuntimeCtx .quantum}
    (view : QuantumLayoutView original viewed) (value : original.register.Index) :
    SamePhysicalValues
      ((Equiv.cast (congrArg Register.Index view.register_eq)) value) value := by
  intro localIndex originalIndex same
  have wires : original.quantumLayout.wires = viewed.quantumLayout.wires :=
    (RuntimeCtx.quantumLayout_wires original).trans
      (view.quantumWires_eq.trans (RuntimeCtx.quantumLayout_wires viewed).symm)
  have position : localIndex =
      positionsOfEqualWires original.quantumLayout viewed.quantumLayout wires originalIndex := by
    apply viewed.quantumLayout.position_eq_of_identity_eq
    exact congrArg QuantumWire.identity
      (same.trans (wireAtCorrespondingPosition original.quantumLayout
        viewed.quantumLayout wires originalIndex).symm)
  rw [position]
  change ((Equiv.cast (congrArg wireValues view.quantumWires_eq) value)
    (finCongr (congrArg List.length view.quantumWires_eq) originalIndex)).val = _
  exact cast_wire_value view.quantumWires_eq value originalIndex

/-- The actual local factor of a disjoint physical union keeps each original wire value. -/
lemma samePhysicalValues_local {localCtx frame original : RuntimeCtx .quantum}
    (separate : RuntimeCtx.StorageDisjoint localCtx frame)
    (value : (localCtx.disjointUnion frame separate).register.Index)
    (originalValue : original.register.Index) (actual : SamePhysicalValues value originalValue) :
    SamePhysicalValues
      ((ContextEmbedding.alongUnion localCtx frame separate).basis value).1 originalValue := by
  let placement := ContextEmbedding.alongUnion localCtx frame separate
  intro localIndex originalIndex same
  have wire : (localCtx.disjointUnion frame separate).quantumLayout.wire
      (placement.position localIndex) = localCtx.quantumLayout.wire localIndex :=
    placement.contextEmbedding_position_wire localIndex
  exact (placement.split_local_value value localIndex).trans
    (actual (placement.position localIndex) originalIndex (wire.trans same))

/-- The entire retained physical complement obeys the same original-wire value relation. -/
lemma samePhysicalValues_frame {localCtx caller original : RuntimeCtx .quantum}
    (placement : ContextEmbedding localCtx caller) (value : caller.register.Index)
    (originalValue : original.register.Index) (actual : SamePhysicalValues value originalValue) :
    SamePhysicalValues (placement.basis value).2 originalValue := by
  intro frameIndex originalIndex same
  exact (placement.split_frame_value value frameIndex).trans
    (actual (placement.positions (.inr frameIndex)) originalIndex
      ((placement.contextEmbedding_frame_position_wire frameIndex).trans same))

/-- A decoded whole block is the original label on those exact three physical systems. -/
lemma block_binaryBasis_actual (count : Nat) (block : Fin count)
    (value : (Block.context count block).register.Index)
    (original : (Parallel.context count).register.Index)
    (actual : SamePhysicalValues value original) :
    Block.binaryBasis count block value = PhysicalNative.contextBankBasis count original block := by
  apply (BinaryBasis.bigEndianEquiv 3).symm.injective
  funext side
  apply Fin.ext
  have localValue := Block.binaryBasis_value count block
    (Block.binaryBasis count block value) side
  rw [Equiv.symm_apply_apply] at localValue
  have originalValue := PhysicalNative.contextBankBasis_symm_wire_value count
    (PhysicalNative.contextBankBasis count original) block side
  rw [Equiv.symm_apply_apply] at originalValue
  have wire : (Block.context count block).quantumLayout.wire (Block.position count block side) =
      (Parallel.context count).quantumLayout.wire
        (Parallel.position count (Parallel.wireIndex block side)) :=
    (Block.position_wire count block side).trans
      (wireAtCorrespondingPosition (Parallel.layout count) (Parallel.context count).quantumLayout
        (Parallel.context_wires count) (Parallel.wireIndex block side)).symm
  exact localValue.symm.trans
    ((actual (Block.position count block side)
      (Parallel.position count (Parallel.wireIndex block side)) wire).trans originalValue)

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
