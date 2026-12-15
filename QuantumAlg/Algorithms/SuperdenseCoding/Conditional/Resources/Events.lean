/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.ResultCell.Encoding
import all QuantumAlg.Components.Gates.ClassicalMask.Native.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Path

/-! # Actual classical input copies and original selected native gate coordinates -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution Gate Gate.ClassicalMask

private def pauliBucket : ResourcePool controlledModel :=
  ResourcePool.singleton (.gate .singleQubit)

private def copyBucket : ResourcePool controlledModel :=
  ResourcePool.singleton (.classicalOperation (.bit .copy))

private def encodingLayerBudget (count : Nat) : ResourcePool controlledModel :=
  count • copyBucket + count • pauliBucket

private lemma resultCellMask_pool (count : Nat) (gate : UnitaryOperator (Qubits 1))
    (path : (resultCellMask count gate).Path) :
    (resultCellMask count gate).resourcePool path ≤ count • pauliBucket := by
  let leaves := resultControlLeaves count
  let frame := resultControlFrame count
  let covers := resultControlCovers count
  let tree := treeFromPartition leaves frame covers
  let actual := tree.nativeCode gate .empty BitWord.model .empty
  let effective : actual.Path := path
  have width : tree.width = count := by
    rw [maskPartition_tree_width]
    exact List.length_ofFn
  have selected := (tree.nativeCount_le_width gate .empty BitWord.model .empty
    effective).trans_eq width
  have ledger := tree.native_resourcePool gate .empty BitWord.model .empty effective
  change actual.resourcePool effective ≤ count • pauliBucket
  rw [ledger]
  rw [ResourcePool.le_iff_count]
  intro event
  rw [ResourcePool.count_nsmul, ResourcePool.count_nsmul]
  exact Nat.mul_le_mul_right _ selected

/-- Every load writes one existing binary result cell and charges its real copy. -/
private lemma loadEncoderSlots_pool (count : Nat) (second : Bool)
    (path : (loadEncoderSlots count second).Path) :
    (loadEncoderSlots count second).resourcePool path = count • copyBucket := by
  let copyEvent : Resource.Event controlledModel := .classicalOperation (.bit .copy)
  let copy := fun index : Fin count =>
    binaryCopy (encoderSource count second index) (encoderSlot count index)
  have trace := Circuit.forRange_eventTrace_eq count copy path
  have each (index : Fin count) :
      (copy index).eventTrace (Circuit.forRangeComponentPath count copy path index) =
        [copyEvent] :=
    binaryCopy_event (encoderSource count second index) (encoderSlot count index) _
  change (loadEncoderSlots count second).eventTrace path = _ at trace
  have whole : (loadEncoderSlots count second).eventTrace path =
      List.replicate count copyEvent := by
    refine trace.trans ?_
    simp only [each, List.ofFn_const, List.flatten_replicate_singleton]
  change ResourcePool.ofList ((loadEncoderSlots count second).eventTrace path) = _
  exact (congrArg ResourcePool.ofList whole).trans
    (ResourcePool.ofList_replicate count copyEvent)

private lemma resultCellLayer_pool (count : Nat) (second : Bool)
    (gate : UnitaryOperator (Qubits 1)) (path : (outcomeEncodingLayer count second gate).Path) :
    (outcomeEncodingLayer count second gate).resourcePool path ≤ encodingLayerBudget count := by
  let load := loadEncoderSlots count second
  let mask := resultCellMask count gate
  have loaded := loadEncoderSlots_pool count second path.1
  have selected := resultCellMask_pool count gate path.2
  have total := ResourcePool.ofList_append (load.eventTrace path.1) (mask.eventTrace path.2)
  exact total.trans_le (add_le_add loaded.le selected)

end

end QuantumAlg.SuperdenseCoding.Execution
