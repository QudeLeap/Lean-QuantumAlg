/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Assembly
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Native
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Tree.Members
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Partition

/-! # The selected operator of the actual shared-cell correction tree -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (distinct : Function.Injective (fun index => (target.bit index).wire))
  (environment : oracles.Interpretation)

include distinct in
private lemma buildGroups_selected (keys : List (Key output)) :
    ∀ (keyNodup : ((groupedEntries physical sameWires target output keys).map
      RuntimeEntry.key).Nodup)
      (wireNodup : (((groupedEntries physical sameWires target output keys).flatMap
        RuntimeEntry.quantumWires).map QuantumWire.identity).Nodup)
      (store : Store (groupedContext physical sameWires target output keys keyNodup wireNodup)),
    (buildGroups physical sameWires target output oracles keys keyNodup wireNodup).operator
      environment store =
    nativeProductWith Gate.XOp environment store
      (groupedOriginalLeaves physical sameWires target output keys)
      (groupedOriginalLeaves_present physical sameWires target output keys) := by
  induction keys with
  | nil => intro keyNodup wireNodup store; rfl
  | cons first rest previous =>
      intro keyNodup wireNodup store
      let group := groupCtx physical sameWires target output first
      have keys : (group.keys ++
          (groupedEntries physical sameWires target output rest).map RuntimeEntry.key).Nodup := by
        simpa only [groupedEntries, List.map_append, RuntimeCtx.keys, group] using keyNodup
      have wires : (group.physicalIdx ++
          ((groupedEntries physical sameWires target output rest).flatMap
            RuntimeEntry.quantumWires).map QuantumWire.identity).Nodup := by
        simpa only [groupedEntries, List.flatMap_append, List.map_append,
          RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires, group] using wireNodup
      have restKeys := (List.nodup_append'.mp keys).2.1
      have restWires := (List.nodup_append'.mp wires).2.1
      let tail := groupedContext physical sameWires target output rest restKeys restWires
      have separate : RuntimeCtx.StorageDisjoint group tail :=
        (RuntimeCtx.storageDisjoint_iff_listDisjoint group tail).mpr
          ⟨(List.nodup_append'.mp keys).2.2, (List.nodup_append'.mp wires).2.2⟩
      let union := group.disjointUnion tail separate
      let left := ContextEmbedding.alongUnion group tail separate
      let right := ContextEmbedding.alongUnionRight group tail separate
      have headPresent (index : GroupMember output first.val) :
          (memberLeaf physical sameWires target output first.val index).entries
            ⊆ union.entries := by
        intro entry included
        exact List.mem_append_left tail.entries
          (memberLeaf_in_group physical sameWires target output first.val index included)
      let restLeaves := groupedOriginalLeaves physical sameWires target output rest
      have tailPresent : ∀ leaf ∈ restLeaves, leaf.entries ⊆ union.entries := by
        intro leaf member entry included
        exact List.mem_append_right group.entries
          (groupedOriginalLeaves_present physical sameWires target output rest
            leaf member included)
      let index := resultCellRepresentative output first
      have indexKey : (output index).key = first.val := resultCellRepresentative_key output first
      let active : GroupMember output first.val :=
        ⟨index, (mem_resultCellIndices output first.val index).mpr indexKey⟩
      let reference :
          CStorageRef union (.finite 2) := Leaf.placedStorage
        (memberLeaf physical sameWires target output first.val active) (headPresent active)
      have refKey : reference.key = first.val := indexKey
      let firstTree := ResultGroupTree.group
        (resultCellGroupLocalInput physical sameWires target output first)
        (resultCellGroupX physical sameWires target output first.val oracles)
        (resultCellGroupX_unitDepth physical sameWires target output first.val oracles)
      let restTree := buildGroups physical sameWires target output oracles rest restKeys restWires
      let headLeaves := groupLeaves physical sameWires target output first.val
      let callerStore : Store union := store
      change Tree.liftSelectedOperator right
          (restTree.operator environment (right.store callerStore).1) *
        Tree.liftSelectedOperator left (firstTree.operator environment (left.store callerStore).1) =
          nativeProductWith Gate.XOp environment callerStore (headLeaves ++ restLeaves) _
      have restOperator := congrArg (Tree.liftSelectedOperator right)
        (previous restKeys restWires (right.store callerStore).1)
      have restPlaced := nativeProduct_liftWith Gate.XOp right rfl rfl restLeaves
        (groupedOriginalLeaves_present physical sameWires target output rest) tailPresent
        environment callerStore
      have headPlaced := resultCellGroup_lift_nativeProduct physical sameWires target output first
        distinct headPresent reference refKey environment callerStore left rfl rfl
      exact (congrArg₂ (· * ·) (restOperator.trans restPlaced) headPlaced).trans
        (nativeProductWith_append environment callerStore headLeaves restLeaves _).symm

end

end QuantumAlg.EncodedBit.WindowLookup
