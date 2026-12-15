/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Leaves
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Selected
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Partition
import all QuantumAlg.Core.Execution.Store.Ext

/-! # The complete grouped selector realizes the original per-position native product -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx caller : RuntimeCtx .quantum} {oracles : OracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : {key // key ∈ resultCellKeys output})
  (distinct : Function.Injective (fun index => (target.bit index).wire))
  (present : ∀ index : GroupMember output key.val,
    (memberLeaf physical sameWires target output key.val index).entries ⊆ caller.entries)
  (selector : CStorageRef caller (.finite 2)) (keyMatch : selector.key = key.val)
  (environment : oracles.Interpretation) (store : Store caller)

include keyMatch

private lemma member_nativeOperator (index : GroupMember output key.val) :
    (memberLeaf physical sameWires target output key.val index).nativeOperatorWith Gate.XOp
        (present index) environment store =
      if decide ((store.read (.storage selector)).toFin = 1) then
        XAtQubit (layout := caller.quantumLayout) environment
          (resultCellGroupOriginalPositions physical sameWires target output key.val
            present distinct index)
      else 1 := by
  let leaf := memberLeaf physical sameWires target output key.val index
  let position := resultCellGroupOriginalPositions physical sameWires target output key.val
    present distinct index
  have sameKey : selector.key = leaf.inputKey := keyMatch.trans
    ((mem_resultCellIndices output key.val index.val).mp index.property).symm
  have sameWire : caller.quantumLayout.wire position = leaf.wire :=
    Leaf.placedPosition_wire leaf (present index)
  have qubit := (congrArg QuantumWire.dimension sameWire).trans leaf.qubit
  change leaf.nativeOperator (present index) environment store = _
  rw [XAtQubit, dite_eq_left qubit]
  exact Leaf.maskLeaf_nativeOperator_at leaf (present index) selector sameKey position sameWire
    environment store

private lemma nativeProductWith_group_members (members : List (GroupMember output key.val)) :
    let selectedLeaf := memberLeaf physical sameWires target output key.val
    ∀ (available : ∀ leaf ∈ members.map selectedLeaf, leaf.entries ⊆ caller.entries),
      nativeProductWith Gate.XOp environment store (members.map selectedLeaf) available =
        if decide ((store.read (.storage selector)).toFin = 1) then
          (members.map fun index => XAtQubit (layout := caller.quantumLayout) environment
            (resultCellGroupOriginalPositions physical sameWires target output key.val
              present distinct index)).reverse.prod
        else 1 := by
  dsimp only
  induction members with
  | nil =>
      intro available
      split <;> rfl
  | cons first rest previous =>
      intro available
      simp only [List.map_cons, nativeProductWith, previous, member_nativeOperator
        physical sameWires target output key distinct present selector keyMatch environment store]
      by_cases chosen : (store.read (.storage selector)).toFin = 1
      · simp only [chosen, decide_true, ite_true, List.reverse_cons, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one]
      · simp only [chosen, decide_false, Bool.false_eq_true, ite_false, mul_one]

include distinct selector in
/-- The installed fixed group leaf is exactly the native operator on its actual member list. -/
lemma resultCellGroup_lift_nativeProduct
    (placement : ContextEmbedding
      (resultCellGroupContext physical sameWires target output key.val) caller)
    (sameKeys : placement.keys = Function.Embedding.refl _)
    (samePhysical : placement.physical = Function.Embedding.refl _) :
    Tree.liftSelectedOperator placement
      ((ResultGroupTree.group (resultCellGroupLocalInput physical sameWires target output key)
        (resultCellGroupX physical sameWires target output key.val oracles)
        (resultCellGroupX_unitDepth physical sameWires target output key.val oracles)).operator
          environment (placement.store store).1) =
      nativeProductWith Gate.XOp environment store
        (groupLeaves physical sameWires target output key.val)
        (groupLeaves_present physical sameWires target output key.val present) := by
  rw [resultCellGroup_selected_product physical sameWires target output key placement sameKeys
    samePhysical selector keyMatch
    (resultCellGroupOriginalPositions physical sameWires target output key.val present distinct)
    (resultCellGroupOriginalPositions_wire physical sameWires target output key.val
      present distinct)]
  symm
  simp only [groupLeaves, nativeProductWith_group_members physical sameWires target output key
    distinct present selector keyMatch environment store, List.map_map, Function.comp_def]

end

end QuantumAlg.EncodedBit.WindowLookup
