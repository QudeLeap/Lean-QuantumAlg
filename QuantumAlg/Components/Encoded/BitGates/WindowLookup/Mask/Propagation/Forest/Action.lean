/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Forest
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Network

/-! # Exact propagation through the complete original interval schedule -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {height : Nat}

/-- The original active wires retained in order by the forest. -/
def Forest.mask (forest : Forest encoding height) : List (EncodedBit encoding) :=
  forest.intervals.flatMap MaskTree.activeBits

/-- The first original active bit of each nonempty interval. -/
def Forest.representatives (forest : Forest encoding height) : List (EncodedBit encoding) :=
  forest.intervals.flatMap fun tree => tree.representative.toList

private lemma representative_sublist (tree : MaskTree encoding height) :
    List.Sublist tree.representative.toList tree.activeBits := by
  cases selected : tree.representative with
  | none => exact List.nil_sublist _
  | some bit => exact List.singleton_sublist.mpr (tree.representative_mem selected)

private lemma representatives_sublist (trees : List (MaskTree encoding height)) :
    List.Sublist (trees.flatMap fun tree => tree.representative.toList)
      (trees.flatMap MaskTree.activeBits) := by
  induction trees with
  | nil => exact .slnil
  | cons first rest ih =>
      exact (representative_sublist first).append ih

private lemma forest_mask_wires (forest : Forest encoding height) :
    forest.mask.map EncodedBit.wire = wires forest.intervals := by
  simp only [Forest.mask, wires, List.map_flatMap]

private lemma representatives_distinct (forest : Forest encoding height) :
    (forest.representatives.map EncodedBit.wire).Nodup := by
  have subset := (representatives_sublist forest.intervals).map EncodedBit.wire
  have distinct : (forest.mask.map EncodedBit.wire).Nodup := by
    rw [forest_mask_wires]
    exact forest.distinct
  exact distinct.sublist subset

private lemma split_parent (tree : MaskTree encoding (height + 1))
    (distinct : (wires [tree]).Nodup) :
    let split := toSplit tree distinct
    (representative (.fork split.left split.right)).toList = tree.representative.toList := by
  cases tree with
  | fork left right => rfl

private lemma split_children (tree : MaskTree encoding (height + 1))
    (distinct : (wires [tree]).Nodup) :
    let split := toSplit tree distinct
    split.left.representative.toList ++ split.right.representative.toList =
      (children tree).flatMap fun child => child.representative.toList := by
  cases tree with
  | fork left right =>
      simp only [toSplit, children, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private lemma split_parentMask (trees : List (MaskTree encoding (height + 1)))
    (distinct : (wires trees).Nodup) :
    parentMask (splits trees distinct) = trees.flatMap fun tree => tree.representative.toList := by
  induction trees with
  | nil => rfl
  | cons first rest ih =>
      simp only [splits, parentMask, List.flatMap_cons]
      exact congrArg₂ List.append (split_parent first _) (ih _)

private lemma split_childMask (trees : List (MaskTree encoding (height + 1)))
    (distinct : (wires trees).Nodup) :
    childMask (splits trees distinct) =
      (trees.flatMap children).flatMap fun tree => tree.representative.toList := by
  induction trees with
  | nil => rfl
  | cons first rest ih =>
      simp only [splits, childMask, List.flatMap_cons, List.flatMap_append]
      exact congrArg₂ List.append (split_children first _) (ih _)

private lemma leaf_mask (trees : List (MaskTree encoding 0)) :
    (trees.flatMap fun tree => tree.representative.toList) =
      trees.flatMap MaskTree.activeBits := by
  induction trees with
  | nil => rfl
  | cons first rest ih =>
      cases first with
      | leaf bit => exact congrArg (bit.toList ++ ·) ih

private lemma children_mask (trees : List (MaskTree encoding (height + 1))) :
    (trees.flatMap children).flatMap MaskTree.activeBits =
      trees.flatMap MaskTree.activeBits := by
  induction trees with
  | nil => rfl
  | cons first rest ih =>
      cases first with
      | fork left right =>
          simp [children, activeBits, List.append_assoc, ih]

private lemma descend_mask (forest : Forest encoding (height + 1)) :
    forest.descend.mask = forest.mask :=
  children_mask forest.intervals

private lemma layer_exchange (forest : Forest encoding (height + 1)) (state : Data) :
    GateSpec.stepList forest.layer.gates (flipBits forest.representatives state) =
      flipBits forest.descend.representatives (GateSpec.stepList forest.layer.gates state) := by
  let groups := splits forest.intervals forest.distinct
  have parent : parentMask groups = forest.representatives :=
    split_parentMask forest.intervals forest.distinct
  have child : childMask groups = forest.descend.representatives :=
    split_childMask forest.intervals forest.distinct
  have distinct : ((parentMask groups).map EncodedBit.wire).Nodup := by
    rw [parent]
    exact representatives_distinct forest
  have actual := layer_propagates_mask groups
    (split_support_apart forest.intervals forest.distinct) distinct state
  rw [parent, child] at actual
  exact actual

/-- The complete physical layer word propagates the representatives to all original active bits. -/
lemma Forest.action (forest : Forest encoding height) (state : Data) :
    GateSpec.stepList (layerWordGates forest.layers) (flipBits forest.representatives state) =
      flipBits forest.mask (GateSpec.stepList (layerWordGates forest.layers) state) := by
  induction height generalizing state with
  | zero =>
      change flipBits forest.representatives state = flipBits forest.mask state
      exact congrArg (fun mask => flipBits mask state) (leaf_mask forest.intervals)
  | succ height ih =>
      change GateSpec.stepList (forest.layer.gates ++ layerWordGates forest.descend.layers)
          (flipBits forest.representatives state) =
        flipBits forest.mask
          (GateSpec.stepList (forest.layer.gates ++ layerWordGates forest.descend.layers) state)
      rw [GateSpec.stepList_append, GateSpec.stepList_append, layer_exchange, ih,
        descend_mask]

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
