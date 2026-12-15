/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Edge
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation

/-! # Active representatives in one layer of physically disjoint intervals -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {height : Nat}

/-- The two child intervals share no active physical wire. -/
structure Split (encoding : BinaryLabelEncoding Data) (height : Nat) where
  left : MaskTree encoding height
  right : MaskTree encoding height
  separate : ∀ a ∈ left.activeBits, ∀ b ∈ right.activeBits, a.wire ≠ b.wire

private def Split.edge (split : Split encoding height) : Option (CnotEdge encoding) :=
  splitEdge split.left split.right split.separate

/-- All possible active positions of one parent interval. -/
def Split.support (split : Split encoding height) : Finset (Fin encoding.width) :=
  ((activeBits (.fork split.left split.right)).map EncodedBit.wire).toFinset

private lemma Split.edge_support (split : Split encoding height)
    (edge : CnotEdge encoding) (selected : edge ∈ split.edge.toList) :
    edge.support ⊆ split.support := by
  intro wire member
  exact List.mem_toFinset.mpr
    (splitEdge_support split.left split.right split.separate edge selected wire member)

private def edges (splits : List (Split encoding height)) : List (CnotEdge encoding) :=
  splits.flatMap fun split => split.edge.toList

private lemma edges_separate (splits : List (Split encoding height))
    (separate : splits.Pairwise fun first second => Disjoint first.support second.support) :
    (edges splits).Pairwise fun first second => Disjoint first.support second.support := by
  induction splits with
  | nil => exact .nil
  | cons first rest ih =>
      obtain ⟨separated, later⟩ := List.pairwise_cons.mp separate
      cases retained : first.edge with
      | none =>
          simpa only [edges, List.flatMap_cons, retained, Option.toList, List.nil_append]
            using ih later
      | some edge =>
          simp only [edges, List.flatMap_cons, retained, Option.toList, List.cons_append,
            List.nil_append]
          refine List.pairwise_cons.mpr ⟨?_, ih later⟩
          intro following member
          obtain ⟨split, inRest, selected⟩ := List.mem_flatMap.mp member
          apply Finset.disjoint_left.mpr
          intro wire inFirst inFollowing
          have firstEdge : edge ∈ first.edge.toList := by
            simp only [retained, Option.toList, List.mem_singleton]
          exact Finset.disjoint_left.mp (separated split inRest)
            (first.edge_support edge firstEdge inFirst)
            (split.edge_support following selected inFollowing)

/-- Selected propagation edges of a layer on disjoint actual intervals. -/
def layer (splits : List (Split encoding height))
    (separate : splits.Pairwise fun first second => Disjoint first.support second.support) :
    CnotLayer encoding :=
  ⟨edges splits, edges_separate splits separate⟩

/-- One incoming representative of every nonempty parent interval. -/
def parentMask (splits : List (Split encoding height)) : List (EncodedBit encoding) :=
  splits.flatMap fun split => (representative (.fork split.left split.right)).toList

/-- The representatives after one complete split of the same intervals. -/
def childMask (splits : List (Split encoding height)) : List (EncodedBit encoding) :=
  splits.flatMap fun split => split.left.representative.toList ++ split.right.representative.toList

/-- Every selected edge starts at one of the layer's actual incoming representatives. -/
lemma layer_controls (splits : List (Split encoding height))
    (separate : splits.Pairwise fun first second => Disjoint first.support second.support)
    (edge : CnotEdge encoding) (member : edge ∈ (layer splits separate).edges) :
    edge.control.wire ∈ (parentMask splits).map EncodedBit.wire := by
  change edge ∈ edges splits at member
  obtain ⟨split, present, selected⟩ := List.mem_flatMap.mp member
  apply List.mem_map.mpr
  refine ⟨edge.control, List.mem_flatMap.mpr ⟨split, present, ?_⟩, rfl⟩
  exact splitEdge_control split.left split.right split.separate edge selected

private lemma interleave {α : Type} (left right first second : List α) :
    ((left ++ right) ++ (first ++ second)).Perm ((left ++ first) ++ (right ++ second)) := by
  have middle : (right ++ first).Perm (first ++ right) := List.perm_append_comm
  simpa only [List.append_assoc] using
    (middle.append_right second).append_left left

private lemma edges_targets (splits : List (Split encoding height)) :
    ((edges splits).map CnotEdge.target ++ parentMask splits).Perm (childMask splits) := by
  induction splits with
  | nil => exact .nil
  | cons first rest ih =>
      let next := (first.edge.toList.map CnotEdge.target)
      let prior := (representative (.fork first.left first.right)).toList
      have one : (next ++ prior).Perm
          (first.left.representative.toList ++ first.right.representative.toList) := by
        change ((splitEdge first.left first.right first.separate).toList.map
          CnotEdge.target ++ prior).Perm _
        rw [splitEdge_target]
        exact representative_split first.left first.right
      simp only [edges, parentMask, childMask, List.flatMap_cons, List.map_append]
      exact (interleave next ((edges rest).map CnotEdge.target) prior (parentMask rest)).trans
        (one.append ih)

/-- The exact CNOT targets extend the original mask to one representative of each active child. -/
lemma layer_targets (splits : List (Split encoding height))
    (separate : splits.Pairwise fun first second => Disjoint first.support second.support) :
    ((layer splits separate).edges.map CnotEdge.target ++ parentMask splits).Perm
      (childMask splits) :=
  edges_targets splits

/-- The split produces the next complete mask on an arbitrary dirty target input. -/
lemma layer_propagates_mask (splits : List (Split encoding height))
    (separate : splits.Pairwise fun first second => Disjoint first.support second.support)
    (distinct : ((parentMask splits).map EncodedBit.wire).Nodup) (state : Data) :
    GateSpec.stepList (layer splits separate).gates (flipBits (parentMask splits) state) =
      flipBits (childMask splits) (GateSpec.stepList (layer splits separate).gates state) := by
  rw [(layer splits separate).propagates _ distinct (layer_controls splits separate),
    ← flipBits_append, flipBits_perm (layer_targets splits separate)]

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
