/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Layer
import Mathlib.Data.List.Nodup

/-! # One complete parallel split at each fixed height of the original mask -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {height : Nat}

private def wires (trees : List (MaskTree encoding height)) : List (Fin encoding.width) :=
  trees.flatMap fun tree => tree.activeBits.map EncodedBit.wire

/-- One original mask may only use each physical wire once. -/
structure Forest (encoding : BinaryLabelEncoding Data) (height : Nat) where
  intervals : List (MaskTree encoding height)
  distinct : (wires intervals).Nodup

private def children : MaskTree encoding (height + 1) → List (MaskTree encoding height)
  | .fork left right => [left, right]

private lemma children_wires (tree : MaskTree encoding (height + 1)) :
    wires (children tree) = wires [tree] := by
  cases tree with
  | fork left right =>
      simp only [wires, children, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        activeBits, List.map_append]

private lemma descend_wires (trees : List (MaskTree encoding (height + 1))) :
    wires (trees.flatMap children) = wires trees := by
  induction trees with
  | nil => rfl
  | cons first rest ih =>
      change List.flatMap _ (children first ++ rest.flatMap children) = _
      rw [List.flatMap_append]
      have firstWires : wires (children first) = first.activeBits.map EncodedBit.wire := by
        simpa only [wires, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          using children_wires first
      exact congrArg₂ List.append firstWires ih

/-- Splitting changes the interval boundaries without changing any active original positions. -/
def Forest.descend (forest : Forest encoding (height + 1)) : Forest encoding height :=
  ⟨forest.intervals.flatMap children, by
    rw [descend_wires]
    exact forest.distinct⟩

private lemma divide_distinct (left right : MaskTree encoding height)
    (distinct : ((left.activeBits ++ right.activeBits).map EncodedBit.wire).Nodup) :
    ∀ a ∈ left.activeBits, ∀ b ∈ right.activeBits, a.wire ≠ b.wire := by
  rw [List.map_append] at distinct
  have apart := (List.nodup_append'.mp distinct).2.2
  intro a first b second equal
  have inLeft : a.wire ∈ left.activeBits.map EncodedBit.wire :=
    List.mem_map.mpr ⟨a, first, rfl⟩
  have inRight : a.wire ∈ right.activeBits.map EncodedBit.wire :=
    List.mem_map.mpr ⟨b, second, equal.symm⟩
  exact List.disjoint_left.mp apart inLeft inRight

private def toSplit (tree : MaskTree encoding (height + 1))
    (distinct : (wires [tree]).Nodup) : Split encoding height :=
  match tree with
  | .fork left right => ⟨left, right, divide_distinct left right
      (by simpa only [wires, List.flatMap_cons, List.flatMap_nil, List.append_nil, activeBits]
        using distinct)⟩

private lemma toSplit_support (tree : MaskTree encoding (height + 1))
    (distinct : (wires [tree]).Nodup) :
    (toSplit tree distinct).support = (wires [tree]).toFinset := by
  cases tree with
  | fork left right =>
      simp only [toSplit, Split.support, wires, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]

private def splits : (trees : List (MaskTree encoding (height + 1))) →
    (wires trees).Nodup → List (Split encoding height)
  | [], _ => []
  | first :: rest, distinct =>
      have parts := List.nodup_append'.mp distinct
      toSplit first (by
        simpa only [wires, List.flatMap_cons, List.flatMap_nil, List.append_nil] using parts.1) ::
        splits rest parts.2.1

private lemma split_support_mem {trees : List (MaskTree encoding (height + 1))}
    (distinct : (wires trees).Nodup) (split : Split encoding height)
    (present : split ∈ splits trees distinct) :
    ∀ wire ∈ split.support, wire ∈ wires trees := by
  induction trees with
  | nil => simp [splits] at present
  | cons first rest ih =>
      simp only [splits, List.mem_cons] at present
      rcases present with rfl | remaining
      · intro wire member
        rw [toSplit_support] at member
        exact List.mem_append_left _ (by
          simpa only [wires, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            using List.mem_toFinset.mp member)
      · intro wire member
        exact List.mem_append_right _ (ih _ remaining wire member)

private lemma split_support_apart (trees : List (MaskTree encoding (height + 1)))
    (distinct : (wires trees).Nodup) :
    (splits trees distinct).Pairwise fun left right => Disjoint left.support right.support := by
  induction trees with
  | nil => exact .nil
  | cons first rest ih =>
      simp only [splits, List.pairwise_cons]
      refine ⟨?_, ih _⟩
      intro later present
      apply Finset.disjoint_left.mpr
      intro wire initial remaining
      rw [toSplit_support] at initial
      have parts := List.nodup_append'.mp distinct
      apply List.disjoint_left.mp parts.2.2
      · simpa only [wires, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          using List.mem_toFinset.mp initial
      · exact split_support_mem parts.2.1 later present wire remaining

/-- The next native layer selects at most one edge per originally disjoint interval. -/
def Forest.layer (forest : Forest encoding (height + 1)) : CnotLayer encoding :=
  MaskTree.layer (splits forest.intervals forest.distinct)
    (split_support_apart forest.intervals forest.distinct)

/-- A complete physical mask obtains one concurrent layer from each level. -/
def Forest.layers : {height : Nat} → Forest encoding height → List (CnotLayer encoding)
  | 0, _ => []
  | _ + 1, forest => forest.layer :: forest.descend.layers

/-- The whole collection contains the original number of depth steps, including empty layers. -/
lemma Forest.layers_length (forest : Forest encoding height) : forest.layers.length = height := by
  induction height with
  | zero => rfl
  | succ height ih =>
      change forest.descend.layers.length + 1 = height + 1
      exact congrArg (· + 1) (ih forest.descend)

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
