/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Forest.Action
import Lean.Elab.Tactic.Omega

/-! # The selected physical mask and its fixed dyadic interval boundaries -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Absent entries pad the fixed physical order and never select a target. -/
def ofPositions : (height : Nat) → List (Option (EncodedBit encoding)) →
    MaskTree encoding height
  | 0, positions => .leaf (positions.headD none)
  | height + 1, positions => .fork
      (ofPositions height (positions.take (2 ^ height)))
      (ofPositions height (positions.drop (2 ^ height)))

/-- The dyadic view retains every active original wire in its original order. -/
lemma ofPositions_activeBits (height : Nat) (positions : List (Option (EncodedBit encoding)))
    (covered : positions.length ≤ 2 ^ height) :
    (ofPositions height positions).activeBits = positions.filterMap id := by
  induction height generalizing positions with
  | zero =>
      cases positions with
      | nil => rfl
      | cons bit rest =>
          have empty : rest.length = 0 := by
            simp only [pow_zero, List.length_cons] at covered
            omega
          rw [List.length_eq_zero_iff] at empty
          subst rest
          cases bit <;> rfl
  | succ height ih =>
      rw [pow_succ] at covered
      have leftCovered : (positions.take (2 ^ height)).length ≤ 2 ^ height := by
        rw [List.length_take]
        exact Nat.min_le_left _ _
      have rightCovered : (positions.drop (2 ^ height)).length ≤ 2 ^ height := by
        rw [List.length_drop]
        omega
      rw [ofPositions, activeBits, ih _ leftCovered, ih _ rightCovered,
        ← List.filterMap_append, List.take_append_drop]

/-- A split's representative is the first active child in the same physical order. -/
lemma representative_eq_head {height : Nat} (tree : MaskTree encoding height) :
    tree.representative = tree.activeBits.head? := by
  induction tree with
  | leaf bit => cases bit <;> rfl
  | fork left right first second =>
      rw [representative, activeBits, first, second]
      cases left.activeBits <;> rfl

/-- The pure layer forest starts from the single complete original target interval. -/
def selectedForest (height : Nat) (positions : List (Option (EncodedBit encoding)))
    (covered : positions.length ≤ 2 ^ height)
    (unique : ((positions.filterMap id).map EncodedBit.wire).Nodup) :
    Forest encoding height where
  intervals := [ofPositions height positions]
  distinct := by
    simpa only [wires, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ofPositions_activeBits height positions covered] using unique

/-- The forest mask is exactly the ordered projection of the active source positions. -/
lemma selectedForest_mask (height : Nat) (positions : List (Option (EncodedBit encoding)))
    (covered : positions.length ≤ 2 ^ height)
    (unique : ((positions.filterMap id).map EncodedBit.wire).Nodup) :
    (selectedForest height positions covered unique).mask = positions.filterMap id := by
  simp only [selectedForest, Forest.mask, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ofPositions_activeBits height positions covered]

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
