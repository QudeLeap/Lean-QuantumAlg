/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.SourceWord

/-! # The original physical edge schedule in terms of ordered intervals -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {height : Nat}

private abbrev Positions (encoding : BinaryLabelEncoding Data) := List (Option
  (EncodedBit encoding))

/-- The representative is the first marked element of any valid physical interval. -/
lemma ofPositions_representative (height : Nat) (positions : Positions encoding)
    (fits : positions.length ≤ 2 ^ height) :
    (ofPositions height positions).representative = (positions.filterMap id).head? := by
  rw [representative_eq_head, ofPositions_activeBits height positions fits]

private def edgePair (identity : EncodedBit encoding → Nat) (edge : CnotEdge encoding) :=
  (identity edge.control, identity edge.target)

private def intervalPair (identity : EncodedBit encoding → Nat)
    (left right : Option (EncodedBit encoding)) : List (Nat × Nat) :=
  match left, right with
  | some a, some b => [(identity a, identity b)]
  | _, _ => []

private lemma splitEdge_pairs (identity : EncodedBit encoding → Nat)
    (left right : MaskTree encoding height) (distinct : Separate left right) :
    ((splitEdge left right distinct).toList.map (edgePair identity)) =
      intervalPair identity left.representative right.representative := by
  unfold splitEdge
  split
  · rename_i both
    change [(identity (left.representative.get both.1),
      identity (right.representative.get both.2))] = _
    have a := (Option.some_get both.1).symm
    have b := (Option.some_get both.2).symm
    exact (congrArg₂ (intervalPair identity) a b).symm
  · rename_i missing
    cases a : left.representative <;> cases b : right.representative <;>
      simp [a, b, intervalPair] at missing ⊢

private def splitPair (identity : EncodedBit encoding → Nat) (height : Nat)
    (positions : Positions encoding) : List (Nat × Nat) :=
  intervalPair identity
    (ofPositions height (positions.take (2 ^ height))).representative
    (ofPositions height (positions.drop (2 ^ height))).representative

private lemma splits_pairs (identity : EncodedBit encoding → Nat)
    (intervals : List (Positions encoding))
    (distinct : (wires (intervals.map (ofPositions (height + 1)))).Nodup) :
    (edges (splits (intervals.map (ofPositions (height + 1))) distinct)).map
      (edgePair identity) = intervals.flatMap (splitPair identity height) := by
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
      simp only [List.map_cons, splits, edges, List.flatMap_cons, List.map_append,
        ofPositions, toSplit, Split.edge]
      erw [splitEdge_pairs, ih]
      rfl

/-- Each layer selects at most one ordered identity pair from the first active marks of a split. -/
lemma Forest.layer_pairs (forest : Forest encoding (height + 1))
    (identity : EncodedBit encoding → Nat) (intervals : List (Positions encoding))
    (same : forest.intervals = intervals.map (ofPositions (height + 1))) :
    forest.layer.edges.map (edgePair identity) = intervals.flatMap (splitPair identity height) := by
  have ⟨trees, distinct⟩ := forest
  change trees = _ at same
  subst trees
  exact splits_pairs identity intervals distinct

private def splitPositions (height : Nat) (intervals : List (Positions encoding)) :
    List (Positions encoding) :=
  intervals.flatMap fun positions => [positions.take (2 ^ height), positions.drop (2 ^ height)]

/-- The next level uses the same ordered interval partition. -/
lemma Forest.descend_intervals (forest : Forest encoding (height + 1))
    (intervals : List (Positions encoding))
    (same : forest.intervals = intervals.map (ofPositions (height + 1))) :
    forest.descend.intervals = (splitPositions height intervals).map (ofPositions height) := by
  change forest.intervals.flatMap children = _
  rw [same]
  clear same forest
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, splitPositions, ofPositions,
        children] at ih ⊢
      exact congrArg₂ List.cons rfl (congrArg₂ List.cons rfl ih)

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
