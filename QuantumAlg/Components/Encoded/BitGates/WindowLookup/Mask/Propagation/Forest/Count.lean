/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Forest.Action
import Lean.Elab.Tactic.Omega

/-! # Count the exact physical edges of the complete selected mask schedule -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {height : Nat}

private lemma layer_edges (forest : Forest encoding (height + 1)) :
    forest.layer.edges.length + forest.representatives.length =
      forest.descend.representatives.length := by
  let groups := splits forest.intervals forest.distinct
  have incoming : parentMask groups = forest.representatives :=
    split_parentMask forest.intervals forest.distinct
  have outgoing : childMask groups = forest.descend.representatives :=
    split_childMask forest.intervals forest.distinct
  have size := (layer_targets groups
    (split_support_apart forest.intervals forest.distinct)).length_eq
  rw [List.length_append, List.length_map, incoming, outgoing] at size
  exact size

/-- One native edge is charged for each new representative the layers create. -/
lemma Forest.edgeCount (forest : Forest encoding height) :
    (forest.layers.map fun layer => layer.edges.length).sum + forest.representatives.length =
      forest.mask.length := by
  induction height with
  | zero =>
      rw [Forest.layers]
      simp only [List.map_nil, List.sum_nil, zero_add]
      exact congrArg List.length (leaf_mask forest.intervals)
  | succ height ih =>
      have adjacent := layer_edges forest
      have lower := ih forest.descend
      rw [descend_mask] at lower
      rw [Forest.layers]
      simp only [List.map_cons, List.sum_cons]
      omega

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
