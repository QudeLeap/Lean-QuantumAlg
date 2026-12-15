/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Forest.Action
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase

/-! # Transposed fixed intervals accumulate the exact original selected parity -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {height : Nat}

private lemma parity_perm {first second : List (EncodedBit encoding)}
    (permutation : first.Perm second) (state : Data) :
    bitParity first state = bitParity second state := by
  induction permutation with
  | nil => rfl
  | cons bit _ ih => exact congrArg (fun parity => bit.get state ^^ parity) ih
  | swap left right tail =>
      simp only [bitParity]
      rw [← Bool.xor_assoc, ← Bool.xor_assoc, Bool.xor_comm (right.get state) (left.get state)]
  | trans _ _ first second => exact first.trans second

private lemma layer_read (forest : Forest encoding (height + 1)) (state : Data) :
    bitParity forest.representatives (GateSpec.stepList forest.layer.transpose.gates state) =
      bitParity forest.descend.representatives state := by
  let groups := splits forest.intervals forest.distinct
  have parent : parentMask groups = forest.representatives :=
    split_parentMask forest.intervals forest.distinct
  have child : childMask groups = forest.descend.representatives :=
    split_childMask forest.intervals forest.distinct
  have controls : ∀ edge ∈ forest.layer.edges,
      edge.control.wire ∈ forest.representatives.map EncodedBit.wire := by
    rw [← parent]
    exact layer_controls groups (split_support_apart forest.intervals forest.distinct)
  have targets := layer_targets groups (split_support_apart forest.intervals forest.distinct)
  rw [parent, child] at targets
  exact (forest.layer.transpose_parity _ (representatives_distinct forest) controls state).trans
    (parity_perm (List.perm_append_comm.trans targets) state)

/-- The native fan-in reads the complete mask without changing its original support. -/
lemma Forest.parity (forest : Forest encoding height) (state : Data) :
    bitParity forest.representatives
      (GateSpec.stepList (layerWordGates (parityFanInWord forest.layers)) state) =
      bitParity forest.mask state := by
  induction height generalizing state with
  | zero =>
      change bitParity forest.representatives state = bitParity forest.mask state
      exact congrArg (fun mask => bitParity mask state) (leaf_mask forest.intervals)
  | succ height ih =>
      have gates : layerWordGates (parityFanInWord forest.layers) =
          layerWordGates (parityFanInWord forest.descend.layers)
            ++ forest.layer.transpose.gates := by
        simp only [Forest.layers, parityFanInWord, List.reverse_cons, List.map_append,
          List.map_cons,
          List.map_nil, layerWordGates, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      rw [gates, GateSpec.stepList_append, layer_read, ih, descend_mask]

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
