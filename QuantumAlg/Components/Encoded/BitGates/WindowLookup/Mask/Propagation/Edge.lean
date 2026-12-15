/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Tree

/-! # One exact physical propagation edge when both child intervals are active -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {height : Nat}

private abbrev Separate (left right : MaskTree encoding height) : Prop :=
  ∀ a ∈ left.activeBits, ∀ b ∈ right.activeBits, a.wire ≠ b.wire

/-- Only a split of two nonempty child intervals retains a native CNOT. -/
def splitEdge (left right : MaskTree encoding height) (separate : Separate left right) :
    Option (CnotEdge encoding) :=
  if both : left.representative.isSome ∧ right.representative.isSome then
    some ⟨left.representative.get both.1, right.representative.get both.2,
      separate _ (left.representative_mem (Option.some_get both.1).symm)
        _ (right.representative_mem (Option.some_get both.2).symm)⟩
  else none

private lemma addedRepresentative_of_some (left right : MaskTree encoding height)
    {bit : EncodedBit encoding} (found : left.representative = some bit) :
    addedRepresentative left right = right.representative := by
  rw [addedRepresentative, found]

/-- The edge introduces exactly the right child's new active representative. -/
lemma splitEdge_target (left right : MaskTree encoding height) (separate : Separate left right) :
    (splitEdge left right separate).toList.map CnotEdge.target =
      (addedRepresentative left right).toList := by
  unfold splitEdge
  split
  · rename_i both
    change (some (right.representative.get both.2)).toList =
      (addedRepresentative left right).toList
    exact (congrArg Option.toList (Option.some_get both.2)).trans
      (congrArg Option.toList
        (addedRepresentative_of_some left right (Option.some_get both.1).symm).symm)
  · rename_i missing
    cases leftRead : left.representative <;> cases rightRead : right.representative <;>
      simp [addedRepresentative, leftRead, rightRead, Option.toList] at missing ⊢

private lemma splitEdge_endpoints (left right : MaskTree encoding height)
    (separate : Separate left right) (edge : CnotEdge encoding)
    (member : edge ∈ (splitEdge left right separate).toList) :
    left.representative = some edge.control ∧ right.representative = some edge.target := by
  unfold splitEdge at member
  split at member
  · rename_i both
    simp only [Option.toList, List.mem_singleton] at member
    subst edge
    exact ⟨(Option.some_get both.1).symm, (Option.some_get both.2).symm⟩
  · simp at member

/-- A split's actual control remains active in the incoming interval mask. -/
lemma splitEdge_control (left right : MaskTree encoding height) (separate : Separate left right)
    (edge : CnotEdge encoding) (member : edge ∈ (splitEdge left right separate).toList) :
    edge.control ∈ (representative (.fork left right)).toList := by
  have ends := splitEdge_endpoints left right separate edge member
  simp [representative, ends.1, Option.toList]

/-- Both physical positions lie in the split's original interval. -/
lemma splitEdge_support (left right : MaskTree encoding height) (separate : Separate left right)
    (edge : CnotEdge encoding) (member : edge ∈ (splitEdge left right separate).toList) :
    ∀ wire ∈ edge.support, wire ∈ (activeBits (.fork left right)).map EncodedBit.wire := by
  have ends := splitEdge_endpoints left right separate edge member
  intro wire contained
  simp only [CnotEdge.support, Finset.mem_insert, Finset.mem_singleton] at contained
  rcases contained with rfl | rfl
  · exact List.mem_map.mpr ⟨_, List.mem_append_left _ (left.representative_mem ends.1), rfl⟩
  · exact List.mem_map.mpr ⟨_, List.mem_append_right _ (right.representative_mem ends.2), rfl⟩

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
