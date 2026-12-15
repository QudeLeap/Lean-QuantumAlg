/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Positions
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Forest.Count
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Parity
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase.Word

/-! # Actual unsigned mask bit positions in the original physical target word -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}

private lemma filterMap_marked {Index Target : Type} (indices : List Index)
    (active : Index → Bool) (target : Index → Target) :
    ((indices.map fun index => if active index then some (target index) else none).filterMap id) =
      (indices.filter active).map target := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      simp only [List.filterMap_map, Function.id_comp] at ih ⊢
      cases same : active index <;> simp [same, ih]

/-- Mark the real unsigned word positions without removing its inactive physical locations. -/
def markWord (target : Word encoding width) (constant : Fin (2 ^ width)) :
    List (Option (EncodedBit encoding)) :=
  (List.ofFn fun index : Fin width => index).map
    (fun index => if constant.val.testBit index.val then some (target.bit index) else none)

/-- The marked mask agrees with the original exact constant-XOR target order. -/
lemma markWord_filter (target : Word encoding width) (constant : Fin (2 ^ width)) :
    (markWord target constant).filterMap id = (Word.constantOneIndices constant).map target.bit :=
  filterMap_marked _ _ _

private lemma markWord_length (target : Word encoding width) (constant : Fin (2 ^ width)) :
    (markWord target constant).length = width := by
  simp only [markWord, List.length_map, List.length_ofFn]

private lemma markWord_distinct (target : Word encoding width) (constant : Fin (2 ^ width))
    (distinct : Function.Injective (fun index => (target.bit index).wire)) :
    (((markWord target constant).filterMap id).map EncodedBit.wire).Nodup := by
  rw [markWord_filter, List.map_map]
  exact (Word.constantOneIndices_nodup constant).map distinct

/-- This interpretation retains all original target identities and the fixed interval size. -/
def wordForest (target : Word encoding width) (constant : Fin (2 ^ width))
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (height : Nat) (covered : width ≤ 2 ^ height) : Forest encoding height :=
  selectedForest height (markWord target constant)
    ((markWord_length target constant).trans_le covered)
    (markWord_distinct target constant distinct)

/-- The pure forest uses precisely the target bits toggled by the original program. -/
lemma wordForest_mask (target : Word encoding width) (constant : Fin (2 ^ width))
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (height : Nat) (covered : width ≤ 2 ^ height) :
    (wordForest target constant distinct height covered).mask =
      (Word.constantOneIndices constant).map target.bit := by
  rw [wordForest, selectedForest_mask, markWord_filter]

/-- The forest propagates to the exact original XOR, including arbitrary dirty target data. -/
lemma wordForest_propagates (target : Word encoding width) (constant : Fin (2 ^ width))
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (height : Nat) (covered : width ≤ 2 ^ height) (state : Data) :
    let forest := wordForest target constant distinct height covered
    GateSpec.stepList (layerWordGates forest.layers) (flipBits forest.representatives state) =
      Word.xorConstantStep target constant (GateSpec.stepList (layerWordGates forest.layers)
        state) :=
  let forest := wordForest target constant distinct height covered
  (forest.action state).trans (by
    rw [wordForest_mask, ← constantMaskTarget_prefix, constantMaskTarget_flip])

/-- The transposed forest reads exactly the original parity-phase mask. -/
lemma wordForest_parity (target : Word encoding width) (constant : Fin (2 ^ width))
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (height : Nat) (covered : width ≤ 2 ^ height) (state : Data) :
    let forest := wordForest target constant distinct height covered
    bitParity forest.representatives
      (GateSpec.stepList (layerWordGates (parityFanInWord forest.layers)) state) =
      wordMaskParity target constant state := by
  dsimp only
  rw [Forest.parity, wordForest_mask]
  rfl

/-- The complete original active bit count is conserved by the true selected edges and pivot. -/
lemma wordForest_edgeCount (target : Word encoding width) (constant : Fin (2 ^ width))
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (height : Nat) (covered : width ≤ 2 ^ height) :
    let forest := wordForest target constant distinct height covered
    (forest.layers.map fun layer => layer.edges.length).sum + forest.representatives.length =
      (Word.constantOneIndices constant).length := by
  dsimp only
  rw [Forest.edgeCount, wordForest_mask, List.length_map]

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
