/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Swap

/-!
# Static exchange of two retained blocks beside the same prefix

Both complete semantic coordinates and physical wire positions are mapped.
This is a placement certificate, not an executed permutation or allocation.
-/

namespace QuantumAlg.EncodedBit.FullPlacement

noncomputable section

private def exchangeWires (a b c : Nat) : Fin ((a + b) + c) ≃ Fin ((a + c) + b) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin c))).trans
      ((Equiv.sumAssoc (Fin a) (Fin b) (Fin c)).trans
        ((Equiv.sumCongr (Equiv.refl (Fin a)) (Equiv.sumComm (Fin b) (Fin c))).trans
          ((Equiv.sumAssoc (Fin a) (Fin c) (Fin b)).symm.trans
            ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin b))).trans finSumFinEquiv)))))

private lemma exchangeWires_first (a b c : Nat) (index : Fin a) :
    exchangeWires a b c (Fin.castAdd c (Fin.castAdd b index)) =
      Fin.castAdd b (Fin.castAdd c index) := by
  simp [exchangeWires]

private lemma exchangeWires_middle (a b c : Nat) (index : Fin b) :
    exchangeWires a b c (Fin.castAdd c (Fin.natAdd a index)) =
      Fin.natAdd (a + c) index := by
  simp [exchangeWires]

private lemma exchangeWires_last (a b c : Nat) (index : Fin c) :
    exchangeWires a b c (Fin.natAdd (a + b) index) =
      Fin.castAdd b (Fin.natAdd a index) := by
  simp [exchangeWires]

variable {First Middle Last : Type}
    (first : BinaryLabelEncoding First) (middle : BinaryLabelEncoding Middle)
    (last : BinaryLabelEncoding Last)

private def exchangeGrouping : ((First × Last) × Middle) ≃ ((First × Middle) × Last) where
  toFun state := ((state.1.1, state.2), state.1.2)
  invFun state := ((state.1.1, state.2), state.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The same complete prefix and two existing blocks under a different static grouping. -/
def exchangeRight : FullPlacement (.prod (.prod first middle) last)
    (.prod (.prod first last) middle) :=
  ofGrouping _ _ exchangeGrouping (exchangeWires first.width middle.width last.width) (by
    intro state index
    change (BinaryBasis.bigEndianEquiv ((first.width + last.width) + middle.width)).symm
      (prodEquiv (prodEquiv (first.encode state.1.1, last.encode state.1.2),
        middle.encode state.2)) (exchangeWires first.width middle.width last.width index) =
      (BinaryBasis.bigEndianEquiv ((first.width + middle.width) + last.width)).symm
        (prodEquiv (prodEquiv (first.encode state.1.1, middle.encode state.2),
          last.encode state.1.2)) index
    refine Fin.addCases (m := first.width + middle.width) (n := last.width)
      (fun leading => ?_) (fun suffix => ?_) index
    · refine Fin.addCases (m := first.width) (n := middle.width)
        (fun original => ?_) (fun retained => ?_) leading
      · rw [exchangeWires_first]
        simp only [BinaryBasis.bigEndianEquiv_prod_left]
      · rw [exchangeWires_middle]
        rw [BinaryBasis.bigEndianEquiv_prod_right,
          BinaryBasis.bigEndianEquiv_prod_left, BinaryBasis.bigEndianEquiv_prod_right]
    · rw [exchangeWires_last]
      rw [BinaryBasis.bigEndianEquiv_prod_left, BinaryBasis.bigEndianEquiv_prod_right,
        BinaryBasis.bigEndianEquiv_prod_right])

private lemma exchangeRight_mappedWire (index : Fin ((first.width + middle.width) + last.width)) :
    (exchangeRight first middle last).mappedWire index =
      exchangeWires first.width middle.width last.width index := by
  apply Fin.ext
  exact dite_eq_left index.isLt

/-- The first block keeps every original physical index. -/
lemma exchangeRight_first (index : Fin first.width) :
    (exchangeRight first middle last).mappedWire
      (Fin.castAdd last.width (Fin.castAdd middle.width index)) =
        Fin.castAdd middle.width (Fin.castAdd last.width index) := by
  rw [exchangeRight_mappedWire, exchangeWires_first]

/-- The middle block occupies precisely the complete target suffix. -/
lemma exchangeRight_middle (index : Fin middle.width) :
    (exchangeRight first middle last).mappedWire
      (Fin.castAdd last.width (Fin.natAdd first.width index)) =
        Fin.natAdd (first.width + last.width) index := by
  rw [exchangeRight_mappedWire, exchangeWires_middle]

/-- The final block occupies its actual target position immediately after the prefix. -/
lemma exchangeRight_last (index : Fin last.width) :
    (exchangeRight first middle last).mappedWire
      (Fin.natAdd (first.width + middle.width) index) =
        Fin.castAdd middle.width (Fin.natAdd first.width index) := by
  rw [exchangeRight_mappedWire, exchangeWires_last]

/-- An action on the first two source blocks retains the entire original final block. -/
lemma exchangeRight_step (action : First × Middle → First × Middle)
    (state : (First × Last) × Middle) :
    (exchangeRight first middle last).step (fun pair => (action pair.1, pair.2)) state =
      (((action (state.1.1, state.2)).1, state.1.2), (action (state.1.1, state.2)).2) := rfl

end

end QuantumAlg.EncodedBit.FullPlacement
