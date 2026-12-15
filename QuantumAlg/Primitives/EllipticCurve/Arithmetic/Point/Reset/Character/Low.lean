/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Field
import all QuantumAlg.Primitives.WalshHadamard.Mathematics
import Mathlib.Data.Finset.Card

/-!
# Full measured masks on a target with zero high bits

Only the computed target has zero high bits. Every complete mask, including
all masks with nonzero high bits, retains the same low-word character.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Character

noncomputable section

open WalshHadamard

/-- The boundary property of a computed target, independent of its measured mask. -/
def HighZero {capacity : Nat} (fieldWidth : Nat) (target : Fin (2 ^ capacity)) : Prop :=
  ∀ index : Fin capacity, fieldWidth ≤ index.val → target.val.testBit index.val = false

lemma dotParity_low {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (mask target : Fin (2 ^ capacity)) (high : HighZero fieldWidth target) :
    dotParity mask target =
      dotParity (Frame.Field.lowWord fieldWidth mask) (Frame.Field.lowWord fieldWidth target) := by
  have cardinality :
      (Finset.univ.filter (fun index : Fin fieldWidth =>
        bit (Frame.Field.lowWord fieldWidth mask) index &&
          bit (Frame.Field.lowWord fieldWidth target) index)).card =
      (Finset.univ.filter (fun index : Fin capacity =>
        bit mask index && bit target index)).card := by
    apply Finset.card_bij (fun index _ => Fin.castLE within index)
    · intro index member
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [bit, Frame.Field.lowWord_testBit, Fin.val_castLE] using
        (Finset.mem_filter.mp member).2
    · intro first _ second _ same
      exact Fin.ext (congrArg (fun position : Fin capacity => position.val) same)
    · intro index member
      have active : (bit mask index && bit target index) = true :=
        (Finset.mem_filter.mp member).2
      have targetActive : target.val.testBit index.val = true := by
        have both : bit mask index = true ∧ bit target index = true := by
          simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using active
        exact both.2
      have below : index.val < fieldWidth := by
        by_contra notBelow
        have zero := high index (Nat.le_of_not_gt notBelow)
        rw [zero] at targetActive
        contradiction
      refine ⟨⟨index.val, below⟩, ?_, ?_⟩
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, bit,
          Frame.Field.lowWord_testBit] using active
      · exact Fin.ext rfl
  unfold dotParity
  rw [cardinality]

lemma walshSign_low {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (mask target : Fin (2 ^ capacity)) (high : HighZero fieldWidth target) :
    walshSign mask target =
      walshSign (Frame.Field.lowWord fieldWidth mask) (Frame.Field.lowWord fieldWidth target) := by
  unfold walshSign
  rw [dotParity_low within mask target high]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Character
