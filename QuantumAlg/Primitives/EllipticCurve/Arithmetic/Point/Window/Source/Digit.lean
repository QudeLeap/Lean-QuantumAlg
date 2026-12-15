module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape

/-! # Original backend-neutral window digit mathematics

These are the same accepted mathematical declarations and computational values.
They preserve every original branch, index, scalar bound and signed row.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Source

lemma original_window_digit_bound {totalBits : Nat} (value : Fin (2 ^ totalBits))
    (index : Sampling.WindowIndex totalBits) :
    Nat.FixedWidth.Radix.digit (2 ^ 16) value.val index.logical.val < 2 ^ index.activeWidth := by
  by_cases complete : index.full
  · rw [index.activeWidth_full complete]
    exact Nat.mod_lt _ (Nat.two_pow_pos 16)
  · have within := index.logical.isLt
    have tail : totalBits % 16 ≠ 0 := by
      intro zero
      have count := Nat.FixedWidth.Window.Chronology.windowCount_of_remainder_zero zero
      change index.logical.val < Nat.FixedWidth.Window.Chronology.windowCount totalBits 16 at within
      rw [count] at within
      exact complete within
    have last : index.logical.val = totalBits / 16 := by
      change index.logical.val < Nat.FixedWidth.Window.Chronology.windowCount totalBits 16 at within
      rw [Nat.FixedWidth.Window.Chronology.windowCount_of_remainder_ne_zero tail] at within
      change ¬ index.logical.val < totalBits / 16 at complete
      omega
    have active : index.activeWidth = totalBits % 16 := by
      change Nat.FixedWidth.Window.Chronology.activeWidth totalBits 16 index.logical.val = _
      rw [last, Nat.FixedWidth.Window.Chronology.activeWidth_tail totalBits 16 (by decide)]
    apply Nat.FixedWidth.Radix.binary_tail_digit_lt_of_width _ value.isLt
    have decomposition := Nat.mod_add_div totalBits 16
    rw [last, active]
    omega

lemma original_window_address_bound {totalBits : Nat}
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits) :
    ExceptionalOffsetAveraging.Window.address (2 ^ 16) (Sampling.windowCount totalBits)
      (branch.1.val, branch.2.val) index.row < 2 ^ index.activeWidth := by
  by_cases first : index.stream.val = 0
  · simp only [Sampling.WindowIndex.row, first, ↓reduceIte,
      ExceptionalOffsetAveraging.Window.address, Fin.val_castAdd, index.logical.isLt, ↓reduceIte]
    exact original_window_digit_bound branch.1 index
  · simp only [Sampling.WindowIndex.row, first, ↓reduceIte,
      ExceptionalOffsetAveraging.Window.address, Fin.val_natAdd]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact original_window_digit_bound branch.2 index

lemma original_query_active_width {totalBits : Nat} (index : Sampling.WindowIndex totalBits)
    (capacity : Nat) :
    index.activeWidth = index.queryHighRemaining capacity + index.queryLowWidth capacity + 1 := by
  have partition := index.queryAddressWidth capacity
  have positive := index.activeWidth_positive
  unfold Sampling.WindowIndex.lowerWidth at partition
  omega

def originalWindowQueryDigit {totalBits : Nat}
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (capacity : Nat) :
    Fin (2 ^ (index.queryHighRemaining capacity + index.queryLowWidth capacity + 1)) :=
  ⟨ExceptionalOffsetAveraging.Window.address (2 ^ 16) (Sampling.windowCount totalBits)
    (branch.1.val, branch.2.val) index.row, by
      rw [← original_query_active_width index capacity]
      exact original_window_address_bound branch index⟩

end Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
