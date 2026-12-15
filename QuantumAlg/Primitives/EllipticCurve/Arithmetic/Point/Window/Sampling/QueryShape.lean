/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index

/-!
# Actual unlookup split bounded by the physical result word

The source digit and its chronological position stay unchanged. Its preferred
balanced low group is capped by the binary logarithm of the actual result
width, so every unary position embeds into a real reset result system. The
positive-result boundary is explicit; no result system exists at width zero.
This shape alone neither performs a reset nor asserts that a word is clear.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

namespace WindowIndex

variable {totalBits : Nat}

/-- Actual low group fits both the preferred balanced split and the physical result word. -/
def queryLowWidth (index : WindowIndex totalBits) (resultWidth : Nat) : Nat :=
  min index.lowWidth resultWidth.log2

/-- All remaining address bits retain their original high-to-low order. -/
def queryHighRemaining (index : WindowIndex totalBits) (resultWidth : Nat) : Nat :=
  index.lowerWidth - index.queryLowWidth resultWidth

lemma queryLow_le_preferred (index : WindowIndex totalBits) (resultWidth : Nat) :
    index.queryLowWidth resultWidth ≤ index.lowWidth := Nat.min_le_left _ _

lemma queryLow_bound (index : WindowIndex totalBits) (resultWidth : Nat) :
    index.queryLowWidth resultWidth ≤ 8 :=
  (index.queryLow_le_preferred resultWidth).trans index.lowBound

/-- The unary bank uses only real existing result positions at every positive result width. -/
lemma queryUnary_fits (index : WindowIndex totalBits) (resultWidth : Nat)
    (positive : 0 < resultWidth) : 2 ^ index.queryLowWidth resultWidth ≤ resultWidth := by
  exact (Nat.le_log2 (Nat.ne_of_gt positive)).mp (Nat.min_le_right _ _)

lemma queryAddressWidth (index : WindowIndex totalBits) (resultWidth : Nat) :
    index.queryHighRemaining resultWidth + index.queryLowWidth resultWidth =
      index.lowerWidth := by
  have preferred := index.addressWidth
  have capped := index.queryLow_le_preferred resultWidth
  unfold queryHighRemaining
  omega

lemma queryAddressBound (index : WindowIndex totalBits) (resultWidth : Nat) :
    index.queryHighRemaining resultWidth + index.queryLowWidth resultWidth ≤ 15 :=
  (index.queryAddressWidth resultWidth).le.trans index.lowerWidth_bound

/-- If the preferred group already fits, the actual split is unchanged. -/
lemma querySplit_of_preferred_fits (index : WindowIndex totalBits) (resultWidth : Nat)
    (positive : 0 < resultWidth) (fits : 2 ^ index.lowWidth ≤ resultWidth) :
    index.queryLowWidth resultWidth = index.lowWidth ∧
      index.queryHighRemaining resultWidth = index.highRemaining := by
  have low : index.queryLowWidth resultWidth = index.lowWidth :=
    Nat.min_eq_left ((Nat.le_log2 (Nat.ne_of_gt positive)).mpr fits)
  exact ⟨low, by unfold queryHighRemaining highRemaining; rw [low]⟩

/-- An enable-only digit keeps both address groups empty at every result width. -/
lemma querySingleBit_widths (index : WindowIndex totalBits) (resultWidth : Nat)
    (single : index.singleBit) :
    index.queryLowWidth resultWidth = 0 ∧ index.queryHighRemaining resultWidth = 0 := by
  obtain ⟨lower, low, _⟩ := index.singleBit_widths single
  simp only [queryLowWidth, queryHighRemaining, lower, low, Nat.zero_min, Nat.sub_self]
  exact ⟨trivial, trivial⟩

/-- The actual unary target is a subset of the real result word, with no added subsystem. -/
def queryLowResult (index : WindowIndex totalBits) (resultWidth : Nat)
    (positive : 0 < resultWidth) :
    Fin (2 ^ index.queryLowWidth resultWidth) ↪ Fin resultWidth where
  toFun bit := ⟨bit.val, lt_of_lt_of_le bit.isLt (index.queryUnary_fits resultWidth positive)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (fun bit : Fin resultWidth => bit.val) same)

lemma queryLowResult_val (index : WindowIndex totalBits) (resultWidth : Nat)
    (positive : 0 < resultWidth) (bit : Fin (2 ^ index.queryLowWidth resultWidth)) :
    (index.queryLowResult resultWidth positive bit).val = bit.val := rfl

end WindowIndex

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
