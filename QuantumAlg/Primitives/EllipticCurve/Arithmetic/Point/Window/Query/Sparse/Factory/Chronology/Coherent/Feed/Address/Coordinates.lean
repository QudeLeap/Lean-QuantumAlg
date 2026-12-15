/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Address

/-! # The actual physical digit is the corresponding original logical window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open EncodedBit EncodedBit.WindowLookup QuantumFourierTransform.Semiclassical Window.Source

noncomputable section

private lemma binary_label_of_coordinates {active : Nat} (digit : Bits active)
    (label : Fin (2 ^ active))
    (reads : ∀ bit, tupleCoordinates active digit bit =
      finTwoEquiv.symm (label.val.testBit bit.rev.val)) :
    binaryEquiv active digit = label := by
  apply (BinaryBasis.bigEndianEquiv active).symm.injective
  funext bit
  exact (reads bit).trans (BinaryBasis.bigEndianEquiv_symm_value active label bit).symm

private lemma reverse_window_offset (full low active bit : Nat)
    (available : active ≤ full - low) (inside : bit < active) :
    full - 1 - (full - low - active + bit) = low + (active - (bit + 1)) := by
  omega

private lemma reverse_window_coordinate {full low active start : Nat}
    (available : active ≤ full - low) (startAt : start = full - low - active)
    (bit : Fin active) :
    full - 1 - (start + bit.val) = low + bit.rev.val := by
  rw [startAt, Fin.val_rev]
  exact reverse_window_offset full low active bit.val available bit.isLt

private def chronological_window_digit_positions {totalBits active : Nat}
    (index : Sampling.WindowIndex totalBits) (width : index.activeWidth = active) :=
  let low := Nat.mul 16 index.logical.val
  let remaining := Nat.sub totalBits low
  let available : active ≤ remaining := width ▸ (Nat.min_le_right 16 remaining)
  let startAt : Eq index.start (Nat.sub remaining active) :=
    congrArg (fun active : Nat => Nat.sub remaining active) width
  PLift.up (@reverse_window_coordinate totalBits low active index.start available startAt)

private def chronological_query_digit_of_coordinates {totalBits : Nat}
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (capacity : Nat)
    (digit : Bits (index.queryHighRemaining capacity + index.queryLowWidth capacity + 1))
    (matched : ∀ bit, tupleCoordinates _ digit bit = finTwoEquiv.symm
      ((if index.stream.val = 0 then branch.1.val else branch.2.val).testBit
        (totalBits - 1 - (index.start + bit.val)))) :=
  let active := index.queryHighRemaining capacity + index.queryLowWidth capacity + 1
  let width : index.activeWidth = active := original_query_active_width index capacity
  let positions := (chronological_window_digit_positions index width).down
  let selected := if index.stream.val = 0 then branch.1.val else branch.2.val
  let reads (bit : Fin active) :=
    let within : bit.rev.val < index.activeWidth := bit.rev.isLt.trans_eq width.symm
    let position := positions bit
    let original := (@chronological_query_digit_bit totalBits branch index capacity bit.rev.val
      within).symm
    (matched bit).trans (congrArg finTwoEquiv.symm
      ((congrArg (fun index => selected.testBit index) position).trans original))
  PLift.up (@binary_label_of_coordinates active digit
    (originalWindowQueryDigit branch index capacity) reads)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
