/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Digit.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Digit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set
import all QuantumAlg.Primitives.QFT.Semiclassical.Coordinates
import all QuantumAlg.Util.FinPow.BitReverse

/-! # The selected physical wire bits and original logical table address agree -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open EncodedBit EncodedBit.WindowLookup QuantumFourierTransform.Semiclassical Window.Source

noncomputable section

private lemma actual_query_digit_of_bits (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (state : Raw capacity) (digit : Bits (width + 1))
    (readBits : ∀ bit, (digitBit capacity stream width bounded bit).get state =
      finTwoEquiv (tupleCoordinates (width + 1) digit bit)) :
    RuntimeTable.index ((streamBit capacity stream).get state)
      ((selector capacity stream width bounded).addressLabelAt width 0 (by omega) 0
        (by omega) state) = binaryEquiv (width + 1) digit := by
  let words := Enable.layout capacity stream width bounded
  let original := binaryEquiv (width + 1) digit
  let reversed := qftReverseBits (width + 1) original
  have reads (bit : Fin (width + 1)) :
      (words.source.bit bit).get state = reversed.val.testBit bit.val := by
    change (digitBit capacity stream width bounded bit).get state = _
    rw [readBits bit]
    change finTwoEquiv ((BinaryBasis.bigEndianEquiv (width + 1)).symm original bit) = _
    rw [BinaryBasis.bigEndianEquiv_symm_value, Equiv.apply_symm_apply, qftReverseBits_testBit]
  have fixed := resultSetConstant_self (encoding_surjective capacity) words.source
    words.source_injective reversed state reads
  have result := digit_set_table_index capacity stream width bounded reversed state
  dsimp only at result
  rw [fixed, qftReverseBits_involutive] at result
  exact result

private lemma unsigned_radix_digit_bit (value logical bit : Nat) (active : bit < 16) :
    (Nat.FixedWidth.Radix.digit (2 ^ 16) value logical).testBit bit =
      value.testBit (16 * logical + bit) := by
  unfold Nat.FixedWidth.Radix.digit
  rw [← Nat.pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    decide_eq_true active, Bool.true_and, Nat.testBit_shiftRight]

private lemma chronological_query_digit_bit {totalBits : Nat}
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (capacity : Nat) (bit : Nat) (within : bit < index.activeWidth) :
    (originalWindowQueryDigit branch index capacity).val.testBit bit =
      (if index.stream.val = 0 then branch.1.val else branch.2.val).testBit
        (16 * index.logical.val + bit) := by
  have active := within.trans_le index.activeWidth_bound
  unfold originalWindowQueryDigit Sampling.WindowIndex.row
  dsimp only
  by_cases first : index.stream.val = 0
  · simp only [first, ↓reduceIte, ExceptionalOffsetAveraging.Window.address, Fin.val_castAdd,
      index.logical.isLt]
    exact unsigned_radix_digit_bit branch.1.val index.logical.val bit active
  · simp only [first, ↓reduceIte, ExceptionalOffsetAveraging.Window.address, Fin.val_natAdd]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact unsigned_radix_digit_bit branch.2.val index.logical.val bit active


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
