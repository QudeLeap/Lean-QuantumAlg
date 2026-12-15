/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Ports
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Frame
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Address.BitVec
import all QuantumAlg.Util.FinPow.BitReverse

/-!
# Actual digit setter labels and complete unsigned table addresses

The setter numbers the selected physical bits from the least significant
position, while the table decoder reads the stream control followed by the
address in most-significant-first order. Their finite labels differ by the
existing bit-reversal permutation. No physical gate or state restriction is
needed, including for a digit consisting of its control alone.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open EncodedBit EncodedBit.WindowLookup
noncomputable section

/-- The actual full table index is the reversal of the physical setter label. -/
lemma digit_set_table_index (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (digit : Fin (2 ^ (width + 1))) (state : Raw capacity) :
    let changed := resultSetConstant (Enable.layout capacity stream width bounded).source
      digit state
    RuntimeTable.index ((streamBit capacity stream).get changed)
      ((selector capacity stream width bounded).addressLabelAt width 0 (by omega) 0
        (by omega) changed) = qftReverseBits (width + 1) digit := by
  let word := (Enable.layout capacity stream width bounded).source
  let distinct := (Enable.layout capacity stream width bounded).source_injective
  let changed := resultSetConstant word digit state
  let reversed := qftReverseBits (width + 1) digit
  let addressWord := BitVec.ofNat width reversed.val
  have top : (streamBit capacity stream).get changed = digit.val.testBit 0 := by
    simpa only [changed, word, Enable.layout, digitBit_zero] using
      resultSetConstant_get word distinct digit state
        (⟨0, Nat.zero_lt_succ width⟩ : Fin (width + 1))
  have addressBits : ∀ index : Fin width,
      ((selector capacity stream width bounded).address index).get changed =
        addressWord.getMsbD index.val := by
    intro index
    change (word.bit index.succ).get changed = _
    rw [resultSetConstant_get word distinct]
    rw [BitVec.getMsbD_eq_getLsbD]
    simp only [index.isLt, decide_true, Bool.true_and]
    change digit.val.testBit (index.val + 1) =
      (reversed.val % 2 ^ width).testBit (width - 1 - index.val)
    rw [Nat.testBit_mod_two_pow,
      decide_eq_true (show width - 1 - index.val < width by omega), Bool.true_and]
    have reverseBit := qftReverseBits_testBit (width + 1) digit
      ⟨width - 1 - index.val, by omega⟩
    have reverseIndex :
        (⟨width - 1 - index.val, by omega⟩ : Fin (width + 1)).rev.val = index.val + 1 := by
      rw [Fin.val_rev]
      dsimp only
      omega
    rw [reverseIndex] at reverseBit
    exact reverseBit.symm
  have address := (selector capacity stream width bounded).addressLabelAt_bitVec
    addressWord changed addressBits
  have high : reversed.val.testBit width = digit.val.testBit 0 := by
    have bit := qftReverseBits_testBit (width + 1) digit ⟨width, by omega⟩
    simpa only [Fin.rev, Nat.add_sub_cancel_right, Nat.sub_self] using bit
  have split := SelectorFrame.mod_two_pow_succ_bit reversed.val width
  rw [Nat.mod_eq_of_lt reversed.isLt, high] at split
  change RuntimeTable.index ((streamBit capacity stream).get changed)
    ((selector capacity stream width bounded).addressLabelAt width 0 (by omega) 0
      (by omega) changed) = reversed
  rw [address]
  apply Fin.ext
  change reversed.val % 2 ^ width +
    (if (streamBit capacity stream).get changed then 2 ^ width else 0) = reversed.val
  rw [top]
  exact (Nat.add_comm _ _).trans split.symm

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
