/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Util.Nat.Binary.Arithmetic

/-!
# Full payload bounds from field values and the retained high bit

Reading low field bits does not constrain the remaining physical bit.
A bound on the complete input implies a zero high bit; a bound on the
low output extends to the complete output only when its high bit is zero.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.WordPort

noncomputable section

/-- A field readout equals the full value when the full payload fits the field width. -/
lemma fieldValue_val_of_lt (fieldWidth : Nat) {capacity : Nat} (port : WordPort)
    (state : Frame.Raw capacity) (fits : (port.value state).val < 2 ^ fieldWidth) :
    (port.fieldValue fieldWidth state).val = (port.value state).val := by
  change ((BitVec.equivFin.symm (port.value state)).setWidth fieldWidth).toNat = _
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt fits

/-- A full payload below a field-sized bound has a zero physical high bit. -/
lemma high_bit_false_of_value_bound (w modulus : Nat) (port : WordPort)
    (state : Frame.Raw (w + 1)) (within : modulus ≤ 2 ^ w)
    (bounded : (port.value state).val < modulus) :
    (port.bit (w + 1) (Fin.last w)).get state = false := by
  rw [bit_get]
  exact Nat.testBit_lt_two_pow (bounded.trans_le within)

/-- A zero actual high bit identifies the full value with its low field readout. -/
lemma fieldValue_val_of_high_bit_false (w : Nat) (port : WordPort)
    (state : Frame.Raw (w + 1))
    (high : (port.bit (w + 1) (Fin.last w)).get state = false) :
    (port.fieldValue w state).val = (port.value state).val := by
  apply fieldValue_val_of_lt
  apply Nat.BinaryArithmetic.lt_two_pow_of_lt_two_pow_succ_testBit_false
    (port.value state).isLt
  exact (bit_get (w + 1) port (Fin.last w) state).symm.trans high

/-- A bounded field readout gives a full payload bound when the actual high bit is zero. -/
lemma value_bound_of_field_bound_and_high_bit_false (w modulus : Nat) (port : WordPort)
    (state : Frame.Raw (w + 1))
    (bounded : (port.fieldValue w state).val < modulus)
    (high : (port.bit (w + 1) (Fin.last w)).get state = false) :
    (port.value state).val < modulus := by
  rw [← fieldValue_val_of_high_bit_false w port state high]
  exact bounded

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.WordPort
