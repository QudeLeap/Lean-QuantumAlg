/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Value

/-!
# Independent product and the actual sparse multiplication save

Multiplication saves the original Y times X before the reused inverse-X
segment. The selected source is canonical while the original multiplier
may be any complete binary word. The real selected save changes only the
original complete A payload and retains the full resident history and N.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open EncodedBit

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)

/-- The mathematical complete-capacity product is independent of the actual save program. -/
def product (input numerator : Fin (2 ^ capacity)) : Fin (2 ^ capacity) :=
  ⟨(numerator.val * input.val) % Arithmetic.Sparse.modulus params,
    (Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params)).trans
      ((Arithmetic.Sparse.modulus_lt_capacity params).trans_le
        (Nat.pow_le_pow_right (by decide) within))⟩

/-- Every selected original binary multiplier yields its canonical finite product. -/
lemma sparse_multiplication_product_lt (input numerator : Fin (2 ^ capacity)) :
    (product params within input numerator).val < Arithmetic.Sparse.modulus params :=
  Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params)

/-- The actual original sparse saved word has exactly the independent product value. -/
lemma sparse_multiplication_saved_product (state : Frame.Raw capacity)
    (input numerator : Fin (2 ^ capacity))
    (sourceValue : (Save.Sparse.Selected.source params state).val = input.val)
    (multiplierValue : (Save.Sparse.Selected.multiplier params state).val = numerator.val) :
    Save.Sparse.Selected.extendedProduct params within state =
      product params within input numerator := by
  apply Fin.ext
  change ((Save.Sparse.Selected.multiplier params state).val *
    (Save.Sparse.Selected.source params state).val) % Arithmetic.Sparse.modulus params = _
  rw [sourceValue, multiplierValue]
  rfl

/-- The same saved product recomputes the original canonical numerator under inverse X. -/
lemma sparse_multiplication_quotient_product (input numerator : Fin (2 ^ capacity))
    (coprime : Nat.Coprime input.val (Arithmetic.Sparse.modulus params))
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    Division.quotient params within input (product params within input numerator) = numerator := by
  let : NeZero (Arithmetic.Sparse.modulus params) :=
    ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
  have castProduct :
      ((product params within input numerator).val : ZMod (Arithmetic.Sparse.modulus params)) =
        (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
          (input.val : ZMod (Arithmetic.Sparse.modulus params)) := by
    change (((numerator.val * input.val) % Arithmetic.Sparse.modulus params : Nat) :
      ZMod (Arithmetic.Sparse.modulus params)) = _
    rw [ZMod.natCast_mod, Nat.cast_mul]
  apply Fin.ext
  change (((product params within input numerator).val : ZMod (Arithmetic.Sparse.modulus params)) *
    (input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val = numerator.val
  rw [castProduct, mul_assoc, ZMod.coe_mul_inv_eq_one input.val coprime, mul_one,
    ZMod.val_natCast, Nat.mod_eq_of_lt numeratorBound]

variable (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (selector : Save.Inactive.Selected.Selector capacity)
  (outside : selector.bit.wire ∉
    Set.range (Placement.subsystem within Save.Sparse.Selected.ports).wires)

/-- The real selected save retains the full original label outside the complete product word. -/
lemma sparse_multiplication_save_product_label (state : Frame.Raw capacity)
    (clean : Frame.work1 state = 0) (flags : Save.Sparse.Selected.FlagsClean state)
    (selected : selector.bit.get state = true)
    (input numerator : Fin (2 ^ capacity))
    (sourceValue : (Save.Sparse.Selected.source params state).val = input.val)
    (multiplierValue : (Save.Sparse.Selected.multiplier params state).val = numerator.val)
    (inputBound : input.val < Arithmetic.Sparse.modulus params) :
    Save.Sparse.Selected.step params within odd selector outside state =
      Inversion.Call.withSavedWord (product params within input numerator) state := by
  have canonical : Arithmetic.Sparse.Canonical params
      (Save.Sparse.Selected.source params state) := sourceValue.trans_lt inputBound
  rw [Division.save_active_label params within odd selector outside state clean flags
    canonical selected]
  exact congrArg (fun saved => Inversion.Call.withSavedWord saved state)
    (sparse_multiplication_saved_product params within state input numerator
      sourceValue multiplierValue)

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
