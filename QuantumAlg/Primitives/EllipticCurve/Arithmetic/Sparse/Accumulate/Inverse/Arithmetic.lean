/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Arithmetic

/-! # (Canonical params) modular difference for the complete actual multiply-accumulate adjoint -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Inverse

variable (params : Parameters)

def differenceWord (source multiplier target : (Word params)) (selected : Bool) : (Word params) :=
  if selected then
    ⟨(target.val + (modulus params) - (source.val * multiplier.val) % (modulus params)) %
        (modulus params),
      (Nat.mod_lt _ (modulus_positive params)).trans (modulus_lt_capacity params)⟩
  else target

lemma differenceWord_canonical (source multiplier target : (Word params)) (selected : Bool)
    (canonical : (Canonical params) target) : (Canonical params) ((differenceWord params) source
        multiplier target selected) :=
  by cases selected with
  | false => exact canonical
  | true => exact Nat.mod_lt _ (modulus_positive params)

private lemma add_difference {modulusValue target product : Nat}
    (canonical : target < modulusValue) (productBound : product % modulusValue < modulusValue) :
    ((target + modulusValue - product % modulusValue) % modulusValue + product) % modulusValue =
        target := by
  calc
    _ = ((target + modulusValue - product % modulusValue) % modulusValue + product %
        modulusValue) % modulusValue :=
      (Nat.add_mod_mod _ _ _).symm
    _ = target := by
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt canonical]

/-- Forward MAC of the modular difference returns every original canonical accumulator. -/
lemma accumulated_difference (source multiplier target : (Word params)) (selected : Bool)
    (canonical : (Canonical params) target) :
    (accumulatedWord params) source multiplier ((differenceWord params) source multiplier target
        selected)
      selected = target := by
  cases selected with
  | false => rfl
  | true =>
      apply Fin.ext
      exact add_difference canonical (Nat.mod_lt _ (modulus_positive params))

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Inverse
