/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.TTK.Reflection.Program

/-! # Complete runtime-modulus reflection on the original two actual quantum words -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.RuntimeReflection
noncomputable section

open QuantumAlg.MAU.Addition

/-- Complement plus the actual low-word adder preserves the full first word. -/
lemma complement_add_pair (width : Nat) (modulus input : Fin (2 ^ width)) :
    TTK.lowOutput (modulus, (~~~BitVec.ofFin input).toFin) =
      (modulus, TTK.Reflection.reflected modulus input) := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change (modulus.val + (~~~BitVec.ofFin input).toNat) % 2 ^ width =
      (modulus.val + (2 ^ width - 1 - input.val)) % 2 ^ width
    rw [BitVec.toNat_not, BitVec.toNat_ofFin]

/-- The data word p is the same original modulus, and canonical X has value p-minus-one-minus-X. -/
lemma reflected_value {width : Nat} (modulus input : Fin (2 ^ width))
    (canonical : input.val < modulus.val) :
    (TTK.Reflection.reflected modulus input).val = modulus.val - 1 - input.val :=
  TTK.Reflection.reflected_value modulus input canonical

/-- Both actual control sectors preserve canonicality below the same retained runtime modulus. -/
lemma controlled_reflected_canonical {width : Nat} (modulus input : Fin (2 ^ width))
    (selected : Bool) (canonical : input.val < modulus.val) :
    (if selected then TTK.Reflection.reflected modulus input else input).val < modulus.val := by
  cases selected
  · exact canonical
  · change (TTK.Reflection.reflected modulus input).val < modulus.val
    rw [reflected_value modulus input canonical]
    omega

end
end Point.RuntimeReflection
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
