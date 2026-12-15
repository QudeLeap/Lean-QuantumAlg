/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import all QuantumAlg.Util.Nat.FixedWidth.Modular.NearPower.Double
import Lean.Elab.Tactic.Omega

/-!
# Derived sparse-domain cases for complete odd-modulus doubling

The normalized expansion has positive exponents whenever the complement is odd.
Modulus one and complement one remain explicit cases.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

lemma capacity_at_least_four (params : Parameters) : 4 ≤ capacity params := by
  calc
    4 = 2 ^ 2 := by decide
    _ ≤ capacity params := Nat.pow_le_pow_right (by decide) (atLeastTwo params)

lemma complement_odd_of_modulus_odd (params : Parameters)
    (odd : modulus params % 2 = 1) : complement params % 2 = 1 := by
  have wide := atLeastTwo params
  have capacityEven : capacity params % 2 = 0 :=
    Nat.two_pow_mod_two_eq_zero.mpr (Nat.lt_of_lt_of_le (by decide) wide)
  have sum := modulus_add_complement params
  omega

/-- The nondegenerate cleanup case has enough existing source bits for dirty control work. -/
lemma cleanup_width (params : Parameters) (odd : modulus params % 2 = 1)
    (nontrivial : 1 < modulus params) (notOne : complement params ≠ 1) :
    3 ≤ width params := by
  have oddComplement := complement_odd_of_modulus_odd params odd
  have positive : 0 < complement params := params.complementPositive
  have sum := modulus_add_complement params
  have enough := atLeastTwo params
  by_contra short
  have exactWidth : width params = 2 := by omega
  have exactCapacity : capacity params = 4 :=
    (congrArg (fun w : Nat => (2 : Nat) ^ w) exactWidth).trans (by decide)
  omega

lemma canonical_eq_zero_of_modulus_one (params : Parameters) (one : modulus params = 1)
    (target : Word params) (canonical : Canonical params target) :
    target = ⟨0, Nat.two_pow_pos (width params)⟩ := by
  apply Fin.ext
  change target.val = 0
  change target.val < modulus params at canonical
  rw [one] at canonical
  omega

/-- When the complement is one, a second wrap never occurs at an odd modulus. -/
lemma doubleIntermediate_eq_mod_of_complement_one (params : Parameters)
    (one : complement params = 1) (odd : modulus params % 2 = 1)
    (value : Nat) (canonical : value < modulus params) :
    Nat.FixedWidth.NearPower.doubleIntermediate (modulus params) (capacity params) value =
      (2 * value) % modulus params := by
  have sum : modulus params + 1 = capacity params := by
    simpa only [one] using modulus_add_complement params
  by_cases carry : capacity params ≤ 2 * value
  · rw [Nat.FixedWidth.NearPower.doubleIntermediate, ite_eq_left carry,
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · have even : (2 * value) % 2 = 0 := by omega
    have below : 2 * value < modulus params := by omega
    rw [Nat.FixedWidth.NearPower.doubleIntermediate, ite_eq_right carry,
      Nat.mod_eq_of_lt below]

/-- The complement-one canonical result is supplied by the actual rotation alone. -/
lemma rotatedWord_eq_mod_of_complement_one (params : Parameters)
    (one : complement params = 1) (odd : modulus params % 2 = 1)
    (value : Nat) (canonical : value < modulus params) :
    Nat.FixedWidth.NearPower.rotatedWord (capacity params) value =
      (2 * value) % modulus params := by
  have positive : 0 < complement params := params.complementPositive
  have raw := Nat.FixedWidth.NearPower.rotatedWord_add_even_correction
    positive (modulus_add_complement params) canonical
  have rotation : Nat.FixedWidth.NearPower.rotatedWord (capacity params) value =
      Nat.FixedWidth.NearPower.doubleIntermediate (modulus params) (capacity params) value := by
    simpa only [one, Nat.sub_self, ite_self, Nat.add_zero] using raw
  exact rotation.trans (doubleIntermediate_eq_mod_of_complement_one params one odd value canonical)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
