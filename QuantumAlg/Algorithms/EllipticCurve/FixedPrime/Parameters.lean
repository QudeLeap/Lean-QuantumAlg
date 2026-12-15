/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

/-! # One deterministic arithmetic instance per public field and capacity -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open PrimeFieldShortWeierstrass.Arithmetic

/-- The public field and word width are the only data used to generate the arithmetic. -/
structure Field where
  /-- Public field modulus. -/
  p : Nat
  /-- Allocated field word width, including any leading zeros. -/
  w : Nat
  prime : p.Prime
  large : 3 < p
  fits : p < 2 ^ w

namespace Field

variable (F : Field)

lemma wide : 2 ≤ F.w := by
  have bound := F.large.trans F.fits
  by_contra small
  have le : F.w ≤ 1 := by omega
  exact Nat.not_le_of_lt bound
    ((Nat.pow_le_pow_right Nat.zero_lt_two le).trans (by decide))

/-- Even for a nonminimal capacity the generated modulus is the given field prime. -/
def params : Sparse.Parameters :=
  .ofModulus F.w F.p F.wide F.prime.pos F.fits

lemma modulus : Sparse.modulus F.params = F.p :=
  Sparse.modulus_ofModulus F.w F.p F.wide F.prime.pos F.fits

lemma within : Sparse.width F.params ≤ F.w := Nat.le_refl _

lemma odd : Sparse.modulus F.params % 2 = 1 := by
  rw [F.modulus]
  exact Nat.odd_iff.mp (F.prime.odd_of_ne_two (by have := F.large; omega))

lemma nontrivial : 1 < Sparse.modulus F.params :=
  F.prime.one_lt.trans_eq F.modulus.symm

end Field

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
