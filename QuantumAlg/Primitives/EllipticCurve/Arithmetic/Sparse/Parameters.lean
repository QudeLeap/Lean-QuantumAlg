/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.Nat.FixedWidth.Modular.NearPower.Carry
import all QuantumAlg.Util.Nat.FixedWidth.Modular.SignedPowers
import Lean.Elab.Tactic.Omega

/-!
# Explicit sparse-complement arithmetic parameters
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse

noncomputable section

/-- Word capacity and complement for the modulus `2^w - c`. -/
public structure Parameters where
  /-- Number of bits in each modular operand word. -/
  width : Nat
  atLeastTwo : 2 ≤ width
  /-- Positive complement subtracted from the word capacity to obtain the modulus. -/
  complement : Nat
  complementPositive : 0 < complement
  complementBound : complement < 2 ^ width

/-- The word width and modulus uniquely determine the correction, even with spare bits. -/
public def Parameters.ofModulus (w p : Nat) (wide : 2 ≤ w) (positive : 0 < p)
    (fits : p < 2 ^ w) : Parameters where
  width := w
  atLeastTwo := wide
  complement := 2 ^ w - p
  complementPositive := Nat.sub_pos_of_lt fits
  complementBound := by omega

def width (params : Parameters) : Nat := params.width
def capacity (params : Parameters) : Nat := 2 ^ (width params)
def complement (params : Parameters) : Nat := params.complement
def modulus (params : Parameters) : Nat := (capacity params) - (complement params)
lemma atLeastTwo (params : Parameters) : 2 ≤ (width params) := params.atLeastTwo

lemma modulus_ofModulus (w p : Nat) (wide : 2 ≤ w) (positive : 0 < p) (fits : p < 2 ^ w) :
    modulus (.ofModulus w p wide positive fits) = p :=
  Nat.sub_sub_self fits.le

open Nat.FixedWidth.SignedPowers

/-- Canonical signed suffixes after the leading increment. -/
def terms (params : Parameters) : List Term :=
  expansion true (width params) (complement params - 1)

private lemma rest_fits (params : Parameters) : complement params - 1 < 2 ^ width params :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) params.complementBound

lemma terms_balance (params : Parameters) :
    1 + weight true (terms params) = complement params + weight false (terms params) := by
  have positive : 0 < complement params := params.complementPositive
  unfold terms
  rw [(correct true _ _ (rest_fits params)).balance]
  omega

lemma terms_fit (params : Parameters) {t : Term} (mem : t ∈ terms params) :
    t.2 ≤ width params :=
  exponent_le (rest_fits params) mem

/-- Normalization absorbs any cancelling or paired units before selecting low-bit control. -/
lemma terms_pos (params : Parameters) (odd : complement params % 2 = 1)
    {t : Term} (mem : t ∈ terms params) : 0 < t.2 :=
  exponent_pos (rest_fits params) (by omega) mem

lemma terms_residue (params : Parameters) :
    ∃ k, ((terms params).map (residue (width params))).sum =
      complement params - 1 + k * capacity params :=
  expansion_residue (signed := true) (rest_fits params)

lemma complement_lt_capacity (params : Parameters) : (complement params) < (capacity params) :=
    params.complementBound
lemma modulus_positive (params : Parameters) : 0 < (modulus params) := Nat.sub_pos_of_lt
    (complement_lt_capacity params)
lemma modulus_lt_capacity (params : Parameters) : (modulus params) < (capacity params) := by
  have hp : 0 < (complement params) := params.complementPositive
  have hb := (complement_lt_capacity params)
  dsimp only [modulus]
  omega
lemma modulus_add_complement (params : Parameters) : (modulus params) + (complement params) =
    (capacity params) :=
  Nat.sub_add_cancel (Nat.le_of_lt (complement_lt_capacity params))
abbrev Word (params : Parameters) := Fin (capacity params)
def Canonical (params : Parameters) (value : (Word params)) : Prop := value.val < (modulus params)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse
