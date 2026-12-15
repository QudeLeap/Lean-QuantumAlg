/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Correctness
import all QuantumAlg.Util.Nat.FixedWidth.Modular.Horner

/-! # Canonical full-word prefix invariant for the actual public-width Horner schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open ModularAddition

def zeroWord (params : Parameters) : Word params := ⟨0, Nat.two_pow_pos (width params)⟩

lemma zeroWord_canonical (params : Parameters) : Canonical params (zeroWord params) :=
  modulus_positive params

lemma doubledWord_zero (params : Parameters) :
    Doubling.doubledWord params (zeroWord params) = zeroWord params := by
  apply Fin.ext
  exact Nat.zero_mod (modulus params)

private lemma prefix_bound (params : Parameters) (source multiplier processed : Nat) :
    Nat.FixedWidth.ModularHorner.hornerPrefix (modulus params) source multiplier
      (width params) processed < modulus params := by
  cases processed with
  | zero => exact modulus_positive params
  | succ processed => exact Nat.mod_lt _ (modulus_positive params)

def prefixWord (params : Parameters) (source multiplier : Word params) (selected : Bool)
    (processed : Nat) : Word params :=
  ⟨Nat.FixedWidth.ModularHorner.hornerPrefix (modulus params) source.val
      (if selected then multiplier.val else 0) (width params) processed,
    lt_trans (prefix_bound params _ _ processed) (modulus_lt_capacity params)⟩

lemma prefixWord_canonical (params : Parameters) (source multiplier : Word params)
    (selected : Bool) (processed : Nat) :
    Canonical params (prefixWord params source multiplier selected processed) :=
  prefix_bound params _ _ processed

lemma prefixWord_zero (params : Parameters) (source multiplier : Word params) (selected : Bool) :
    prefixWord params source multiplier selected 0 = zeroWord params := Fin.ext rfl

private lemma selected_step (modulus source target multiplier index : Nat) (selected : Bool) :
    (2 * target + ((if selected then multiplier else 0).testBit index).toNat * source) %
        modulus =
      if selected && multiplier.testBit index then (source + (2 * target) % modulus) % modulus
      else (2 * target) % modulus := by
  cases selected with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.toNat_false,
      Nat.zero_mul, Nat.add_zero, Bool.false_and]
  | true =>
      simp only [↓reduceIte, Bool.true_and]
      cases bit : multiplier.testBit index with
      | false => simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero,
          Bool.false_eq_true, ↓reduceIte]
      | true => simp only [Bool.toNat_true, Nat.one_mul, ↓reduceIte,
          Nat.add_mod_mod, Nat.add_comm]

private lemma conditional_value {bound : Nat} (selected : Bool) (yes no : Fin bound) :
    (if selected then yes else no).val = if selected then yes.val else no.val := by
  cases selected <;> rfl

lemma prefixWord_succ (params : Parameters) (source multiplier : Word params) (selected : Bool)
    (processed : Nat) :
    prefixWord params source multiplier selected (processed + 1) =
      if selected && multiplier.val.testBit (width params - processed - 1) then
        modularSumWord params source (Doubling.doubledWord params
          (prefixWord params source multiplier selected processed))
      else Doubling.doubledWord params
        (prefixWord params source multiplier selected processed) := by
  apply Fin.ext
  rw [conditional_value]
  exact selected_step (modulus params) source.val
    (prefixWord params source multiplier selected processed).val multiplier.val
    (width params - processed - 1) selected

lemma prefixWord_full (params : Parameters) (source multiplier : Word params) (selected : Bool) :
    (prefixWord params source multiplier selected (width params)).val =
      if selected then (multiplier.val * source.val) % modulus params else 0 := by
  have bound : (if selected then multiplier.val else 0) < 2 ^ width params := by
    cases selected with
    | false => exact Nat.two_pow_pos (width params)
    | true => exact multiplier.isLt
  have full := Nat.FixedWidth.ModularHorner.prefix_full (modulus params) source.val
    (if selected then multiplier.val else 0) (width params) bound
  change Nat.FixedWidth.ModularHorner.hornerPrefix (modulus params) source.val
    (if selected then multiplier.val else 0) (width params) (width params) = _
  exact full.trans (by cases selected <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Nat.zero_mul, Nat.zero_mod])

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
