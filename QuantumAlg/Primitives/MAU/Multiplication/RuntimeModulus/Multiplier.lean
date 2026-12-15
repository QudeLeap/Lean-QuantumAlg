/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Product

/-! # Original multiplier-word bits at their actual coherent-control positions -/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus

noncomputable section

open QuantumAlg EncodedBit BinaryLabelEncoding

/-- These are the stored multiplier coordinates, with the outermost bit least significant. -/
def savedBit : (count : Nat) → Saved count → Fin count → Bool
  | 0, _, index => Fin.elim0 index
  | count + 1, saved, index =>
      if zero : index.val = 0 then saved.2.1
      else savedBit count saved.1 ⟨index.val - 1, by omega⟩

/-- Each port names the actual original qubit used by the selected native addition. -/
def multiplierBit (n : Nat) : (count : Nat) → Fin count → EncodedBit (encoding n count)
  | 0, index => Fin.elim0 index
  | count + 1, index =>
      if zero : index.val = 0 then controlBit n count
      else prodLeftBit (encoding n count) (suffixEncoding n)
        (multiplierBit n count ⟨index.val - 1, by omega⟩)

lemma multiplierBit_get_seed (n count : Nat) (p a b : Word n) (borrowed : Bool)
    (saved : Saved count) (index : Fin count) :
    (multiplierBit n count index).get (seed n count p a b borrowed saved) =
      savedBit count saved index := by
  induction count with
  | zero => exact Fin.elim0 index
  | succ count ih =>
      by_cases zero : index.val = 0
      · simp only [multiplierBit, savedBit, zero, ↓reduceDIte]
        rfl
      · simp only [multiplierBit, savedBit, zero, ↓reduceDIte]
        exact ih saved.1 ⟨index.val - 1, by omega⟩

/-- This mathematical label describes a quantum word; it does not generate any program. -/
def savedForWord : (count : Nat) → Nat → (Nat → Bool) → Saved count
  | 0, _, _ => ()
  | count + 1, value, work =>
      (savedForWord count (value / 2) (fun index => work (index + 1)),
        (value.testBit 0, work 0))

private lemma half_bit (value index : Nat) :
    (value / 2).testBit index = value.testBit (index + 1) := by
  have values : ((value / 2).testBit index).toNat = (value.testBit (index + 1)).toNat := by
    rw [Nat.toNat_testBit, Nat.toNat_testBit, Nat.div_div_eq_div_mul, pow_succ,
      Nat.mul_comm 2 (2 ^ index)]
  cases left : (value / 2).testBit index <;>
    cases right : value.testBit (index + 1) <;> simp_all

lemma savedForWord_bit (count value : Nat) (work : Nat → Bool) (index : Fin count) :
    savedBit count (savedForWord count value work) index = value.testBit index.val := by
  induction count generalizing value work with
  | zero => exact Fin.elim0 index
  | succ count ih =>
      by_cases zero : index.val = 0
      · simp only [savedBit, savedForWord, zero, ↓reduceDIte]
      · simp only [savedBit, savedForWord, zero, ↓reduceDIte]
        rw [ih, half_bit]
        congr 1
        change (index.val - 1) + 1 = index.val
        omega

/-- All actual control ports read precisely the original word's little-endian bits. -/
lemma multiplierBit_get_word (n count : Nat) (p a b : Word n) (borrowed : Bool)
    (value : Nat) (work : Nat → Bool) (index : Fin count) :
    (multiplierBit n count index).get
        (seed n count p a b borrowed (savedForWord count value work)) =
      value.testBit index.val := by
  rw [multiplierBit_get_seed, savedForWord_bit]

lemma savedForWord_value (count value : Nat) (work : Nat → Bool) (bounded : value < 2 ^ count) :
    savedValue count (savedForWord count value work) = value := by
  induction count generalizing value work with
  | zero =>
      have zero : value = 0 := by
        have bound := bounded
        rw [pow_zero] at bound
        omega
      subst value
      rfl
  | succ count ih =>
      have halfBound : value / 2 < 2 ^ count := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa only [pow_succ] using bounded
      change (value.testBit 0).toNat +
        2 * savedValue count (savedForWord count (value / 2) (fun index => work (index + 1))) = _
      rw [ih _ _ halfBound, Nat.toNat_testBit, pow_zero, Nat.div_one]
      exact Nat.mod_add_div value 2

/-- Public capacity, including zero, supports the original complete multiplier-word range. -/
lemma input_word_product (w : Nat) (p : Fin (2 ^ w + 1)) (a b multiplier : Fin (2 ^ w))
    (borrowed : Bool) (work : Nat → Bool) (ha : a.val < p.val) (hb : b.val < p.val) :
    step (w + 1) w
        (seed (w + 1) w
          (QuantumAlg.MAU.ModularAddition.RuntimeModulus.paddedModulus w p)
          (QuantumAlg.MAU.ModularAddition.RuntimeModulus.paddedWord w a)
          (QuantumAlg.MAU.ModularAddition.RuntimeModulus.paddedWord w b)
          borrowed (savedForWord w multiplier.val work)) =
      seed (w + 1) w
        (QuantumAlg.MAU.ModularAddition.RuntimeModulus.paddedModulus w p)
        (QuantumAlg.MAU.ModularAddition.RuntimeModulus.paddedWord w a)
        (productWord
          (QuantumAlg.MAU.ModularAddition.RuntimeModulus.paddedModulus w p)
          (QuantumAlg.MAU.ModularAddition.RuntimeModulus.paddedWord w a)
          (QuantumAlg.MAU.ModularAddition.RuntimeModulus.paddedWord w b)
          (by change 0 < p.val; omega) multiplier.val)
        borrowed (savedForWord w multiplier.val work) := by
  have padded : 2 * p.val ≤ 2 ^ (w + 1) := by
    have bound := p.isLt
    rw [pow_succ]
    omega
  rw [canonical_product (ha := ha) (hb := hb) (padded := padded),
    savedForWord_value w multiplier.val work multiplier.isLt]

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus
