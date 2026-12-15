/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Initial.PortProgram

/-! # Exact original main-load bits and the separately initialized three tail systems -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.LoadMask

open QuantumAlg MAU.Inversion.SharedEEA NumberTheory.SharedEEA

lemma initialWord_append (modulus : Nat) :
    InitialPortProgram.initialWord modulus =
      ((4#3 : BitVec 3) ++ BitVec.ofNat modulus.size modulus).cast (by omega) := by
  apply BitVec.eq_of_toNat_eq
  have bounded := Nat.lt_size_self modulus
  have fits : 4 * 2 ^ modulus.size + modulus < 2 ^ (modulus.size + 3) := by
    rw [Nat.pow_add]
    norm_num
    omega
  change (4 * 2 ^ modulus.size + modulus) % 2 ^ (modulus.size + 3) =
    ((4#3 : BitVec 3) ++ BitVec.ofNat modulus.size modulus).toNat
  rw [Nat.mod_eq_of_lt fits, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.ofNat modulus.size modulus).isLt,
    Nat.shiftLeft_eq]
  change 4 * 2 ^ modulus.size + modulus =
    4 * 2 ^ modulus.size + modulus % 2 ^ modulus.size
  rw [Nat.mod_eq_of_lt bounded]

/-- Every original numeric position is either a p bit, the fixed marker, or zero. -/
lemma initialWord_bit (modulus : Nat) (index : Fin (modulus.size + 3)) :
    (InitialPortProgram.initialWord modulus).getLsbD index.val =
      if index.val < modulus.size then modulus.testBit index.val
      else decide (index.val = modulus.size + 2) := by
  rw [initialWord_append, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases payload : index.val < modulus.size
  · simp only [payload, ↓reduceIte, BitVec.getLsbD_ofNat, decide_true, Bool.true_and]
  · rw [ite_eq_right payload, ite_eq_right payload]
    have bound := index.isLt
    have cases : index.val = modulus.size ∨ index.val = modulus.size + 1 ∨
        index.val = modulus.size + 2 := by omega
    rcases cases with same | same | same <;> simp [same]

/-- The original main mask never writes any of the three actual tail positions. -/
lemma mainMask_bit (modulus : Nat) (index : Fin (modulus.size + 3)) :
    (InitialPortProgram.mask modulus).getLsbD index.val =
      if 3 ≤ index.val then (InitialPortProgram.initialWord modulus).getLsbD index.val
      else false := by
  unfold InitialPortProgram.mask WordUnloading.mainMask
  rw [BitVec.getLsbD_append]
  by_cases last : index.val < 1
  · simp only [last, ↓reduceIte, BitVec.getLsbD_zero]
    rw [ite_eq_right (by omega)]
  · rw [ite_eq_right last, BitVec.getLsbD_append]
    by_cases high : index.val - 1 < 2
    · simp only [high, ↓reduceIte, BitVec.getLsbD_zero]
      rw [ite_eq_right (by omega)]
    · rw [ite_eq_right high, ite_eq_left (by omega)]
      unfold PaddingClock.main
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
      have bound := index.isLt
      have low : index.val - 1 - 2 < modulus.size := by omega
      have middle : 2 + (index.val - 1 - 2) < modulus.size + 2 := by omega
      have position : 1 + (2 + (index.val - 1 - 2)) = index.val := by omega
      simp only [low, middle, decide_true, Bool.true_and, position]

/-- The fixed main loader's actual mask is determined bit by bit from the original p. -/
lemma mainMask_source_bit (modulus : Nat) (index : Fin (modulus.size + 3)) :
    (InitialPortProgram.mask modulus).getLsbD index.val =
      if 3 ≤ index.val then
        if index.val < modulus.size then modulus.testBit index.val
        else decide (index.val = modulus.size + 2)
      else false := by
  rw [mainMask_bit, initialWord_bit]

/-- After removing the true main mask, only the same original three source tail bits remain. -/
lemma inputFrame_bit (modulus : Nat) (input : Fin (2 ^ modulus.size))
    (index : Fin (modulus.size + 3)) :
    (InitialPortProgram.inputFrame modulus input).firstWord.getLsbD index.val =
      if index.val < 3 then (InitialPortProgram.initialWord modulus).getLsbD index.val
      else false := by
  change (InitialPortProgram.initialWord modulus ^^^ InitialPortProgram.mask modulus).getLsbD
    index.val = _
  rw [BitVec.getLsbD_xor, mainMask_bit]
  by_cases tail : index.val < 3
  · simp only [ite_eq_right (show ¬3 ≤ index.val by omega), Bool.xor_false, ite_eq_left tail]
  · simp only [ite_eq_left (show 3 ≤ index.val by omega), Bool.xor_self, ite_eq_right tail]

/-- On the original nontrivial domain, outer preparation's three tail bits are true p bits. -/
lemma inputFrame_tailBit (modulus : Nat) (nontrivial : 1 < modulus)
    (input : Fin (2 ^ modulus.size)) (index : Fin 3) :
    (InitialPortProgram.inputFrame modulus input).firstWord.getLsbD index.val =
      modulus.testBit index.val := by
  have actual := inputFrame_bit modulus input (⟨index.val, by omega⟩ : Fin (modulus.size + 3))
  rw [ite_eq_left index.isLt, initialWord_bit] at actual
  refine actual.trans ?_
  by_cases payload : index.val < modulus.size
  · exact ite_eq_left payload
  · rw [ite_eq_right payload]
    have positive : 0 < modulus.size := Nat.size_pos.mpr (by omega)
    have notMarker : ¬index.val = modulus.size + 2 := by have bound := index.isLt; omega
    rw [decide_eq_false notMarker]
    exact (Nat.testBit_lt_two_pow ((Nat.lt_size_self modulus).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

end Inversion.Runtime.LoadMask

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
