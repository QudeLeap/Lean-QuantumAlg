/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Seed

/-! # The original three seed bits as low bits of the actual modulus -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open NumberTheory.SharedEEA

private lemma mainMask_tail_zero {width : Nat} (value : BitVec width) :
    (WordUnloading.mainMask value).setWidth 3 = 0#3 := by
  simp [WordUnloading.mainMask, BitVec.setWidth_append]

/-- The retained original tail is precisely the low three modulus bits. -/
lemma tail_eq_lowBits (modulus : Nat) (nontrivial : 1 < modulus) :
    ControlledResidentSeed.tail modulus = BitVec.ofNat 3 modulus := by
  change (InitialPortProgram.initialWord modulus ^^^
    InitialPortProgram.mask modulus).setWidth 3 = _
  rw [BitVec.setWidth_xor]
  have cleared : (InitialPortProgram.mask modulus).setWidth 3 = 0#3 :=
    mainMask_tail_zero _
  rw [cleared, BitVec.xor_zero]
  unfold InitialPortProgram.initialWord
  rw [BitVec.setWidth_ofNat_of_le (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  change (4 * 2 ^ modulus.size + modulus) % 8 = modulus % 8
  have sizePositive : 0 < modulus.size := Nat.size_pos.mpr (by omega)
  obtain ⟨size, same⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt sizePositive)
  have divisible : 8 ∣ 4 * 2 ^ modulus.size := by
    refine ⟨2 ^ size, ?_⟩
    rw [same, pow_succ]
    omega
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd divisible, Nat.zero_add, Nat.mod_mod]

/-- Every original seed mask bit is determined by a low modulus bit or the fixed length one. -/
lemma constant_read (modulus : Nat) (nontrivial : 1 < modulus) (index : Fin 4) :
    (ResidentSeed.constant (ControlledResidentSeed.tail modulus)).val.testBit index.val =
      if index.val < 3 then modulus.testBit index.val else true := by
  rw [tail_eq_lowBits modulus nontrivial, ResidentSeed.constant_read]
  by_cases within : index.val < 3
  · simp only [BitVec.getLsbD_ofNat, within, decide_true, Bool.true_and]
  · simp only [ite_eq_right within]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
