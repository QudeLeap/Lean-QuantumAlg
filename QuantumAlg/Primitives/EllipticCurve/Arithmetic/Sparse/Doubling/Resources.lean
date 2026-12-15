/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Cleanup.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Correction.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Correction.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Rotation.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Resources

/-! # Exact scalar gate counts for the three odd-modulus doubling branches -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

open EncodedBit ModularAddition MAU.Addition.HRS

noncomputable section

variable (p : Parameters)

/-- Comparison on the high bits of the odd-complement case. -/
def comparisonValue : Nat := 2 ^ (width p - 1) - complement p / 2

def comparisonHigh : Nat :=
  highConstantCount (comparisonValue p) (width p - 2) +
    highConstantCount (comparisonValue p) (width p - 3)

/-- A two-bit carry executes its low stage only once. -/
def comparisonToffolis : Nat :=
  let n := width p - 3
  let low := ((comparisonValue p).testBit 0).toNat
  2 * n + low + if n = 0 then 0 else 2 * (n - 1) + low

/-- Rotation, the two signed lists, the complement carry, and the final comparison. -/
def fullCount : AlgorithmGate.Coordinate → Nat
  | .singleQubit => 2 * carryHighCount p
  | .cnot => 3 * (width p - 1) + termsCNOTs p + carryHighCount p +
      (1 + termsCNOTs p) + (2 * comparisonHigh p + 1)
  | .toffoli => termsToffolis p + (4 * width p - 8) + termsToffolis p +
      (comparisonHigh p + 4 * comparisonToffolis p)

/-- Modulus one needs no gates. Complement one needs only the cyclic rotation. -/
def doublingCount (c : AlgorithmGate.Coordinate) : Nat :=
  if modulus p = 1 then 0
  else if complement p = 1 then
    if c = .cnot then 3 * (width p - 1) else 0
  else fullCount p c

private lemma high_toffolis (w : Nat) (constant : Fin (2 ^ w)) (enough : 2 ≤ w) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (carryProgram w constant).eventCost =
      2 * (w - 2) + (constant.val.testBit 0).toNat +
        (if w - 2 = 0 then 0 else 2 * (w - 2 - 1) + (constant.val.testBit 0).toNat) := by
  match w with
  | 0 | 1 => omega
  | n + 2 => exact hrsCarry_toffoli_count n constant

variable (certificate : Cleanup.Certificate p)

private lemma cleanup_toffolis :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (Cleanup.cleanupProgram p certificate).eventCost =
      comparisonHigh p + 4 * comparisonToffolis p := by
  have enough := Cleanup.high_enough p certificate
  rw [Cleanup.cleanup_toffoli_count, genericCarry_cnot _ _ enough, high_toffolis _ _ enough]
  simp only [Cleanup.highWidth, Nat.sub_sub]
  rfl

private lemma cleanup_cnots :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (Cleanup.cleanupProgram p certificate).eventCost = 2 * comparisonHigh p + 1 := by
  rw [Cleanup.cleanup_cnot_count, genericCarry_x _ _ (Cleanup.high_enough p certificate)]
  simp only [Cleanup.highWidth, Nat.sub_sub]
  rfl

variable (odd : modulus p % 2 = 1)

private lemma full_count (c : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate c)
      (nondegenerateProgram p odd certificate).eventCost = fullCount p c := by
  rw [nondegenerate_event_count]
  cases c with
  | singleQubit =>
    rw [rotation_x_count, evenCorrection_x_count, complementCarry_x_count,
      Correction.correction_x_count, Cleanup.cleanup_x_count]
    simp only [fullCount, Nat.zero_add, Nat.add_zero]
  | cnot =>
    rw [rotation_cnot_count, evenCorrection_cnot_count, complementCarry_cnot_count,
      Correction.correction_cnot_count, cleanup_cnots]
    rfl
  | toffoli =>
    have low := Nat.mod_two_eq_one_iff_testBit_zero.mp (complement_odd_of_modulus_odd p odd)
    rw [rotation_toffoli_count, evenCorrection_toffoli_count, Nat.zero_add,
      complementCarry_eventCost, genericCarry_toffoli _ _ certificate.widthEnough low,
      Correction.correction_toffoli_count, cleanup_toffolis]
    rfl

lemma doubling_count (c : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate c)
      (doublingProgram p odd).eventCost = doublingCount p c := by
  rw [doubling_eventCost, doublingCount]
  by_cases unit : modulus p = 1
  · rw [dite_eq_left unit, ite_eq_left unit]
    rfl
  rw [dite_eq_right unit, ite_eq_right unit]
  by_cases rotation : complement p = 1
  · rw [dite_eq_left rotation, ite_eq_left rotation]
    cases c with
    | singleQubit => exact rotation_x_count p
    | cnot => exact rotation_cnot_count p
    | toffoli => exact rotation_toffoli_count p
  rw [dite_eq_right rotation, ite_eq_right rotation]
  exact full_count p _ odd c

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
