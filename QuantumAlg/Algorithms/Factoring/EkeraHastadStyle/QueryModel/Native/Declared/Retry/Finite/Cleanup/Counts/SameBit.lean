/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Compatibility.Coordinates
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Counts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Counts.SameBit.Arithmetic
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Util.RSA.ShortLog.Widths.SameBit

/-!
# Same-bit scalar classical ceilings

Each batch pays thirty-two packs and the sixteen original-width normalization allowances.
The pure allowance with one final result pack admits linear and cubic
ceilings. These scalar inequalities remain independent mathematical facts;
the completed execution's actual path bounds account separately for its
additional result packs.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open Execution

noncomputable section

/-- The actual original-bank allowance includes every normalization and additional slot pack. -/
lemma declaredCleanup_classicalCeiling_sameBit_eq {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n) (count : Nat) :
    scalarClassicalOperationBound pair.modulus (count + 1) =
      (count + 1) * (1_833_172_434_460_552 * n +
        611_057_415_525_600 * ((n + 2) / 2) + 1_222_124_106_181_657 +
        16 * normalizationClassicalAllowance pair.modulus) + 1 := by
  let N := pair.modulus
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := RSA.ShortLogWidths.coordinateWidth N m ell
  let normalization := normalizationClassicalAllowance N
  have modulus : modulusBits N = 2 * n := modulusBits_sameBit pair positive
  have short : m = n + 1 := shortLogBits_sameBit pair positive
  have trade : ell = (n + 2) / 2 := tradeoffBits_sameBit pair positive
  have argumentWidths := congrArg₂ (RSA.ShortLogWidths.coordinateWidth N) short trade
  have coordinateWidth := RSA.ShortLogWidths.coordinateWidth_sameBit_parameters pair positive
  have coordinate := argumentWidths.trans coordinateWidth
  have widths := congrArg₂ Prod.mk (congrArg₂ Prod.mk modulus short)
    (congrArg₂ Prod.mk trade coordinate)
  have normalized := congrArg (paidBatchCoordinateValue normalization) widths
  have value := paidBatch_affine_at n ((n + 2) / 2) normalization
  exact congrArg (fun value => (count + 1) * value + 1) (normalized.trans value)

private lemma normalization_allowance_le (N n : Nat) (bits : arithmeticBits N = 2 * n)
    (positive : 1 ≤ n) :
    16 * normalizationClassicalAllowance N ≤ 544 * n := by
  by_cases legal : 1 < N
  · have selected : normalizationClassicalAllowance N = 8 * (arithmeticBits N + 1) + 10 :=
      ite_eq_left legal
    calc
      _ = 16 * (8 * (arithmeticBits N + 1) + 10) := congrArg (16 * ·) selected
      _ = 16 * (8 * (2 * n + 1) + 10) := congrArg (fun w => 16 * (8 * (w + 1) + 10)) bits
      _ ≤ _ := by omega
  · have selected : normalizationClassicalAllowance N = 0 := ite_eq_right legal
    exact paidBatch_normalization_zero_le _ n selected

/-- The full original-bank literal-classical ceiling retains a linear bound for every count. -/
lemma declaredCleanup_classicalCeiling_sameBit_le_linear {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n) (count : Nat) :
    scalarClassicalOperationBound pair.modulus count ≤ 2 ^ 52 * count * n + 1 := by
  cases count with
  | zero => simp [scalarClassicalOperationBound]
  | succ count =>
    have allowance := normalization_allowance_le pair.modulus n
      (arithmeticBits_sameBit pair positive) positive
    have batch := paidBatch_linear n (normalizationClassicalAllowance pair.modulus)
      positive allowance
    refine (declaredCleanup_classicalCeiling_sameBit_eq pair positive count).le.trans ?_
    have repeated := Nat.add_le_add_right (Nat.mul_le_mul_left (count + 1) batch) 1
    exact repeated.trans_eq (by ac_rfl)

/-- The original cubic constant covers the same-bit allowance including the paid slot writes. -/
lemma declaredCleanup_classicalCeiling_sameBit_le_cubic {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n) (count : Nat) :
    scalarClassicalOperationBound pair.modulus count ≤ 2 ^ 54 * count * n ^ 3 + 2 := by
  have linear := declaredCleanup_classicalCeiling_sameBit_le_linear pair positive count
  have power : n ≤ n ^ 3 := by nlinarith [Nat.le_mul_self n]
  have constants : 2 ^ 52 ≤ (2 ^ 54 : Nat) := by norm_num
  have repeated := Nat.mul_le_mul (Nat.mul_le_mul_right count constants) power
  exact linear.trans (by omega)

end

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
