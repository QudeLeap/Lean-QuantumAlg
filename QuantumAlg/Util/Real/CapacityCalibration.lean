/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Capacity calibration and the zero-repetition range

These numerical facts do not supply an execution or its resource contract.
The success floor may be weakened from an actual positive
width to a larger public capacity. A logarithmic count is zero throughout
the target-at-least-one range, without imposing an artificial minimum.
-/

namespace QuantumAlg.CapacityCalibration

noncomputable section

/-- Every target at least one selects zero in the signed logarithm calibration. -/
public lemma natCeil_logRatio_zero_of_one_le {failure target : Real}
    (positive : 0 < failure) (belowOne : failure < 1) (large : 1 ≤ target) :
    ⌈Real.log target / Real.log failure⌉₊ = 0 := by
  apply Nat.ceil_eq_zero.mpr
  exact div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg large)
    (Real.log_neg positive belowOne).le

/-- The Shor success floor at the actual width dominates the larger capacity's floor. -/
public lemma shor_floor_capacity_le {actual capacity : Nat}
    (positive : 0 < actual) (fits : actual ≤ capacity) :
    (1 : Real) / (48 * capacity) ≤ 1 / (48 * actual) := by
  have actualPositive : (0 : Real) < actual := by exact_mod_cast positive
  have denominatorPositive : (0 : Real) < 48 * actual := by positivity
  have denominatorOrder : (48 : Real) * actual ≤ 48 * capacity :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast fits) (by norm_num)
  exact one_div_le_one_div_of_le denominatorPositive denominatorOrder

/-- A positive public capacity gives an honest geometric failure ratio. -/
public lemma shor_failure_between_zero_one {capacity : Nat} (positive : 0 < capacity) :
    (0 : Real) < (1 - 1 / (48 * (capacity : Real)) : Real) ∧
      (1 - 1 / (48 * (capacity : Real)) : Real) < (1 : Real) := by
  have atLeastOne : (1 : Real) ≤ capacity := by exact_mod_cast positive
  have denominatorPositive : (0 : Real) < 48 * capacity := by positivity
  have denominatorLarge : (1 : Real) < 48 * capacity := by nlinarith
  have reciprocalPositive : (0 : Real) < 1 / (48 * capacity) := by positivity
  have reciprocalSmall : (1 : Real) / (48 * capacity) < 1 :=
    (div_lt_one denominatorPositive).mpr denominatorLarge
  constructor <;> linarith

/-- The public width chooses only the repetition count, never an executable instance. -/
public def shorCount (capacity : Nat) (target : Real) : Nat :=
  ⌈Real.log target / Real.log (1 - 1 / (48 * (capacity : Real)) : Real)⌉₊

/-- No quantum attempt is requested for any target at least one. -/
public lemma shorCount_zero_of_one_le {capacity : Nat} {target : Real}
    (positive : 0 < capacity) (large : 1 ≤ target) :
    shorCount capacity target = 0 := by
  have ratio :
      (0 : Real) < (1 - 1 / (48 * (capacity : Real)) : Real) ∧
        (1 - 1 / (48 * (capacity : Real)) : Real) < (1 : Real) :=
    shor_failure_between_zero_one positive
  exact natCeil_logRatio_zero_of_one_le ratio.1 ratio.2 large

end

end QuantumAlg.CapacityCalibration
