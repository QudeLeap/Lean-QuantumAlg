/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Predicate.Compute.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Toggle
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Geometry.Resources.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Conjunction.Polynomial

/-! # Complete native resource bounds for actual geometry compute and cleanup -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledArithmeticToggle

noncomputable section
open EncodedBit

def toggleBound (width : Nat) : Nat :=
  2 * (43 * (width + 2)) + ControlledArithmeticConjunction.conjunctionBound width

private lemma geometry_card (width : Nat) (positive : 1 ≤ width) (coefficient : Bool) :
    (geometryProgram width positive coefficient).eventCost.card ≤ 43 * (width + 2) := by
  cases coefficient with
  | false => exact (ArithmeticGeometry.geometry_remainder_card width positive).trans (by omega)
  | true => exact ArithmeticGeometry.geometry_coefficient_card width positive

private lemma geometry_time (width : Nat) (positive : 1 ≤ width) (coefficient : Bool) :
    (geometryProgram width positive coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration ≤
      43 * (width + 2) := by
  cases coefficient with
  | false => exact (ArithmeticGeometry.geometry_remainder_time width positive).trans (by omega)
  | true => exact ArithmeticGeometry.geometry_coefficient_time width positive

lemma toggle_card (width : Nat) (positive : 1 ≤ width) (signed coefficient : Bool) :
    (program width positive signed coefficient).eventCost.card ≤ toggleBound width := by
  rw [program, PredicateCompute.program_eventCost, Multiset.card_add, Multiset.card_nsmul,
    ControlledFrame.liftProgram_eventCost]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (geometry_card width positive coefficient))
    (ControlledArithmeticConjunction.conjunction_card width signed coefficient)

lemma toggle_time (width : Nat) (positive : 1 ≤ width) (signed coefficient : Bool) :
    (program width positive signed coefficient).evaluatedEventDepth Resource.Event.quantumDuration ≤
      toggleBound width := by
  rw [program, PredicateCompute.program_quantumTime, ControlledFrame.liftProgram_quantumTime]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (geometry_time width positive coefficient))
    (ControlledArithmeticConjunction.conjunction_time width signed coefficient)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledArithmeticToggle
