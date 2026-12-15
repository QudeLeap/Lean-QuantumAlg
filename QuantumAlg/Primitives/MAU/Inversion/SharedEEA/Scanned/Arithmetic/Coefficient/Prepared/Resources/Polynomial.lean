/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Address.Resources.Polynomial
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Signed.Window.Body.Polynomial
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Window.Body.Polynomial
import all QuantumAlg.Components.Encoded.BitGates.Predicate.Compute.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Coefficient.Prepared.Inverse.Resources

/-! # Independent polynomial bounds for actual coefficient compute and cleanup -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.CoefficientAddress

noncomputable section
open EncodedBit

def coefficientBound (width : Nat) : Nat :=
  2 * (42 * (width + 1)) + 6 * (1 + 96 * (width + 1))

private lemma coefficient_window_card (width : Nat) (signed : Bool) :
    (CoefficientWindow.program width signed).eventCost.card ≤
      6 * (1 + 96 * (width + 1)) := by
  rw [CoefficientWindow.program_eventCost]
  cases signed with
  | false => exact (ArithmeticWindow.actual_window_card width).trans (by omega)
  | true => exact ArithmeticSignedWindow.signed_window_card width

private lemma coefficient_window_time (width : Nat) (signed : Bool) :
    (CoefficientWindow.program width signed).evaluatedEventDepth Resource.Event.quantumDuration ≤
      6 * (1 + 96 * (width + 1)) := by
  rw [CoefficientWindow.program_quantumTime]
  cases signed with
  | false => exact (ArithmeticWindow.actual_window_time width).trans (by omega)
  | true => exact (ArithmeticSignedWindow.signed_window_time width).trans (by omega)

lemma coefficient_program_card (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (program width positive signed).eventCost.card ≤ coefficientBound width := by
  rw [program, PredicateCompute.program_eventCost, Multiset.card_add, Multiset.card_nsmul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left 2 (ArithmeticAddress.coefficient_address_card width positive))
    (coefficient_window_card width signed)

lemma coefficient_program_time (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (program width positive signed).evaluatedEventDepth Resource.Event.quantumDuration ≤
      coefficientBound width := by
  rw [program, PredicateCompute.program_quantumTime]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left 2 (ArithmeticAddress.coefficient_address_time width positive))
    (coefficient_window_time width signed)

lemma coefficient_inverse_card (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (inverseProgram width positive signed).eventCost.card ≤ coefficientBound width := by
  rw [inverseProgram_eventCost]
  exact coefficient_program_card width positive signed

lemma coefficient_inverse_time (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (inverseProgram width positive signed).evaluatedEventDepth Resource.Event.quantumDuration ≤
      coefficientBound width := by
  rw [inverseProgram_quantumTime]
  exact coefficient_program_time width positive signed

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.CoefficientAddress
