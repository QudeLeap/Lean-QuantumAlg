/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Arithmetic.Counts
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Toggle.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Remainder.Parallel.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Coefficient.Prepared.Resources.Polynomial
import all QuantumAlg.Components.GateModel.Algorithm.Resources

/-! # Independent polynomial resources of actual paired selected arithmetic -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section
open EncodedBit

def selectedBodyBound (width : Nat) : Nat :=
  RemainderAddress.Parallel.arithmeticBound width + CoefficientAddress.coefficientBound width

def instructionBound (width : Nat) : Nat :=
  2 * ControlledArithmeticToggle.toggleBound width + selectedBodyBound width

def arithmeticBound (width : Nat) : Nat := 2 * instructionBound width + 6

private lemma body_card (width : Nat) (positive : 1 ≤ width) (signed coefficient : Bool) :
    (arithmeticBody width positive signed coefficient).eventCost.card ≤
      selectedBodyBound width := by
  have remainder := (RemainderAddress.Parallel.remainder_body_card width positive signed).trans
    (Nat.le_add_right (RemainderAddress.Parallel.arithmeticBound width)
      (CoefficientAddress.coefficientBound width))
  have coefficientUpper : CoefficientAddress.coefficientBound width ≤ selectedBodyBound width :=
    Nat.le_add_left _ _
  cases coefficient with
  | false => exact remainder
  | true =>
      cases signed with
      | false =>
          exact (CoefficientAddress.coefficient_inverse_card width positive false).trans
            coefficientUpper
      | true =>
          exact (CoefficientAddress.coefficient_program_card width positive true).trans
            coefficientUpper

private lemma body_time (width : Nat) (positive : 1 ≤ width) (signed coefficient : Bool) :
    (arithmeticBody width positive signed coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ selectedBodyBound width := by
  have remainder := (RemainderAddress.Parallel.remainder_body_time width positive signed).trans
    (Nat.le_add_right (RemainderAddress.Parallel.arithmeticBound width)
      (CoefficientAddress.coefficientBound width))
  have coefficientUpper : CoefficientAddress.coefficientBound width ≤ selectedBodyBound width :=
    Nat.le_add_left _ _
  cases coefficient with
  | false => exact remainder
  | true =>
      cases signed with
      | false =>
          exact (CoefficientAddress.coefficient_inverse_time width positive false).trans
            coefficientUpper
      | true =>
          exact (CoefficientAddress.coefficient_program_time width positive true).trans
            coefficientUpper

lemma instruction_card (width : Nat) (positive : 1 ≤ width) (signed coefficient : Bool) :
    (instructionProgram width positive signed coefficient).eventCost.card ≤
      instructionBound width := by
  rw [instructionProgram_nativePool, Multiset.card_add, Multiset.card_nsmul]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2
    (ControlledArithmeticToggle.toggle_card width positive signed coefficient))
    (body_card width positive signed coefficient)

lemma instruction_time (width : Nat) (positive : 1 ≤ width) (signed coefficient : Bool) :
    (instructionProgram width positive signed coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ instructionBound width := by
  rw [instructionProgram_quantumTime]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2
    (ControlledArithmeticToggle.toggle_time width positive signed coefficient))
    (body_time width positive signed coefficient)

private lemma sign_card (width : Nat) (coefficient : Bool) :
    (ControlledSourceWord.program width
      (ControlledArithmeticBlocks.signGates width coefficient)).eventCost.card ≤ 6 := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card,
    ControlledArithmeticBlocks.sign_program_toffoli_count,
    ControlledArithmeticBlocks.sign_program_cnot_count,
    ControlledSourceWord.program_singleQubit_count]
  cases coefficient <;> decide

private lemma sign_time (width : Nat) (coefficient : Bool) :
    (ControlledSourceWord.program width
      (ControlledArithmeticBlocks.signGates width coefficient)).evaluatedEventDepth
        Resource.Event.quantumDuration ≤ 6 := by
  rw [ControlledArithmeticBlocks.sign_program_quantumTime]
  cases coefficient <;> decide

lemma arithmetic_card (width : Nat) (positive : 1 ≤ width) (coefficient : Bool) :
    (arithmeticProgram width positive coefficient).eventCost.card ≤ arithmeticBound width := by
  have first := instruction_card width positive (!coefficient) coefficient
  have last := instruction_card width positive coefficient coefficient
  have middle := sign_card width coefficient
  rw [arithmeticProgram_nativePool, Multiset.card_add, Multiset.card_add]
  unfold arithmeticBound
  omega

lemma arithmetic_time (width : Nat) (positive : 1 ≤ width) (coefficient : Bool) :
    (arithmeticProgram width positive coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration ≤
      arithmeticBound width := by
  have first := instruction_time width positive (!coefficient) coefficient
  have last := instruction_time width positive coefficient coefficient
  have middle := sign_time width coefficient
  rw [arithmeticProgram, UnitaryCircuit.evaluatedEventDepth_seq,
    UnitaryCircuit.evaluatedEventDepth_seq]
  unfold arithmeticBound
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
