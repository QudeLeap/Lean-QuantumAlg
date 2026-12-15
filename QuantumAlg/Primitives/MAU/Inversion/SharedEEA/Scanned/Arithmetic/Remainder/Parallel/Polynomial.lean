/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Address.Resources.Polynomial
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Alignment.Parallel.Polynomial
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Signed.Window.Body.Polynomial
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Window.Body.Polynomial
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Remainder.Parallel.Counts

/-! # Independent polynomial bounds for actual paired remainder compute and cleanup -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.RemainderAddress.Parallel

noncomputable section
open EncodedBit

def preparationBound (width : Nat) : Nat :=
  22 * (width + 1) + 6 * ((width + 3) * width)

def arithmeticBound (width : Nat) : Nat :=
  2 * preparationBound width + 6 * (1 + 96 * (width + 1))

lemma preparation_card (width : Nat) (positive : 1 ≤ width) :
    (prepareProgram width positive).eventCost.card ≤ preparationBound width := by
  rw [prepareProgram, UnitaryCircuit.seq_eventCost, Multiset.card_add]
  exact Nat.add_le_add (ArithmeticAddress.remainder_card width positive)
    (ArithmeticAlignment.Parallel.alignment_card width .shift)

lemma preparation_time (width : Nat) (positive : 1 ≤ width) :
    (prepareProgram width positive).evaluatedEventDepth Resource.Event.quantumDuration ≤
      preparationBound width := by
  rw [prepareProgram, UnitaryCircuit.evaluatedEventDepth_seq]
  have address := ArithmeticAddress.remainder_time width positive
  have alignment := ArithmeticAlignment.Parallel.alignment_time width .shift
  unfold preparationBound
  omega

private lemma window_card (width : Nat) (signed : Bool) :
    (RemainderWindow.program width signed).eventCost.card ≤ 6 * (1 + 96 * (width + 1)) := by
  cases signed with
  | false => exact (ArithmeticWindow.actual_window_card width).trans (by omega)
  | true => exact ArithmeticSignedWindow.signed_window_card width

private lemma window_time (width : Nat) (signed : Bool) :
    (RemainderWindow.program width signed).evaluatedEventDepth Resource.Event.quantumDuration ≤
      6 * (1 + 96 * (width + 1)) := by
  cases signed with
  | false => exact (ArithmeticWindow.actual_window_time width).trans (by omega)
  | true => exact (ArithmeticSignedWindow.signed_window_time width).trans (by omega)

lemma remainder_program_card (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (program width positive signed).eventCost.card ≤ arithmeticBound width := by
  rw [program, PredicateCompute.program_eventCost, Multiset.card_add, Multiset.card_nsmul]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (preparation_card width positive))
    (window_card width signed)

lemma remainder_program_time (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (program width positive signed).evaluatedEventDepth Resource.Event.quantumDuration ≤
      arithmeticBound width := by
  rw [program, PredicateCompute.program_quantumTime]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (preparation_time width positive))
    (window_time width signed)

lemma remainder_body_card (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (bodyProgram width positive signed).eventCost.card ≤ arithmeticBound width := by
  rw [bodyProgram_nativePool]
  exact remainder_program_card width positive signed

lemma remainder_body_time (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (bodyProgram width positive signed).evaluatedEventDepth Resource.Event.quantumDuration ≤
      arithmeticBound width := by
  cases signed with
  | false => exact remainder_program_time width positive false
  | true =>
      change ((program width positive true).dagger
        (AlgorithmGate.oracleFreeAdjoints .empty)).evaluatedEventDepth _ ≤ _
      rw [AlgorithmGate.algorithmGate_emptyAdjoints_quantumTime]
      exact remainder_program_time width positive true

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.RemainderAddress.Parallel
