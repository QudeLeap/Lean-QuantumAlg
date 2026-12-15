/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Predicated.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Phase

/-! # Independent bounds for complete original-clock phase updates -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledPhaseUpdates

noncomputable section

private lemma predicate_gateCount_le (tail : Nat) :
    NativePredicate.gateCount tail ≤ 6 * tail + 5 := by
  unfold NativePredicate.gateCount
  split_ifs <;> omega

lemma prepare_length (width : Nat) (enough : 2 ≤ width.size) (zero : Bool) :
    (prepare width enough zero).length ≤ 38 * width + 31 := by
  have first := predicate_gateCount_le (width.size - 2)
  have second := predicate_gateCount_le (2 * width.size - 2)
  have clock := TerminalPredicate.clockDivisorGates_length_le width
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  change _ ≤ 10 * (width.size + 2 + width.size) + 1 at clock
  cases zero with
  | false =>
      rw [prepare, ite_eq_right Bool.false_ne_true, NativeControl.conditionGates_length]
      unfold NativeControl.conditionCount
      omega
  | true =>
      rw [prepare, ite_eq_left rfl, TerminalPredicate.gates_length]
      omega

private lemma middle_length (width : Nat) (zero : Bool) : (middle width zero).length ≤ 3 := by
  cases zero <;> simp [middle, PhaseGates.complementGates, PhaseGates.updateGates]

def phaseBound (width : Nat) : Nat := 6 * (38 * width + 31) + 18

lemma phase_card (width : Nat) (enough : 2 ≤ width.size) (zero : Bool) :
    (program width enough zero).eventCost.card ≤ phaseBound width := by
  have actual := ControlledPredicated.predicated_card width
    (prepare width enough zero) (middle width zero)
  have before := prepare_length width enough zero
  have payload := middle_length width zero
  unfold phaseBound
  exact actual.trans (by omega)

lemma phase_time (width : Nat) (enough : 2 ≤ width.size) (zero : Bool) :
    (program width enough zero).evaluatedEventDepth Resource.Event.quantumDuration ≤
      phaseBound width := by
  have actual := ControlledPredicated.predicated_time width
    (prepare width enough zero) (middle width zero)
  have before := prepare_length width enough zero
  have payload := middle_length width zero
  unfold phaseBound
  exact actual.trans (by omega)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledPhaseUpdates
