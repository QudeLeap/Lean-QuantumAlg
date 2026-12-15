/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Shift
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.SourceWord.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.ShiftResources
import all QuantumAlg.Components.GateModel.Algorithm.Resources

/-! # Independent native resources of actual full selected shift blocks -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledShiftBlock

noncomputable section
open EncodedBit

private lemma lifted_length (width : Nat) (body : List (GateSpec (SharedEEA.encoding width))) :
    (ControlledSourceWord.liftedGates width body).length = body.length := by
  unfold ControlledSourceWord.liftedGates ControlledSourceWord.sourceGates
  erw [List.length_map, List.length_map]

private lemma selected_length (width : Nat) (body : List (GateSpec (SharedEEA.encoding width))) :
    (ControlledSourceWord.selectedGates width body).length =
      (body.map GateSpec.xMultiplicity).sum +
        ((body.map GateSpec.cnotMultiplicity).sum +
          4 * (body.map GateSpec.toffoliMultiplicity).sum) := by
  have represented : (ControlledSourceWord.selectedGates width body).length =
      (ControlledSourceWord.program width body).eventCost.card := by
    change (ExternalWord.gates (Scanned.encoding width)
      (ControlledSourceWord.sourceGates width body)).length =
        (ExternalWord.program (Scanned.encoding width)
          (ControlledSourceWord.sourceGates width body)).eventCost.card
    rw [ExternalWord.program, GateSpec.programList_eventCost_card]
  rw [represented, AlgorithmGate.algorithmGate_unitaryEventCost_card,
    ControlledSourceWord.program_toffoli_count, ControlledSourceWord.program_cnot_count,
    ControlledSourceWord.program_singleQubit_count, Nat.zero_add]

private lemma first_cost (width : Nat) (selected : Bool) :
    ((PhaseGuard.firstGates width selected).map GateSpec.xMultiplicity).sum +
      (((PhaseGuard.firstGates width selected).map GateSpec.cnotMultiplicity).sum +
        4 * ((PhaseGuard.firstGates width selected).map GateSpec.toffoliMultiplicity).sum) =
      (if selected then 1 else 2) := by
  cases selected <;> rfl

private lemma descending_cost (width : Nat) (selected : Bool) :
    ((PhaseGuard.descendingGates width selected).map GateSpec.xMultiplicity).sum +
      (((PhaseGuard.descendingGates width selected).map GateSpec.cnotMultiplicity).sum +
        4 * ((PhaseGuard.descendingGates width selected).map GateSpec.toffoliMultiplicity).sum) =
      (if selected then 4 else 6) := by
  cases selected <;> rfl

private lemma left_length (width : Nat) :
    (SharedEEA.ControlledShift.leftGates width).length =
      3 * (width + 2) + ShiftResources.incrementCount (2 + width.size) := by
  have actual := congrArg List.length
    (SharedEEA.ControlledShift.controlledShift_leftGates_trace width)
  simp only [List.length_map] at actual
  exact actual.trans (ShiftResources.left_count width)

private lemma right_length (width : Nat) :
    (SharedEEA.ControlledShift.rightGates width).length =
      3 * (width + 2) + ShiftResources.incrementCount (2 + width.size) := by
  have actual := congrArg List.length
    (SharedEEA.ControlledShift.controlledShift_rightGates_trace width)
  simp only [List.length_map] at actual
  exact actual.trans (ShiftResources.right_count width)

lemma actual_gates_length (width : Nat) (selected : Bool) :
    (gates width selected).length ≤ 93 * width + 202 := by
  simp only [gates, List.length_append, lifted_length, selected_length,
    List.map_reverse, List.sum_reverse, first_cost, descending_cost, left_length, right_length]
  have increment : ShiftResources.incrementCount (2 + width.size) ≤ 28 * (2 + width.size) := by
    unfold ShiftResources.incrementCount
    omega
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  cases selected <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

lemma actual_shift_card (width : Nat) (selected : Bool) :
    (program width selected).eventCost.card ≤ 93 * width + 202 := by
  rw [program, GateSpec.programList_eventCost_card]
  exact actual_gates_length width selected

lemma actual_shift_time (width : Nat) (selected : Bool) :
    (program width selected).evaluatedEventDepth Resource.Event.quantumDuration ≤
      93 * width + 202 := by
  rw [program, GateSpec.programList_quantumTime]
  exact actual_gates_length width selected

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledShiftBlock
