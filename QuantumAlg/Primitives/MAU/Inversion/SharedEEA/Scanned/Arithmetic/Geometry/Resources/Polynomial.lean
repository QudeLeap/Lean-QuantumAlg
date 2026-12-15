/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Source
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Geometry.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Geometry.Coefficient.Runtime.Resources
import all QuantumAlg.Components.GateModel.Algorithm.Resources
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime

/-! # Polynomial bounds for the actual complete full-carry geometry words -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticGeometry

noncomputable section
open EncodedBit NumberTheory.SharedEEA

private lemma remainder_single (width : Nat) (positive : 1 ≤ width) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (remainderProgram width positive).eventCost ≤ fullWidth width := by
  simp only [remainderProgram, UnitaryCircuit.seq_eventCost, ResourcePool.count_add,
    subtractProgram_singleQubit_count, Nat.add_zero, constantProgram_singleQubit_count]
  exact Word.constantOneIndices_length_le _

lemma geometry_remainder_card (width : Nat) (positive : 1 ≤ width) :
    (remainderProgram width positive).eventCost.card ≤ 22 * (width + 2) := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card]
  have first := remainderProgram_toffoli_count width positive
  have second := remainderProgram_cnot_count width positive
  have third := remainder_single width positive
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  change _ ≤ width.size + 2 at third
  change _ = 6 * (width.size + 2 - 1) at first
  change _ = 3 * (width.size + 2 + 2 * (width.size + 2 - 1) +
    2 * (width.size + 2 - 2)) at second
  omega

lemma geometry_remainder_time (width : Nat) (positive : 1 ≤ width) :
    (remainderProgram width positive).evaluatedEventDepth Resource.Event.quantumDuration ≤
      16 * (width + 2) := by
  have enough : 2 ≤ fullWidth width := by change 2 ≤ width.size + 1 + 1; omega
  have actual := remainderProgram_quantumTime_le width positive enough
  have bits := Word.constantOneIndices_length_le (remainderConstant width).toFin
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  change _ ≤ width.size + 2 at bits
  change _ ≤ _ + 3 * (5 * (width.size + 2) - 5) at actual
  omega

lemma geometry_coefficient_card (width : Nat) (positive : 1 ≤ width) :
    (runtimeCoefficientProgram width positive).eventCost.card ≤ 43 * (width + 2) := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card, runtimeCoefficientProgram_toffoli_count,
    runtimeCoefficientProgram, GateSpec.programList_cnot_count_eq_sum,
    GateSpec.programList_x_count_eq_sum, runtimeCoefficientGates_cnot_count,
    runtimeCoefficientGates_x_count]
  have first := Word.constantOneIndices_length_le (coefficientConstant width false).toFin
  have second := Word.constantOneIndices_length_le (coefficientConstant width true).toFin
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  change _ ≤ width.size + 2 at first second
  change 2 + (_ + _) + 3 * (width.size + 2 + 2 * (width.size + 2 - 1) +
    2 * (width.size + 2 - 2) + 8 * (width.size + 2 - 1)) ≤ _
  omega

lemma geometry_coefficient_time (width : Nat) (positive : 1 ≤ width) :
    (runtimeCoefficientProgram width positive).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ 43 * (width + 2) := by
  have native := GateSpec.primitiveEventCount_programList
    (layout := QubitLayout.canonical _) (oracles := .empty)
    (runtimeCoefficientGates width positive)
  change GateSpec.primitiveEventCount (runtimeCoefficientProgram width positive) = _ at native
  rw [GateSpec.primitiveEventCount] at native
  have card := geometry_coefficient_card width positive
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card] at card
  rw [runtimeCoefficientProgram, GateSpec.programList_quantumTime]
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticGeometry
