/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Components
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Address.Coefficient.Runtime.Resources
import all QuantumAlg.Components.GateModel.Algorithm.Resources

/-! # Independent linear bounds for actual remainder and coefficient metadata preparation -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAddress

noncomputable section
open EncodedBit NumberTheory.SharedEEA

lemma remainder_single (width : Nat) (positive : 1 ≤ width) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (remainderProgram width positive).eventCost ≤ ScanMetadata.addressWidth width := by
  simp only [remainderProgram, UnitaryCircuit.seq_eventCost, ResourcePool.count_add,
    subtractProgram_singleQubit_count, Nat.add_zero, constantProgram_singleQubit_count]
  exact Word.constantOneIndices_length_le _

lemma remainder_card (width : Nat) (positive : 1 ≤ width) :
    (remainderProgram width positive).eventCost.card ≤ 22 * (width + 1) := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card]
  have first := remainderProgram_toffoli_count width positive
  have second := remainderProgram_cnot_count width positive
  have third := remainder_single width positive
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  change _ ≤ width.size + 1 at third
  change _ = 6 * (width.size + 1 - 1) at first
  change _ = 3 * (width.size + 1 + 2 * (width.size + 1 - 1) +
    2 * (width.size + 1 - 2)) at second
  omega

lemma remainder_time (width : Nat) (positive : 1 ≤ width) :
    (remainderProgram width positive).evaluatedEventDepth Resource.Event.quantumDuration ≤
      16 * (width + 1) := by
  have enough : 2 ≤ ScanMetadata.addressWidth width := by
    have sizePositive := Nat.size_pos.mpr positive
    change 2 ≤ width.size + 1
    omega
  have actual := remainderProgram_quantumTime_le width positive enough
  have bits := Word.constantOneIndices_length_le (remainderConstant width).toFin
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  change _ ≤ width.size + 1 at bits
  change _ ≤ _ + 3 * (5 * (width.size + 1) - 5) at actual
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAddress

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAddress

noncomputable section
open EncodedBit NumberTheory.SharedEEA

lemma coefficient_address_card (width : Nat) (positive : 1 ≤ width) :
    (runtimeCoefficientProgram width positive).eventCost.card ≤ 42 * (width + 1) := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card,
    runtimeCoefficientProgram_toffoli_count, runtimeCoefficientProgram_cnot_count,
    runtimeCoefficientProgram_singleQubit_count]
  have bits := Word.constantOneIndices_length_le (coefficientConstant width).toFin
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  change _ ≤ width.size + 1 at bits
  change 2 + _ + 3 * (width.size + 1 + 2 * (width.size + 1 - 1) +
    2 * (width.size + 1 - 2) + 8 * (width.size + 1 - 1)) ≤ _
  omega

private lemma native_word_time_card {Data : Type} {encoding : BinaryLabelEncoding Data}
    (gates : List (GateSpec encoding)) :
    (GateSpec.programList (QubitLayout.canonical _) .empty gates).evaluatedEventDepth
      Resource.Event.quantumDuration =
        (GateSpec.programList (QubitLayout.canonical _) .empty gates).eventCost.card := by
  rw [GateSpec.programList_quantumTime, AlgorithmGate.algorithmGate_unitaryEventCost_card]
  have actual := GateSpec.primitiveEventCount_programList
    (layout := QubitLayout.canonical _) (oracles := .empty) gates
  rw [GateSpec.primitiveEventCount] at actual
  omega

lemma coefficient_address_time (width : Nat) (positive : 1 ≤ width) :
    (runtimeCoefficientProgram width positive).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ 42 * (width + 1) := by
  exact (native_word_time_card (runtimeCoefficientGates width positive)).trans_le
    (coefficient_address_card width positive)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAddress
