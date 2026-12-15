/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Rotation
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime

/-! # Exact native resources of the parameterized adjacent-CNOT rotation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

lemma rotation_cnot_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (rotationProgram params).eventCost = 3 * (width params - 1) := by
  rw [rotationProgram, programList_cnot_count_eq_sum]
  exact EncodedBit.Word.adjacentShiftLeftGates_cnotMultiplicity_sum
    (targetWord params) (targetWord_distinct params)

lemma rotation_toffoli_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (rotationProgram params).eventCost = 0 := by
  rw [rotationProgram, programList_toffoli_count_eq_sum]
  exact EncodedBit.Word.adjacentShiftLeftGates_toffoliMultiplicity_sum
    (targetWord params) (targetWord_distinct params)

lemma rotation_x_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (rotationProgram params).eventCost = 0 := by
  rw [rotationProgram, programList_x_count_eq_sum]
  exact EncodedBit.Word.adjacentShiftLeftGates_xMultiplicity_sum
    (targetWord params) (targetWord_distinct params)

lemma rotation_quantumTime (params : Parameters) :
    (rotationProgram params).evaluatedEventDepth Resource.Event.quantumDuration =
      3 * (width params - 1) := by
  rw [rotationProgram, programList_quantumTime, rotationGates]
  exact EncodedBit.Word.adjacentShiftLeftGates_length
    (targetWord params) (targetWord_distinct params)

def inverseRotationProgram (params : Parameters) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (inverseRotationGates params)

/-- Reversal retains and pays every native instruction. -/
lemma inverseRotation_event_count (params : Parameters)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (inverseRotationProgram params).eventCost =
      ResourcePool.count focus (rotationProgram params).eventCost := by
  simp only [inverseRotationProgram, rotationProgram, programList_eventCost,
    ResourcePool.count_ofList, inverseRotationGates, List.map_reverse, List.count_reverse]

lemma inverseRotation_quantumTime (params : Parameters) :
    (inverseRotationProgram params).evaluatedEventDepth Resource.Event.quantumDuration =
      3 * (width params - 1) := by
  rw [inverseRotationProgram, programList_quantumTime, inverseRotationGates,
    List.length_reverse, rotationGates]
  exact EncodedBit.Word.adjacentShiftLeftGates_length
    (targetWord params) (targetWord_distinct params)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
