/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Cleanup.Program
import all QuantumAlg.Primitives.MAU.Addition.HRS.Carry.Resources

/-! # Actual dirty-work controlled sparse doubling cleanup counts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Cleanup
noncomputable section
open EncodedBit GateSpec ModularAddition

private lemma comparison_events (params : Parameters) (certificate : Certificate params) :
    (comparisonGates params certificate).map (GateSpec.event .empty) =
      (MAU.Addition.HRS.carryGates (highWidth params)
        (comparisonConstant params certificate)).map (GateSpec.event .empty) := by
  rw [comparisonGates, List.map_map]
  apply List.map_congr_left
  intro gate _present
  exact (comparisonSubsystem params certificate).placeGate_event
    (ModularAddition.carry_onto (highWidth params)) (encoding_onto params) .empty gate

lemma comparison_eventCost (params : Parameters) (certificate : Certificate params) :
    (programList (QubitLayout.canonical (encoding params).width) .empty
      (comparisonGates params certificate)).eventCost =
      (MAU.Addition.HRS.carryProgram (highWidth params)
        (comparisonConstant params certificate)).eventCost := by
  rw [MAU.Addition.HRS.carryProgram, programList_eventCost, programList_eventCost,
    comparison_events]

private lemma comparison_sum (params : Parameters) (certificate : Certificate params)
    (coordinate : AlgorithmGate.Coordinate) :
    ((comparisonGates params certificate).map fun gate =>
      match coordinate with
      | .toffoli => toffoliMultiplicity gate
      | .cnot => cnotMultiplicity gate
      | .singleQubit => xMultiplicity gate).sum =
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (MAU.Addition.HRS.carryProgram (highWidth params)
        (comparisonConstant params certificate)).eventCost := by
  cases coordinate
  · rw [← programList_toffoli_count_eq_sum (layout := QubitLayout.canonical _) (oracles := .empty),
      comparison_eventCost]
  · rw [← programList_cnot_count_eq_sum (layout := QubitLayout.canonical _) (oracles := .empty),
      comparison_eventCost]
  · rw [← programList_x_count_eq_sum (layout := QubitLayout.canonical _) (oracles := .empty),
      comparison_eventCost]

lemma cleanup_toffoli_count (params : Parameters) (certificate : Certificate params) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (cleanupProgram params certificate).eventCost =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (MAU.Addition.HRS.carryProgram (highWidth params)
          (comparisonConstant params certificate)).eventCost +
      4 * ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (MAU.Addition.HRS.carryProgram (highWidth params)
          (comparisonConstant params certificate)).eventCost := by
  rw [cleanupProgram, programList_toffoli_count_eq_sum, cleanupGates,
    List.map_append, List.sum_append, selectedComparisonGates,
    listWithDirtyControl_toffoliMultiplicity_sum,
    comparison_sum params certificate .cnot, comparison_sum params certificate .toffoli]
  rfl

lemma cleanup_cnot_count (params : Parameters) (certificate : Certificate params) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (cleanupProgram params certificate).eventCost =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (MAU.Addition.HRS.carryProgram (highWidth params)
          (comparisonConstant params certificate)).eventCost + 1 := by
  rw [cleanupProgram, programList_cnot_count_eq_sum, cleanupGates,
    List.map_append, List.sum_append, selectedComparisonGates,
    listWithDirtyControl_cnotMultiplicity_sum, comparison_sum params certificate .singleQubit]
  rfl

lemma cleanup_x_count (params : Parameters) (certificate : Certificate params) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (cleanupProgram params certificate).eventCost = 0 := by
  rw [cleanupProgram, programList_x_count_eq_sum, cleanupGates,
    List.map_append, List.sum_append, selectedComparisonGates,
    listWithDirtyControl_xMultiplicity_sum]
  rfl
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Cleanup
