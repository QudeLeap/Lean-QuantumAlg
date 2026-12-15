/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Stage
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Controlled.Resources

/-! # Actual selected-add stage resources before whole-schedule symbolic aggregation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

variable (params : Parameters) {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (port : MultiplierPort params saved) (outer : EncodedBit saved)
  (outerMultiplier : (operandSavedBit params saved outer).wire ≠
    (operandMultiplierBit params saved port).wire)

lemma operandAddition_eventCost :
    (operandAdditionProgram params saved).eventCost =
      (Controlled.controlledAdditionProgram params).eventCost := by
  rw [operandAdditionProgram, programList_eventCost, operandAdditionGates,
    map_event_prodLeft, Controlled.controlledAdditionProgram, programList_eventCost]

/-- All selected arithmetic is charged beside the same two native latch Toffolis. -/
lemma stage_toffoli_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (stageProgram params saved port outer outerMultiplier).eventCost =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (Controlled.controlledAdditionProgram params).eventCost + 2 := by
  rw [stageProgram, Selection.toffoli_count,
    ← programList_toffoli_count_eq_sum
      (layout := QubitLayout.canonical (operandEncoding params saved).width) (oracles := .empty)]
  change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
    (operandAdditionProgram params saved).eventCost + 2 = _
  rw [operandAddition_eventCost]

lemma stage_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (stageProgram params saved port outer outerMultiplier).eventCost =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (Controlled.controlledAdditionProgram params).eventCost := by
  rw [stageProgram, Selection.cnot_count,
    ← programList_cnot_count_eq_sum
      (layout := QubitLayout.canonical (operandEncoding params saved).width) (oracles := .empty)]
  change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
    (operandAdditionProgram params saved).eventCost = _
  rw [operandAddition_eventCost]

lemma stage_x_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (stageProgram params saved port outer outerMultiplier).eventCost =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (Controlled.controlledAdditionProgram params).eventCost := by
  rw [stageProgram, Selection.x_count,
    ← programList_x_count_eq_sum
      (layout := QubitLayout.canonical (operandEncoding params saved).width) (oracles := .empty)]
  change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
    (operandAdditionProgram params saved).eventCost = _
  rw [operandAddition_eventCost]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
