/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Correction.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Sparse.Resources

/-! # Exact actual sparse doubling low-bit and full-suffix correction counts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Correction
noncomputable section
open EncodedBit GateSpec ModularAddition

lemma correction_event_count (params : Parameters)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (correctionProgram params).eventCost =
      ([.gate .cnot].count focus) + termsCount params focus := by
  rw [correctionProgram, programList_eventCost, ResourcePool.count_ofList,
    correctionGates, List.map_append, List.count_append, signedSuffix_count]
  rfl

lemma correction_cnot_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (correctionProgram params).eventCost = 1 + termsCNOTs params := by
  rw [correction_event_count, termsCount_cnot]
  rfl

lemma correction_toffoli_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (correctionProgram params).eventCost = termsToffolis params := by
  rw [correction_event_count, termsCount_toffoli]
  simp

lemma correction_x_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (correctionProgram params).eventCost = 0 := by
  rw [correction_event_count, termsCount_x]
  rfl
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Correction
