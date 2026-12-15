/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Controlled.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Resources
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime
import all QuantumAlg.Components.Encoded.BitGates.Resources

/-!
# Exact clean-work controlled modular-addition events and schedule
-/

namespace
  QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition.Controlled

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

/-- Exact clean-work lowering: each source CNOT costs one Toffoli and each source
Toffoli costs three. Both compute and uncompute instructions are in this list. -/
lemma controlledAddition_toffoli_eq (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (controlledAdditionProgram params).eventCost =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (additionProgram params).eventCost +
      3 * ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (additionProgram params).eventCost := by
  rw [controlledAdditionProgram, programList_toffoli_count_eq_sum,
    controlledAdditionGates, controlledListWithWorkGates_toffoliMultiplicity_sum]
  rw [← programList_cnot_count_eq_sum
      (layout := QubitLayout.canonical (selectorEncoding params).width) (oracles := .empty),
    ← programList_toffoli_count_eq_sum
      (layout := QubitLayout.canonical (selectorEncoding params).width) (oracles := .empty)]
  rw [lifted_eventCost]

/-- The source X coordinate becomes actual controlled CNOT instructions. -/
lemma controlledAddition_cnot_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (controlledAdditionProgram params).eventCost = 2 * carryHighCount params := by
  rw [controlledAdditionProgram, programList_cnot_count_eq_sum, controlledAdditionGates,
    controlledListWithWorkGates_cnotMultiplicity_sum]
  rw [← programList_x_count_eq_sum
    (layout := QubitLayout.canonical (selectorEncoding params).width) (oracles := .empty),
    lifted_eventCost, symbolic_x]

/-- The lowered list contains no uncontrolled X instruction. -/
lemma controlledAddition_x_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (controlledAdditionProgram params).eventCost = 0 := by
  rw [controlledAdditionProgram, programList_x_count_eq_sum, controlledAdditionGates,
    controlledListWithWorkGates_xMultiplicity_sum]

/-- Closed Toffoli count with the actual high-bit carry coordinate retained symbolically. -/
lemma controlledAddition_symbolic_toffoli (params : Parameters) (hw : 3 ≤ width params)
    (odd : (complement params).testBit 0 = true) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (controlledAdditionProgram params).eventCost =
      (17 * width params - 16 + termsCNOTs params +
        carryHighCount params) +
      3 * (36 * width params - 40 + termsToffolis params) := by
  rw [controlledAddition_toffoli_eq, symbolic_cnot,
    symbolic_toffoli params hw odd]

/-- Every emitted controlled instruction belongs to the actual native alphabet. -/
lemma controlledAddition_count_zero_of_outside (params : Parameters)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty))
    (outside : focus ∉ primitiveAlphabet) :
    ResourcePool.count focus (controlledAdditionProgram params).eventCost = 0 :=
  programList_count_zero_of_not_mem_primitiveAlphabet
    (QubitLayout.canonical (selectorEncoding params).width)
    (controlledAdditionGates params) focus outside

/-- Real serial duration of the lowered program, charged from its native instruction schedule. -/
lemma controlledAddition_symbolic_quantumTime (params : Parameters) (hw : 3 ≤ width params)
    (odd : (complement params).testBit 0 = true) :
    (controlledAdditionProgram params).evaluatedEventDepth Resource.Event.quantumDuration =
      (17 * width params - 16 + termsCNOTs params +
        carryHighCount params) +
      3 * (36 * width params - 40 + termsToffolis params) +
      2 * carryHighCount params := by
  have duration :
      (controlledAdditionProgram params).evaluatedEventDepth Resource.Event.quantumDuration =
        primitiveEventCount (controlledAdditionProgram params) := by
    rw [controlledAdditionProgram, programList_quantumTime, primitiveEventCount_programList]
  rw [duration, primitiveEventCount, controlledAddition_x_count,
    controlledAddition_cnot_count, controlledAddition_symbolic_toffoli params hw odd]
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition.Controlled
