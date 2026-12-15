/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Core.Execution.Circuit.Allocation
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-! # Events and gate duration of the original result readouts -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {width : Nat}

/-- The actual original result-word sequence measures precisely one qubit per physical position. -/
lemma resultReadouts_measurement_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output)).Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (.measurement (2 : ℕ+))
      ((Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
        (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
        (resultReadouts physical sameWires target output)).resourcePool path) = width := by
  rw [Circuit.measurementSequence_qubit_resourcePool _ (by
    intro item member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact resultWire_qubit physical sameWires (target.bit index))]
  simp only [resultReadouts, List.length_ofFn, Circuit.zEvent, ResourcePool.count_nsmul,
    ResourcePool.count_singleton_self, Nat.mul_one]

lemma placed_quantumTime_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (program : UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum)
    (bounded : program.evaluatedEventDepth (fun _ => 1) ≤ 1) (path : Unit) :
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false)
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires program)).depth
        Resource.Event.quantumDuration path ≤ 1 := by
  change DepthExpr.depthEval Resource.Event.quantumDuration
    ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires program).eventDepth
      BitWord.model services) ≤ 1
  refine (DepthExpr.depthEval_mono Resource.Event.quantumDuration_le_one _).trans ?_
  rw [unitaryOfEqualWires_depth, UnitaryCircuit.unitaryCircuit_unit_depth_classical_context]
  exact bounded

/-- Sequential actual MZ writes retain no quantum-gate duration, without removing their events. -/
lemma resultReadouts_quantumTime (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output)).Path) :
    (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output)).depth
        Resource.Event.quantumDuration path = 0 := by
  rw [Circuit.measurementSequence_depth]
  simp only [Circuit.zEvent, Resource.Event.quantumDuration_measurement, List.map_const',
    List.sum_replicate, smul_zero]

end

end QuantumAlg.EncodedBit.WindowLookup
