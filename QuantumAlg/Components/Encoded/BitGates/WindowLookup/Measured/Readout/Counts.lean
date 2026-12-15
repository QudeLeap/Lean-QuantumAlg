/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Execution.Measurement.Sequence

/-! # Native gate counts for the measured readout -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {width : Nat}

private lemma placed_gate_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (program : UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum)
    (coordinate : AlgorithmGate.Coordinate) (path : Unit) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (.gate coordinate) ((Circuit.unitary (operations := BitWord.model)
        (classicalOracles := services) (allowAllocation := false)
        (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires program)).resourcePool
          path) =
      ResourcePool.count (model := .quantum AlgorithmGate.model oracles)
        (.gate coordinate) program.eventCost := by
  change ResourcePool.count
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate coordinate)
    (ResourcePool.ofList ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      program).eventTrace BitWord.model services)) = _
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost _ BitWord.model services,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context, unitaryOfEqualWires_cost]

private lemma wordHadamard_gate_count (physical : QubitLayout encoding.width)
    (target : Word encoding width)
    (distinct : Function.Injective fun index => (target.bit index).wire)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.gate coordinate)
      (wordHadamardProgram physical oracles target distinct).eventCost =
        if AlgorithmGate.Coordinate.singleQubit = coordinate then width else 0 := by
  rw [wordHadamardProgram_eventCost, ResourcePool.count_nsmul,
    ResourcePool.count_singleton]
  cases coordinate <;> simp

private lemma resultReadouts_gate_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
    (coordinate : AlgorithmGate.Coordinate)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output)).Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (.gate coordinate) ((Circuit.measurementSequence (gates := AlgorithmGate.model)
        (oracles := oracles) (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) (resultReadouts physical sameWires target output)).resourcePool
          path) = 0 := by
  rw [Circuit.measurementSequence_qubit_resourcePool _ (by
    intro item member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact resultWire_qubit physical sameWires (target.bit index)), ResourcePool.count_nsmul,
    ResourcePool.count_singleton]
  rfl

end

end QuantumAlg.EncodedBit.WindowLookup
