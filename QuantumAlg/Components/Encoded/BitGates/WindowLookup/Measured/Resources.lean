/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Trace
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-!
# Actual result-word measurement/reset resources

The same allocation-free circuit contains one real Z measurement per result
wire and the paid packing instruction. Its two physical gate layers give
quantum depth at most two; all measurement writes and classical feedback
remain in the actual dependency expression and native event accounting.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {width : Nat}

private lemma pure_measurement_count
    (program : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout) (path : Unit) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (.measurement (2 : ℕ+))
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) program).resourcePool path) = 0 := by
  change ResourcePool.count
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.measurement (2 : ℕ+))
    (ResourcePool.ofList (program.eventTrace BitWord.model services)) = 0
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost program BitWord.model services]
  exact UnitaryCircuit.unitaryCircuit_event_count_classical_context _ _ _ (.measurement (2 : ℕ+))

/-- No H, pack or selected X instruction adds a measurement to the actual result-word circuit. -/
lemma measuredResetWordCircuit_measurement_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))
    (path : (measuredResetWordCircuit (oracles := oracles) (services := services)
      physical sameWires target distinct output mask).Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (.measurement (2 : ℕ+))
      ((measuredResetWordCircuit physical sameWires target distinct output mask).resourcePool
        path) = width := by
  dsimp only [measuredResetWordCircuit, measuredResetWordGrouped, Circuit.Path] at path
  unfold measuredResetWordCircuit measuredResetWordGrouped
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    Circuit.resourcePool_count_seq, pure_measurement_count, resultReadouts_measurement_count]
  have packed : ResourcePool.count
      (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.measurement (2 : ℕ+))
      ((MaskParity.instruction (resultPackOp output mask)).resourcePool path.2.2.1) = 0 := by
    change ResourcePool.count
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (.measurement (2 : ℕ+)) (ResourcePool.singleton
        (.classicalOperation (.nominalEncoding (.packFiniteBits width)))) = 0
    simp only [ResourcePool.count_singleton]
    split
    · contradiction
    · rfl
  rw [packed]
  obtain ⟨selected, _, trace⟩ :=
    resultGroupedCorrection_eventTrace physical sameWires target output oracles distinct
      services path.2.2.2
  unfold Circuit.resourcePool
  rw [trace, ResourcePool.ofList_replicate, ResourcePool.count_scale]
  have noMeasure : ResourcePool.count (model := .quantum AlgorithmGate.model oracles BitWord.model
      services) (.measurement (2 : ℕ+)) (ResourcePool.singleton (.gate .singleQubit)) = 0 := by
    rw [ResourcePool.count_singleton]
    rfl
  rw [noMeasure]
  omega

/-- Actual parallel H and stored-outcome X contribute at most two quantum dependencies. -/
lemma measuredResetWordCircuit_quantumTime_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))
    (path : (measuredResetWordCircuit (oracles := oracles) (services := services)
      physical sameWires target distinct output mask).Path) :
    (measuredResetWordCircuit physical sameWires target distinct output mask).depth
      Resource.Event.quantumDuration path ≤ 2 :=
  measuredResetWordGrouped_quantumTime_le physical sameWires target distinct output mask path

/-- The complete existing caller context is the exact resident and auxiliary peak. -/
lemma measuredResetWordCircuit_spaces (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))
    (path : (measuredResetWordCircuit (oracles := oracles) (services := services)
      physical sameWires target distinct output mask).Path) :
    (measuredResetWordCircuit physical sameWires target distinct output mask).peakResidentSpace
      path = ctx.residentSpace ∧
    (measuredResetWordCircuit physical sameWires target distinct output mask).peakAuxiliarySpace
      path = ctx.auxiliarySpace :=
  ⟨Circuit.fixed_peakResidentSpace _ _, Circuit.fixed_peakAuxiliarySpace _ _⟩

end

end QuantumAlg.EncodedBit.WindowLookup
