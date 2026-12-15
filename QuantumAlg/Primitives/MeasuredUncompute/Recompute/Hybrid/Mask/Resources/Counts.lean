/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Counts
import all QuantumAlg.Components.Encoded.Circuit.Stored.Phase.Resources
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Controlled.Resources
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask

/-! # Actual full-mask native coordinates for both allocation permissions -/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask.NativeCounts
noncomputable section
open Execution EncodedBit
variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}
  (physical : QubitLayout encoding.width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)

lemma phase_count (word : EncodedBit.Word encoding width)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (coordinate : AlgorithmGate.Coordinate)
    (path : (phaseCode (services := services) physical same word mask scratch
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((phaseCode (services := services) physical same word mask scratch
        (allowAllocation := allowAllocation)).resourcePool path) ≤
      width * (if coordinate = .singleQubit then 1 else 0) := by
  have actual := StoredNative.bits_count (services := services)
    (allowAllocation := allowAllocation) coordinate (StoredPhase.native physical same word)
    (StoredPhase.inputs mask) scratch (fun _ => if coordinate = .singleQubit then 1 else 0)
    (fun index => (StoredPhase.native_gate_count physical same word coordinate index).le) path
  simpa only [phaseCode, List.map_const', List.length_finRange, List.sum_replicate,
    smul_eq_mul] using actual

private lemma flip_count (control : EncodedBit encoding) (coordinate : AlgorithmGate.Coordinate)
    (path : (flipCode (services := services) physical same control
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((flipCode (services := services) physical same control
        (allowAllocation := allowAllocation)).resourcePool path) =
        if coordinate = .singleQubit then 1 else 0 := by
  unfold flipCode at path ⊢
  change ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
    (ResourcePool.ofList ((StoredPhase.nativeAt physical same
      ((GateSpec.x control).program physical .empty)).eventTrace BitWord.model services)) = _
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost
    (StoredPhase.nativeAt physical same ((GateSpec.x control).program physical .empty))
      BitWord.model services,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context, StoredPhase.nativeAt,
    unitaryOfEqualWires_cost, ← UnitaryCircuit.ofList_eventTrace_eq_eventCost,
    GateSpec.program_eventTrace]
  cases coordinate <;> rfl

lemma negative_count (control : EncodedBit encoding)
    (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (coordinate : AlgorithmGate.Coordinate)
    (path : (negativeCode (services := services) physical same control word different mask scratch
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((negativeCode (services := services) physical same control word different mask scratch
        (allowAllocation := allowAllocation)).resourcePool path) ≤
      width * (if coordinate = .singleQubit then 2 else if coordinate = .cnot then 1 else 0) +
        2 * (if coordinate = .singleQubit then 1 else 0) := by
  unfold negativeCode tailCode at path ⊢
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq, flip_count, flip_count]
  have middle := StoredNative.bits_count (services := services)
    (allowAllocation := allowAllocation) coordinate
    (StoredControlledPhase.native physical same control word different)
    (StoredPhase.inputs mask) scratch
    (fun _ => if coordinate = .singleQubit then 2 else if coordinate = .cnot then 1 else 0)
    (fun index => (StoredControlledPhase.native_gate_count physical same control word different
      coordinate index).le) path.2.1
  simp only [List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul] at middle
  change ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
    ((positiveCode (services := services) physical same word mask scratch control different
      (allowAllocation := allowAllocation)).resourcePool path.2.1) ≤ _ at middle
  omega
end
end QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask.NativeCounts
