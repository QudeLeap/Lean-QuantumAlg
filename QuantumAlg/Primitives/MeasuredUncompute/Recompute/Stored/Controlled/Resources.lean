/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Controlled
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits.Quantum
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits.Resources
import all QuantumAlg.Components.Encoded.BitGates.Reflection.Resources

/-!
# Actual complete-path resources of the paid zero-control stored-mask correction

The two literal X instructions enclose the actual paid positive schedule. Each
chosen native arm remains H-CNOT-H. All source-bit copies and both real scratch
clears stay charged on every path, including paths taking identity quantum arms.
-/

namespace QuantumAlg.MeasuredUncompute.StoredControlledPhase

noncomputable section

open QuantumAlg Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
  (different : ∀ index, control.wire ≠ (word.bit index).wire)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

private lemma native_gate_count (coordinate : AlgorithmGate.Coordinate) (index : Fin width) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((native physical sameWires control word different index).eventCost
        BitWord.model services) =
      if coordinate = .singleQubit then 2 else if coordinate = .cnot then 1 else 0 := by
  rw [native, StoredPhase.nativeAt, unitaryOfEqualWires_cost,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context, controlledZ_eventCost]
  cases coordinate <;> simp

private lemma native_unitDepth (index : Fin width) :
    (native physical sameWires control word different index).evaluatedEventDepth
      (fun _ => 1) = 3 := rfl

private lemma flipCode_gate_count (coordinate : AlgorithmGate.Coordinate)
    (path : (flipCode (services := services) physical sameWires control).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((flipCode physical sameWires control).resourcePool path) =
        if coordinate = .singleQubit then 1 else 0 := by
  unfold flipCode at path ⊢
  rw [StoredBits.unitary_gate_count, StoredPhase.nativeAt, unitaryOfEqualWires_cost,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, GateSpec.program_eventTrace]
  cases coordinate <;> rfl

private lemma flipCode_quantumTime_le
    (path : (flipCode (services := services) physical sameWires control).Path) :
    (flipCode physical sameWires control).quantumTime path ≤ 1 := by
  have bound := StoredBits.unitary_time_le (ctx := ctx) (services := services)
    (StoredPhase.nativeAt physical sameWires ((GateSpec.x control).program physical .empty)) path
  exact bound.trans_eq (by rfl)

private lemma code_gate_count_le (coordinate : AlgorithmGate.Coordinate)
    (path : (code (services := services) physical sameWires control word different
      mask scratch).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((code physical sameWires control word different mask scratch).resourcePool path) ≤
        width * (if coordinate = .singleQubit then 2 else if coordinate = .cnot then 1 else 0) +
          2 * (if coordinate = .singleQubit then 1 else 0) := by
  unfold code tailCode at path ⊢
  simp only [Circuit.resourcePool_count_seq, flipCode_gate_count]
  have middle := StoredBits.code_gate_count_le
    (native physical sameWires control word different) (StoredPhase.inputs mask) scratch
    coordinate (if coordinate = .singleQubit then 2 else if coordinate = .cnot then 1 else 0)
    (fun index => (native_gate_count physical sameWires control word different
      coordinate index).le) path.2.1
  change ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
    ((positiveCode physical sameWires control word different mask scratch).resourcePool
      path.2.1) ≤ _ at middle
  omega

/-- Neither literal X nor any actual paid H-CNOT-H arm introduces a Toffoli. -/
lemma code_toffoli_count
    (path : (code (services := services) physical sameWires control word different
      mask scratch).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate .toffoli)
      ((code physical sameWires control word different mask scratch).resourcePool path) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using code_gate_count_le physical sameWires control word different mask scratch
    .toffoli path

/-- At most one real CNOT is taken for each of the original complete-mask positions. -/
lemma code_cnot_count_le
    (path : (code (services := services) physical sameWires control word different
      mask scratch).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate .cnot)
      ((code physical sameWires control word different mask scratch).resourcePool path) ≤
        width := by
  simpa using code_gate_count_le physical sameWires control word different mask scratch
    .cnot path

/-- Both outer control flips and both H gates in every selected arm remain charged. -/
lemma code_single_count_le
    (path : (code (services := services) physical sameWires control word different
      mask scratch).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate .singleQubit)
      ((code physical sameWires control word different mask scratch).resourcePool path) ≤
        2 * width + 2 := by
  simpa [Nat.mul_comm] using
    code_gate_count_le physical sameWires control word different mask scratch .singleQubit path

/-- Both X dependencies and every selected three-gate arm remain on the actual sequential path. -/
lemma code_quantumTime_le
    (path : (code (services := services) physical sameWires control word different
      mask scratch).Path) :
    (code physical sameWires control word different mask scratch).quantumTime path ≤
      3 * width + 2 := by
  unfold code tailCode at path ⊢
  simp only [StoredBits.quantumTime_sequence]
  have first := flipCode_quantumTime_le physical sameWires control path.1
  have last := flipCode_quantumTime_le physical sameWires control path.2.2
  have middle := StoredBits.code_quantumTime_le
    (native physical sameWires control word different) (StoredPhase.inputs mask) scratch 3
    (fun index => (native_unitDepth physical sameWires control word different index).le)
    path.2.1
  change (positiveCode physical sameWires control word different mask scratch).quantumTime
    path.2.1 ≤ width * 3 at middle
  omega

/-- Every actual path pays all original source-bit copies and both real scratch clears. -/
lemma code_classical_weight
    (path : (code (services := services) physical sameWires control word different
      mask scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code physical sameWires control word different mask scratch).resourcePool path) =
        width + 2 := by
  unfold code tailCode at path ⊢
  rw [StoredBits.classicalWeight_seq (services := services),
    StoredBits.classicalWeight_seq (services := services)]
  simp only [flipCode, StoredBits.pure_classical_weight, zero_add, add_zero]
  exact positiveCode_classical_weight physical sameWires control word different mask scratch
    path.2.1

end

end QuantumAlg.MeasuredUncompute.StoredControlledPhase
