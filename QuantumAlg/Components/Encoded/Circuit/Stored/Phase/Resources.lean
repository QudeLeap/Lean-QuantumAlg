/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Phase
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits.Quantum

/-! # Actual native resources of the paid stored-mask phase schedule -/

namespace QuantumAlg.EncodedBit.StoredPhase

noncomputable section

open QuantumAlg Execution

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (word : EncodedBit.Word encoding width)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

private lemma native_gate_count (coordinate : AlgorithmGate.Coordinate) (index : Fin width) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((native physical sameWires word index).eventCost BitWord.model services) =
        if coordinate = .singleQubit then 1 else 0 := by
  rw [native, nativeAt, unitaryOfEqualWires_cost,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, EncodedBit.pauliZ_eventTrace]
  cases coordinate <;> rfl

private lemma native_unitDepth (index : Fin width) :
    (native physical sameWires word index).evaluatedEventDepth (fun _ => 1) = 1 := rfl

/-- Every actual mask arm is a Pauli Z or identity, and neither uses a Toffoli. -/
lemma code_toffoli_count
    (path : (code (services := services) physical sameWires word mask scratch).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate .toffoli)
      ((code physical sameWires word mask scratch).resourcePool path) = 0 := by
  change (StoredBits.code (services := services) (native physical sameWires word)
    (inputs mask) scratch).Path at path
  change ResourcePool.count (model := StoredBits.model services) (.gate .toffoli)
    ((StoredBits.code (native physical sameWires word) (inputs mask) scratch).resourcePool path)
      = 0
  apply Nat.eq_zero_of_le_zero
  simpa only [Nat.mul_zero] using StoredBits.code_gate_count_le
    (native physical sameWires word) (inputs mask) scratch .toffoli 0
    (fun index => (native_gate_count physical sameWires word .toffoli index).le) path

/-- The actual one-bit classical copies are paid without introducing a CNOT gate. -/
lemma code_cnot_count
    (path : (code (services := services) physical sameWires word mask scratch).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate .cnot)
      ((code physical sameWires word mask scratch).resourcePool path) = 0 := by
  change (StoredBits.code (services := services) (native physical sameWires word)
    (inputs mask) scratch).Path at path
  change ResourcePool.count (model := StoredBits.model services) (.gate .cnot)
    ((StoredBits.code (native physical sameWires word) (inputs mask) scratch).resourcePool path)
      = 0
  apply Nat.eq_zero_of_le_zero
  simpa only [Nat.mul_zero] using StoredBits.code_gate_count_le
    (native physical sameWires word) (inputs mask) scratch .cnot 0
    (fun index => (native_gate_count physical sameWires word .cnot index).le) path

/-- Every complete actual path executes at most one native Z for each public position. -/
lemma code_single_count_le
    (path : (code (services := services) physical sameWires word mask scratch).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate .singleQubit)
      ((code physical sameWires word mask scratch).resourcePool path) ≤ width := by
  change (StoredBits.code (services := services) (native physical sameWires word)
    (inputs mask) scratch).Path at path
  change ResourcePool.count (model := StoredBits.model services) (.gate .singleQubit)
    ((StoredBits.code (native physical sameWires word) (inputs mask) scratch).resourcePool path)
      ≤ width
  simpa only [Nat.mul_one] using StoredBits.code_gate_count_le
    (native physical sameWires word) (inputs mask) scratch .singleQubit 1
    (fun index => (native_gate_count physical sameWires word .singleQubit index).le) path

/-- Actual native dependencies, including all selected arms, have this quantum time bound. -/
lemma code_quantumTime_le
    (path : (code (services := services) physical sameWires word mask scratch).Path) :
    (code physical sameWires word mask scratch).quantumTime path ≤ width := by
  change (StoredBits.code (services := services) (native physical sameWires word)
    (inputs mask) scratch).Path at path
  change (StoredBits.code (native physical sameWires word) (inputs mask) scratch).quantumTime
    path ≤ width
  simpa only [Nat.mul_one] using StoredBits.code_quantumTime_le
    (native physical sameWires word) (inputs mask) scratch 1
    (fun index => (native_unitDepth physical sameWires word index).le) path

end

end QuantumAlg.EncodedBit.StoredPhase
