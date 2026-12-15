/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Size
import QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Primitives.WalshHadamard.Readout.Execution
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Complete native Walsh readout syntax for both one-query endpoints -/

namespace QuantumAlg.WalshHadamard.Readout

open Execution UnitaryCircuit

noncomputable section

private lemma castLayout_size {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {source target : QuantumLayout count} (same : source = target)
    (body : UnitaryCircuit gates oracles source) :
    (body.castLayout same).size = body.size := by
  cases same
  rfl

private lemma singleQubitAt_size {count : Nat} (layout : QuantumLayout count)
    (oracles : OracleModel) (gate : UnitaryOperator (Qubits 1))
    (target : Fin count) (qubit : (layout.wire target).dimension = 2) :
    (Gate.singleQubitAt layout oracles gate target qubit).size = 1 := rfl

private lemma hadamard_size (oracles : OracleModel) (n : Nat) :
    (Gate.HadamardLayer.circuit oracles n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Gate.HadamardLayer.circuit, castLayout_size, UnitaryCircuit.tensor,
        unitaryCircuit_parallel_size, singleQubitAt_size, ih]
      omega

private lemma native_size (n : Nat) : (Native.zeroInputProgram n).size = 4 * n + 11 := by
  have query : (XorOracle.circuit AlgorithmGate.model n).size = 1 := rfl
  simp only [Native.zeroInputProgram, Native.targetFlip, Native.queryPipeline, Native.finalLayer,
    unitaryCircuit_seq_size, castLayout_size, UnitaryCircuit.tensor, unitaryCircuit_parallel_size,
    singleQubitAt_size, hadamard_size, query, unitaryCircuit_identity_size]
  omega

/-- Count every stored gate, allocation, measurement, composition and final pack. -/
lemma code_size (n : Nat) : (code n).size = 8 * n + 23 := by
  have placed : (program n).size = 1 + (Native.zeroInputProgram n).size :=
    unitaryOfEqualWires_size (runtimeLayout n) (preparedContext n).quantumLayout
      (runtime_wires n) (Native.zeroInputProgram n)
  have programSize : (program n).size = 4 * n + 12 := by
    rw [placed, native_size]
    omega
  have retained : (allocationCode n).size =
      1 + 1 + (MeasurementCells.allocate (model := model n) (resultContext n) 2 n).size := rfl
  have allocated := MeasurementCells.allocate_size (model := model n) (resultContext n) 2 n
  have allocationSize : (allocationCode n).size = 2 * n + 3 := by
    rw [retained, allocated]
    omega
  simp only [code, beforeMeasurement, readoutCode, preparationCode,
    Circuit.circuit_seq_size, Circuit.circuit_prepareZero_size, Circuit.circuit_unitary_size,
    Circuit.circuit_classical_size, programSize, allocationSize,
    Circuit.measurementSequence_size, readouts_length]
  omega

/-- The width-only budget charges every constructor of the native query and its readout. -/
@[expose] public def codeSizeLimit (n : Nat) : Nat := 8 * n + 23

/-- The measured run has the exact size of its stored code. -/
lemma run_code_size (n : Nat) : (run n).code.size = codeSizeLimit n :=
  code_size n

end

end QuantumAlg.WalshHadamard.Readout
