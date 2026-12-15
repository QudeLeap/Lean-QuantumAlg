/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Grover.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.Grover.Endpoint.Execution
import QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Algorithms.Grover.Execution
import all QuantumAlg.Algorithms.Grover.Elementary.Construction
import all QuantumAlg.Algorithms.Grover.Context
import all QuantumAlg.Algorithms.Grover.Storage
import all QuantumAlg.Components.Gates.Hadamard.Layer.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Components.Oracle.ZeroReflection.Workspace
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Stored syntax of the actual Grover search and readout -/

namespace QuantumAlg.GroverSearch

open Execution UnitaryCircuit ZeroReflection.Workspace

noncomputable section

private lemma hadamards_size (oracles : OracleModel) (n k : Nat) :
    (Elementary.hadamards oracles n k).size = 2 * n + 2 := by
  rw [Elementary.hadamards, unitaryCircuit_onBinaryPrefix_size]
  calc
    _ = 1 + (2 * n + 1) :=
      congrArg (1 + ·) (Gate.HadamardLayer.circuit_size oracles n)
    _ = 2 * n + 2 := by omega

private lemma step_size_le (n k : Nat) (nonzero : k ≠ 0) :
    (Elementary.step n k nonzero).size ≤ 26 * n + 21 := by
  have inverse := AlgorithmGate.oracleFreeAdjoints_size_le (Elementary.oracles n)
    (Elementary.hadamards .empty n k)
  change (Elementary.inverseHadamards (Elementary.oracles n) n k).size + 1 ≤
    2 * (Elementary.hadamards .empty n k).size at inverse
  rw [hadamards_size] at inverse
  have reflected := reflection_size_le (Elementary.oracles n) n k nonzero
  have oracle : (Elementary.oracle n k).size = 2 := rfl
  simp only [Elementary.step, Elementary.diffusion, unitaryCircuit_seq_size, hadamards_size, oracle]
  omega

private lemma program_size_le (n k : Nat) : (Elementary.circuit n k).size ≤ 28 * n + 25 := by
  by_cases zero : k = 0
  · rw [Elementary.circuit, dite_eq_left zero, hadamards_size]
    omega
  · have step := step_size_le n k zero
    rw [Elementary.circuit, dite_eq_right zero, unitaryCircuit_seq_size,
      unitaryCircuit_iterate_size, hadamards_size]
    omega

/-- The literal bound includes every stored gate and the paid measured readout. -/
lemma code_size_le (n k : Nat) : (code n k).size ≤ 32 * n + 37 := by
  have placed : (program n k).size = 1 + (Elementary.circuit n k).size :=
    unitaryOfEqualWires_size (QuantumSignature.qubits (totalQubits n k)).canonicalPlacement.layout
      (preparedContext (totalQubits n k)).quantumLayout
      (prepared_canonical_wires (totalQubits n k)) (Elementary.circuit n k)
  have retained : (allocationCode n k).size =
      1 + 1 + (MeasurementCells.allocate (model := model n) (resultContext n k) 2 n).size := rfl
  have allocationSize : (allocationCode n k).size = 2 * n + 3 := by
    rw [retained, MeasurementCells.allocate_size]
    omega
  have bounded := program_size_le n k
  simp only [code, beforeMeasurement, readoutCode, preparationCode, Circuit.circuit_seq_size,
    Circuit.circuit_prepareZero_size, Circuit.circuit_unitary_size, Circuit.circuit_classical_size,
    placed, allocationSize, Circuit.measurementSequence_size, readouts_length]
  omega

/-- The stored iteration body and full paid readout are allowed at every iteration count. -/
public def codeSizeLimit (n : Nat) : Nat := 32 * n + 47

/-- The bound applies to the complete native code, including zero-width and zero-iterate paths. -/
public lemma algorithm_codeSize_le (n k : Nat) :
    (algorithm n k).run.code.size ≤ codeSizeLimit n := by
  change (code n k).size ≤ codeSizeLimit n
  have bound := code_size_le n k
  unfold codeSizeLimit
  omega

end

end QuantumAlg.GroverSearch
