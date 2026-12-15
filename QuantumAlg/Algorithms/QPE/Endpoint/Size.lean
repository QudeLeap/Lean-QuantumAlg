/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.QPE.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
public import QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Algorithms.QPE.Endpoint.Execution
import QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Algorithms.QPE.Execution
import all QuantumAlg.Algorithms.QPE.Context
import all QuantumAlg.Algorithms.QPE.Storage
import all QuantumAlg.Algorithms.QPE.Circuit
import all QuantumAlg.Algorithms.QPE.Query.Ladder
import all QuantumAlg.Algorithms.QPE.Readout
import all QuantumAlg.Components.Gates.Hadamard.Layer.Size
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.QFT.Source.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Complete stored syntax for the actual QPE execution -/

namespace QuantumAlg.QuantumPhaseEstimation

open Execution UnitaryCircuit
open scoped BigOperators

noncomputable section

private lemma queryLadder_size (t n : Nat) :
    (Native.queryLadder AlgorithmGate.model t n).size = 2 * t + 2 := by
  have step (index : Fin t) : (Native.powerStage AlgorithmGate.model n index).size = 2 := rfl
  have repeated : (∑ _ : Fin t, (2 : Nat)) = 2 * t := by simp [Nat.mul_comm]
  simp only [Native.queryLadder, unitaryCircuit_indexedProduct_size,
    unitaryCircuit_identity_size, step, repeated]
  omega

private lemma native_size_le (n t : Nat) :
    (Native.circuit t n).size ≤
      4 * t + 7 + 22 * (t * t + 4 * t + 2 * (t / 2) + 4) := by
  have fourier : (qpeReadoutCircuit (UnitarySource.model n true) t).size ≤
      22 * (t * t + 4 * t + 2 * (t / 2) + 4) := by
    simpa only [qpeReadoutCircuit, QuantumFourierTransform.Native.inverseCodeSize,
      QuantumFourierTransform.Source.codeSize] using
      QuantumFourierTransform.Native.inverseCircuit_size_le (UnitarySource.model n true) t
  have hadamard := Gate.HadamardLayer.circuit_size (UnitarySource.model n true) t
  simp only [Native.circuit, Native.initialLayer, Native.readoutLayer, unitaryCircuit_seq_size,
    unitaryCircuit_onBinaryPrefix_size, queryLadder_size]
  omega

/-- Each repeated source stage stores one query body, while both complete readout trees count. -/
lemma code_size_le (n t : Nat) :
    (code n t).size ≤ 8 * t + 19 + 22 * (t * t + 4 * t + 2 * (t / 2) + 4) := by
  have placed : (nativeProgram n t).size = 1 + (Native.circuit t n).size :=
    unitaryOfEqualWires_size (runtimeLayout t n) (preparedContext t n).quantumLayout
      (runtime_wires t n) (Native.circuit t n)
  have retained : (allocationCode n t).size =
      1 + 1 + (MeasurementCells.allocate (model := model n) (resultContext t n) 2 t).size := rfl
  have allocationSize : (allocationCode n t).size = 2 * t + 3 := by
    rw [retained, MeasurementCells.allocate_size]
    omega
  simp only [code, beforeMeasurement, readoutCode, preparationCode, Circuit.circuit_seq_size,
    Circuit.circuit_prepareZero_size, Circuit.circuit_unitary_size, Circuit.circuit_classical_size,
    placed, allocationSize, Circuit.measurementSequence_size, readouts_length]
  have native := native_size_le n t
  omega

/-- A width-only budget counts the stored query stages, full inverse QFT, and paid readout. -/
@[expose] public def codeSizeLimit (t : Nat) : Nat :=
  QuantumFourierTransform.Native.inverseCodeSize t + 8 * t + 19

/-- The actual program satisfies this bound also at zero phase width. -/
public lemma algorithm_codeSize_le (n t : Nat) :
    (algorithm n t).run.code.size ≤ codeSizeLimit t := by
  change (code n t).size ≤ codeSizeLimit t
  have bound := code_size_le n t
  unfold codeSizeLimit QuantumFourierTransform.Native.inverseCodeSize
    QuantumFourierTransform.Source.codeSize
  omega

end

end QuantumAlg.QuantumPhaseEstimation
