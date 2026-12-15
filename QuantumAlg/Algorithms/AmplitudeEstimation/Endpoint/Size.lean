/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.AmplitudeEstimation.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
public import QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Algorithms.AmplitudeEstimation.Endpoint.Execution
import all QuantumAlg.Algorithms.AmplitudeEstimation.Context
import all QuantumAlg.Algorithms.AmplitudeEstimation.Execution
import all QuantumAlg.Algorithms.AmplitudeEstimation.Storage
import all QuantumAlg.Algorithms.AmplitudeEstimation.Basic
import all QuantumAlg.Algorithms.AmplitudeEstimation.Elementary.Layout
import all QuantumAlg.Algorithms.AmplitudeEstimation.Elementary.Construction
import all QuantumAlg.Algorithms.AmplitudeEstimation.Elementary.Reflection
import all QuantumAlg.Algorithms.AmplitudeEstimation.Elementary.Queries
import all QuantumAlg.Algorithms.QPE.Readout
import all QuantumAlg.Components.Oracle.ZeroReflection.Size
import all QuantumAlg.Components.Gates.Hadamard.Layer.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Measurement.Size

/-! # Width-only static allowance for the complete native amplitude estimation -/

namespace QuantumAlg.AmplitudeEstimation

open Execution UnitaryCircuit
open scoped BigOperators

noncomputable section

private lemma cast_size (queries : OracleModel) {left right : Nat} (same : left = right)
    (body : UnitaryCircuit AlgorithmGate.model queries
      (QuantumSignature.qubits left).canonicalPlacement.layout) :
    (Elementary.castCircuit queries same body).size = body.size := by
  cases same
  rfl

private lemma reflection_size_le (queries : OracleModel) {t : Nat} (n : Nat) (stage : Fin t) :
    (Elementary.reflection queries n stage).size ≤ ZeroReflection.reflectionCodeSize n := by
  match n with
  | 0 =>
      exact ZeroReflection.smallPhase_size_le queries (Elementary.phaseWidth t 0) 0
        (Elementary.physical (Elementary.totalQubits t 0)) (by omega)
        (Elementary.controlWire 0 stage)
  | 1 =>
      exact ZeroReflection.smallPhase_size_le queries (Elementary.phaseWidth t 1) 1
        (Elementary.physical (Elementary.totalQubits t 1)) (by omega)
        (Elementary.controlWire 1 stage)
  | 2 =>
      exact ZeroReflection.smallPhase_size_le queries (Elementary.phaseWidth t 2) 2
        (Elementary.physical (Elementary.totalQubits t 2)) (by omega)
        (Elementary.controlWire 2 stage)
  | extra + 3 =>
      exact ZeroReflection.phaseWorkspace_size_le queries
        (Elementary.phaseWidth t (extra + 3)) (extra + 2)
        (Elementary.physical (Elementary.totalQubits t (extra + 3)))
        (Elementary.controlWire (extra + 3) stage)
        (Elementary.workWire (extra + 3) stage (by omega))
        (Elementary.controlWire_ne_workWire (extra + 3) stage (by omega))

private lemma ladder_size_le (n t : Nat) :
    (Elementary.ladder n t).size ≤ 2 + t * (20 * n + 28) := by
  rw [Elementary.ladder, unitaryCircuit_indexedProduct_size, unitaryCircuit_identity_size]
  have stage_le (stage : Fin t) : (Elementary.powerStage n stage).size ≤ 20 * n + 28 := by
    rw [Elementary.powerStage, unitaryCircuit_iterate_size, Elementary.step,
      unitaryCircuit_seq_size, unitaryCircuit_seq_size, unitaryCircuit_seq_size]
    have good : (Elementary.controlledGoodReflection n stage).size = 1 := rfl
    have inverse : (Elementary.inversePreparation n t).size = 1 := rfl
    have prepare : (Elementary.preparation n t).size = 1 := rfl
    have reflection := reflection_size_le (Elementary.oracles n) n stage
    unfold ZeroReflection.reflectionCodeSize at reflection
    omega
  have bounded := Finset.sum_le_sum (fun index (_ : index ∈ Finset.univ) => stage_le index)
  have stages : (∑ index : Fin t, (Elementary.powerStage n index).size) ≤ t * (20 * n + 28) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      using bounded
  omega

private lemma elementary_size_le (n t : Nat) :
    (Elementary.program n t).size ≤
      QuantumFourierTransform.Native.inverseCodeSize t + 2 * t + 9 + t * (20 * n + 28) := by
  rw [Elementary.program, unitaryCircuit_seq_size, unitaryCircuit_seq_size,
    unitaryCircuit_seq_size, Elementary.phaseHadamards, Elementary.phaseReadout, cast_size,
    cast_size, unitaryCircuit_onBinaryPrefix_size, unitaryCircuit_onBinaryPrefix_size]
  have initial := Gate.HadamardLayer.circuit_size (Elementary.oracles n) t
  have readout := QuantumFourierTransform.Native.inverseCircuit_size_le (Elementary.oracles n) t
  change (qpeReadoutCircuit (Elementary.oracles n) t).size ≤ _ at readout
  have first : (Elementary.preparation n t).size = 1 := rfl
  have ladder := ladder_size_le n t
  omega

/-- The actual queried ladder and readout have one allowance determined by the two public widths. -/
public def codeSizeLimit (n t : Nat) : Nat :=
  QuantumFourierTransform.Native.inverseCodeSize t + 6 * t + 21 + t * (20 * n + 28)

/-- All source queries, reflection work and the actual paid Z readout are in the stored code. -/
public lemma algorithm_codeSize_le (n : Nat) (eps η : Real) :
    (algorithm n eps η).run.code.size ≤ codeSizeLimit n (selectedPhaseQubits eps η) := by
  let t := selectedPhaseQubits eps η
  have word : (nativeProgram n t).size ≤
      1 + (QuantumFourierTransform.Native.inverseCodeSize t + 2 * t + 9 +
        t * (20 * n + 28)) := by
    unfold nativeProgram runtimeProgram
    rw [Execution.unitaryOfEqualWires_size, cast_size]
    exact Nat.add_le_add_left (elementary_size_le n t) 1
  have allocated := MeasurementCells.allocate_size (model := model n) (resultContext t n) 2 t
  change (code n t).size ≤ codeSizeLimit n t
  simp only [code, beforeMeasurement, readoutCode, allocationCode, preparationCode,
    Circuit.circuit_seq_size, Circuit.circuit_prepareZero_size, Circuit.circuit_unitary_size,
    Circuit.circuit_retain_size, Circuit.measurementSequence_size, readouts, List.length_ofFn,
    Circuit.circuit_classical_size, codeSizeLimit]
  omega

end

end QuantumAlg.AmplitudeEstimation
