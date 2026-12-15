/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Simon.FixedSample.Native
import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Reset.Resources
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-!
# Independent static size of the retained Simon sampler

The supplied unitary has its own explicit size allowance. All fixed slots,
measurements, paid row packs and complete reset trees are charged separately.
The bound contains no projection of the supplied implementation's syntax.
-/

namespace QuantumAlg.SimonsProblem.FixedSample.Native

open Execution

noncomputable section

/-- Dimension and repetition bound for the actual sampler, given a separate word allowance. -/
public def samplingCodeSize (n count samplerSize : Nat) : Nat :=
  count * (samplerSize + 18 * n + 21) + 2 * n + 7

variable {oracles : OracleModel}

private lemma slots_size (base : RuntimeCtx .quantum) (n count : Nat) :
    (allocateSlots (oracles := oracles) base n count).size = 2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [allocateSlots, Circuit.circuit_seq_size, Circuit.circuit_retain_size, ih]
      omega

private lemma cells_size (base : RuntimeCtx .quantum) (count : Nat) :
    (MeasurementCells.allocate (model := nativeModel oracles) base 2 count).size =
      2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [MeasurementCells.allocate, Circuit.circuit_seq_size, Circuit.circuit_retain_size, ih]
      omega

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (n : Nat)

/-- Every real allocation contributes, including each finite readout cell and the quantum bank. -/
lemma allocate_size (count : Nat) :
    (allocate (oracles := oracles) base noQuantum n count).size = 2 * count + 2 * n + 5 := by
  rw [allocate, Circuit.circuit_seq_size, slots_size]
  change 1 + (2 * count + 1) + (1 + 1 +
    (MeasurementCells.allocate (model := nativeModel oracles)
      (bankContext base noQuantum n count) 2 n).size) = _
  rw [cells_size]
  omega

/-- The placed supplied word is followed by actual measurements and the paid row pack. -/
lemma sample_size (count : Nat) (sampling : SamplingCircuit n) (index : Fin count) :
    (sample base noQuantum n count sampling index).size = sampling.circuit.size + 2 * n + 6 := by
  have measured : (Circuit.measurementSequence (allowAllocation := true)
      (gates := AlgorithmGate.model) (oracles := sourceModel n)
      (operations := BitWord.model) (classicalOracles := .empty)
      (readouts base noQuantum n count)).size = 2 * n + 1 := by
    simpa only [readouts, List.length_ofFn] using
      ReusedReset.measurements_size (allowAllocation := true) (oracles := sourceModel n)
        (readouts base noQuantum n count)
  simp only [sample, Circuit.circuit_seq_size, Circuit.circuit_unitary_size, member,
    unitaryOfEqualWires_size, measured]
  change 1 + (1 + (1 + sampling.circuit.size)) + (1 + (2 * n + 1) + 1) = _
  omega

/-- A reused attempt includes both actual reset batches and the joining sequence. -/
lemma reusedSample_size (count : Nat) (sampling : SamplingCircuit n) (index : Fin count) :
    (reusedSample base noQuantum n count sampling index).size =
      sampling.circuit.size + 18 * n + 18 := by
  simp only [reusedSample, Circuit.circuit_seq_size, reset, ReusedReset.code_size, sample_size]
  omega

/-- Every stored sample body fits the independent supplied-word and reset allowances. -/
lemma sampleBatch_size_le (sampling : SamplingCircuit n) (samplerSize : Nat)
    (bounded : sampling.circuit.size ≤ samplerSize) (count : Nat) :
    (sampleBatch base noQuantum n sampling count).size ≤
      1 + count * (samplerSize + 18 * n + 19) := by
  cases count with
  | zero => simp only [sampleBatch, Circuit.circuit_id_size, Nat.zero_mul, Nat.add_zero, le_refl]
  | succ count =>
      have traversal := Circuit.forRange_size_le count (samplerSize + 18 * n + 18)
        (fun index => reusedSample base noQuantum n (count + 1) sampling index.succ)
        (fun index => by
          rw [reusedSample_size]
          omega)
      simp only [sampleBatch, Circuit.circuit_seq_size, sample_size]
      nlinarith only [bounded, traversal]

/-- The full sampler retains all actual allocation, reset, pack and measurement syntax. -/
lemma code_size_le (sampling : SamplingCircuit n) (samplerSize : Nat)
    (bounded : sampling.circuit.size ≤ samplerSize) (count : Nat) :
    (code base noQuantum n count sampling).size ≤ samplingCodeSize n count samplerSize := by
  have sampled := sampleBatch_size_le base noQuantum n sampling samplerSize bounded count
  simp only [code, Circuit.circuit_seq_size, allocate_size]
  unfold samplingCodeSize
  nlinarith only [sampled]

end

end QuantumAlg.SimonsProblem.FixedSample.Native
