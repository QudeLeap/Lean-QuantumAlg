/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Feedback
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Completion
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Size
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Zero.Size
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialized.Bank
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Persistent
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Circuit
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Size
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Components.Gates.Hadamard.Layer.Size
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Independent static allowance for the actual stored-input Shor machine -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open Execution ClassicalRoutines

noncomputable section

private def querySize (width : Nat) : Nat :=
  QuantumFourierTransform.Native.inverseCodeSize (2 * width) + 4 * width + 10

private def observationSize (width : Nat) : Nat :=
  Sampler.Capacity.drawCodeSize width + querySize width + 8 * width + 9

private def attemptSize (width : Nat) : Nat :=
  observationSize width + CapacityRecovery.codeSize width + (9 * (2 * width + width) + 5) + 30

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma initialWord_size (width : Nat) :
    (DeclaredSource.initialLayer width (2 * width)).size = 4 * width + 2 := by
  let word := Gate.HadamardLayer.circuit (DeclaredSource.model width (2 * width)) (2 * width)
  have wordSize : word.size = 2 * (2 * width) + 1 :=
    Gate.HadamardLayer.circuit_size _ _
  have embedded : (DeclaredSource.initialLayer width (2 * width)).size = 1 + word.size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size width word
  rw [embedded, wordSize]
  omega

private lemma fourierWord_size_le (width : Nat) :
    (DeclaredSource.readoutLayer width (2 * width)).size ≤
      QuantumFourierTransform.Native.inverseCodeSize (2 * width) + 1 := by
  let word := QuantumFourierTransform.Native.inverseCircuit
    (DeclaredSource.model width (2 * width)) (2 * width)
  have bounded : word.size ≤ QuantumFourierTransform.Native.inverseCodeSize (2 * width) :=
    QuantumFourierTransform.Native.inverseCircuit_size_le _ _
  have embedded : (DeclaredSource.readoutLayer width (2 * width)).size = 1 + word.size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size width word
  rw [embedded]
  omega

private lemma query_prepare_size
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    (CapacityQuery.prepare wires).size = 4 * width + 4 := by
  let word := DeclaredSource.initialLayer width (2 * width)
  let placed := unitaryOfEqualWires (CapacityQuery.layout width) ctx.quantumLayout wires word
  have embedded : placed.size = 1 + word.size :=
    unitaryOfEqualWires_size (CapacityQuery.layout width) ctx.quantumLayout wires word
  have raw : word.size = 4 * width + 2 := initialWord_size width
  change 1 + placed.size = _
  rw [embedded, raw]
  omega

private lemma query_transform_size_le
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    (CapacityQuery.transform wires).size ≤
      QuantumFourierTransform.Native.inverseCodeSize (2 * width) + 3 := by
  let word := DeclaredSource.readoutLayer width (2 * width)
  let placed := unitaryOfEqualWires (CapacityQuery.layout width) ctx.quantumLayout wires word
  have embedded : placed.size = 1 + word.size :=
    unitaryOfEqualWires_size (CapacityQuery.layout width) ctx.quantumLayout wires word
  have raw : word.size ≤ _ := fourierWord_size_le width
  change 1 + placed.size ≤ _
  rw [embedded]
  omega

private lemma query_size_le (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord width)) :
    (CapacityQuery.code wires base).size ≤ querySize width := by
  have prepared := query_prepare_size wires
  have transformed := query_transform_size_le wires
  change 1 + (1 + (CapacityQuery.prepare wires).size + 1) +
    (CapacityQuery.transform wires).size ≤ _
  unfold querySize
  omega

private lemma observation_allocate_size (ctx : RuntimeCtx .quantum) (width : Nat) :
    (CapacityObservation.allocate ctx width).size = 4 * width + 3 := by
  rw [CapacityObservation.allocate, Circuit.circuit_seq_size, Circuit.circuit_retain_size,
    MeasurementCells.allocate_size]
  omega

private lemma observation_readouts_size
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    (CapacityObservation.readoutCode ctx width wires).size = 4 * width + 3 := by
  rw [CapacityObservation.readoutCode, Circuit.circuit_seq_size, Circuit.measurementSequence_size,
    CapacityObservation.readouts, List.length_ofFn]
  change 1 + (2 * (2 * width) + 1) + 1 = _
  omega

private lemma observation_size_le (wires : (CapacityQuery.layout width).wires =
      ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width)) :
    (CapacityObservation.code ctx width wires modulus sample parameter).size ≤
      observationSize width := by
  have sampled := Sampler.Capacity.draw_size (model := CapacityQuery.model width)
    modulus sample parameter
  have queried : (CapacityObservation.queryCode ctx width wires
      (.storage parameter.toCStorageRef)).size ≤ querySize width :=
    query_size_le (CapacityObservation.post_layout_wires ctx width wires)
      (.first (CapacityObservation.liftInput ctx width (.storage parameter.toCStorageRef)))
  change 1 + (Sampler.Capacity.draw (model := CapacityQuery.model width)
    modulus sample parameter).size + (1 + (CapacityObservation.allocate ctx width).size +
      (1 + (CapacityObservation.queryCode ctx width wires (.storage parameter.toCStorageRef)).size +
        (CapacityObservation.readoutCode ctx width wires).size)) ≤ _
  rw [sampled, observation_allocate_size, observation_readouts_size]
  unfold observationSize
  omega

private lemma recover_size (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width))
    (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    (CapacityRound.recover modulus parameter phase output).size =
      14 + (CapacityRecovery.codeSize width - 3) := by
  refine ClassicalWorkspace.withCells_size (model := CapacityQuery.model width) ctx
    (CapacityRound.fields width) (fun {_} cells distinct transport separated =>
      CapacityRound.recoverBody modulus parameter phase output cells distinct transport separated)
    (CapacityRecovery.codeSize width - 3) ?_
  intro inner cells distinct transport separated
  exact CapacityRecovery.code_size (model := CapacityQuery.model width) _

private lemma feedback_size (refs : CapacityRound.FeedbackRefs ctx width) :
    (CapacityRound.feedback refs).size = 9 := by
  unfold CapacityRound.feedback FirstAccepted.Direct.Optional.into
  simp only [Circuit.circuit_seq_size, FirstAccepted.Direct.into,
    FirstAccepted.Direct.pendingArm, Circuit.circuit_ifBit_size]
  rfl

private lemma attempt_size_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    (CapacityLoop.attempt modulus refs wires).size ≤ attemptSize width := by
  unfold CapacityLoop.attempt CapacityLoop.paidAttempt CapacityRound.attempt CapacityRound.complete
    CapacityRound.code
  simp only [Circuit.circuit_seq_size, Circuit.circuit_retain_size, recover_size, feedback_size]
  have quantumCount := congrArg List.length (CapacityObservation.post_layout_wires
    (CapacityLoop.parameterized ctx width) width (CapacityLoop.sampleWires wires))
  simp only [QuantumLayout.wires_length] at quantumCount
  have reset := ZReset.BankParallel.run_size_le (oracles := DeclaredSource.model width (2 * width))
    (operations := BitWord.model) (services := .empty)
    (CapacityRound.reset_qubits (CapacityLoop.sampleWires wires))
  change (CapacityRound.reset (CapacityLoop.sampleWires wires)).size ≤ _ at reset
  rw [← quantumCount] at reset
  have observed := observation_size_le (CapacityLoop.sampleWires wires)
    (CapacityLoop.liftSampleRead modulus width) (CapacityLoop.sampleCell ctx width)
    (CapacityLoop.parameterCell ctx width)
  unfold attemptSize
  omega

private lemma loop_size_le (count : Nat) :
    ∀ {ctx : RuntimeCtx .quantum} (modulus : CInputRef ctx (.unsignedWord (width + 1)))
      (refs : CapacityRound.FeedbackRefs ctx width)
      (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires),
      (CapacityLoop.body count modulus refs wires).size ≤ 1 + count * (attemptSize width + 1) := by
  induction count with
  | zero =>
      intro ctx modulus refs wires
      change 1 ≤ 1 + 0 * (attemptSize width + 1)
      rw [Nat.zero_mul, Nat.add_zero]
  | succ count ih =>
      intro ctx modulus refs wires
      have first := attempt_size_le modulus refs wires
      have rest := ih (CapacityLoop.nextInput modulus width)
        (CapacityLoop.nextFeedback refs) (CapacityLoop.nextWires wires)
      change 1 + (CapacityLoop.attempt modulus refs wires).size +
        (CapacityLoop.body count (CapacityLoop.nextInput modulus width)
          (CapacityLoop.nextFeedback refs) (CapacityLoop.nextWires wires)).size ≤ _
      calc
        _ ≤ 1 + attemptSize width + (1 + count * (attemptSize width + 1)) :=
          Nat.add_le_add (Nat.add_le_add_left first 1) rest
        _ = _ := by ring

private lemma ready_size (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat) : (ready base noQuantum width).size = 13 := by
  have bound (n k : Nat) (same : modulusBits n = k) :
      (readyAt base noQuantum n k same).size = 13 := by
    subst k
    rfl
  exact bound _ _ (CapacityZero.geometry_width width)

/-- Fixed public width and count bound the actual execution before any stored input is read. -/
public def codeSizeLimit (width count : Nat) : Nat := 17 + count * (attemptSize width + 1)

/-- The same ordinary count, zero path and paid round chain fit the static allowance. -/
lemma runAtCount_codeSize_le (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat) (positive : 0 < width) (modulus : CInputRef base (.unsignedWord (width + 1)))
    (count : Nat) :
    (runAtCount base noQuantum width positive modulus count).code.size ≤
      codeSizeLimit width count := by
  cases count with
  | zero =>
      change (CapacityZero.run base noQuantum width positive).code.size ≤ _
      rw [CapacityZero.run_codeSize, codeSizeLimit, Nat.zero_mul, Nat.add_zero]
  | succ count =>
      have tail := loop_size_le (count + 1) (liftInput base noQuantum width modulus)
        (refs base noQuantum width) (bankWires base noQuantum width)
      simp only [runAtCount, Circuit.circuit_seq_size, ready_size, CapacityLoop.code,
        codeSizeLimit]
      have packed :
          (CapacityLoop.pack (count + 1) (refs base noQuantum width)).size = 1 := rfl
      rw [packed]
      omega

/-- The actual real-target endpoint uses its calibrated public count in the bound. -/
lemma run_codeSize_le (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat) (positive : 0 < width) (modulus : CInputRef base (.unsignedWord (width + 1)))
    (target : Real) : (run base noQuantum width positive modulus target).code.size ≤
      codeSizeLimit width (CapacityCalibration.shorCount width target) :=
  runAtCount_codeSize_le base noQuantum width positive modulus _

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
