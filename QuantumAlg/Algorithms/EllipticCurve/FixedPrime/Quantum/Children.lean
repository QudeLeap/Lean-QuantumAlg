/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Hadamard
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources.Empty
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control.Resources.Precise
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program.Unseed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Digit
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Initial.ResidentSeed.Program
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Seed

/-! # Exact fixed costs of the actual scoped chain's seed, control and reflection words -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open Execution EncodedBit EncodedBit.WindowLookup
open Arithmetic.Point.Window.Query.Sparse
open Arithmetic.Point.Window.Query.Sparse.Source
open Arithmetic.Point.Call.Control.PreciseResources (enableCount transferTime)
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

noncomputable section

private abbrev NativeModel := ExecutionModel.quantum AlgorithmGate.model .empty

private abbrev pureGateCount {count : Nat} {layout : QuantumLayout count}
    (focus : AlgorithmGate.Coordinate)
    (program : UnitaryCircuit AlgorithmGate.model .empty layout) : Nat :=
  ResourcePool.count (model := NativeModel) (.gate focus) program.eventCost

private def singleGateLimit (amount : Nat) : AlgorithmGate.Coordinate → Nat
  | .toffoli | .cnot => 0
  | .singleQubit => amount

private def normalGateLimit (w : Nat) : AlgorithmGate.Coordinate → Nat
  | .toffoli => Word.OneDirtyLayout.gateCount (w + 1)
  | .cnot => 1
  | .singleQubit => 2 * w

private def normalTimeLimit (w : Nat) : Nat :=
  2 * w + Word.OneDirtyLayout.gateCount (w + 1) + 1

variable {params : Arithmetic.Sparse.Parameters} {w : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Arithmetic.Point.Call.Sparse.Parameters params w ctx)

/-- The placed sparse seed pays at most four actual single-qubit gates. -/
private lemma seed_program_gate_le (focus : AlgorithmGate.Coordinate) :
    pureGateCount focus (Seed.program physical) ≤ singleGateLimit 4 focus := by
  unfold pureGateCount Seed.program
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost,
    Arithmetic.Point.Window.suffixProgram_eventTrace,
    Arithmetic.Point.Inversion.Normal.Readout.seedProgram_eventTrace,
    ControlledResidentSeed.program_eventTrace, ResidentSeed.program_eventTrace,
    ResourcePool.ofList_replicate, ResourcePool.count_scale, ResourcePool.count_singleton]
  cases focus with
  | toffoli => simp [singleGateLimit]
  | cnot => simp [singleGateLimit]
  | singleQubit =>
      have count := ResidentSeed.seed_count_le
        (ControlledResidentSeed.tail (Arithmetic.Sparse.modulus params))
      simpa [singleGateLimit] using count

private lemma seed_native_gate_le (focus : AlgorithmGate.Coordinate) :
    pureGateCount focus (Seed.native physical) ≤ singleGateLimit 4 focus := by
  unfold pureGateCount Seed.native
  rw [unitaryOfEqualWires_cost]
  exact seed_program_gate_le physical focus

private lemma seed_native_time_le :
    (Seed.native physical).evaluatedEventDepth Resource.Event.quantumDuration ≤ 1 := by
  unfold Seed.native UnitaryCircuit.evaluatedEventDepth
  rw [unitaryOfEqualWires_depth, ← UnitaryCircuit.evaluatedEventDepth]
  exact Seed.program_quantumTime physical

private lemma hadamard_word_count {Data : Type} {layout : BinaryLabelEncoding Data}
    {count : Nat} (target : EncodedBit.Word layout count)
    (distinct : Function.Injective fun index => (target.bit index).wire)
    (focus : AlgorithmGate.Coordinate) :
    pureGateCount focus (wordHadamardProgram (QubitLayout.canonical layout.width) .empty target
      distinct) = singleGateLimit count focus := by
  unfold pureGateCount
  rw [wordHadamardProgram_eventCost, ResourcePool.count_nsmul, ResourcePool.count_singleton]
  cases focus <;> simp [singleGateLimit]

private lemma digit_hadamard_gate (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (focus : AlgorithmGate.Coordinate) :
    pureGateCount focus (Sequence.digitH (capacity := w) physical.sameWires stream width
      bounded) = singleGateLimit (width + 1) focus := by
  let shape := Arithmetic.Point.Window.Enable.layout w stream width bounded
  let layout := (QubitLayout.canonical (Arithmetic.Point.Window.encoding w).width).toQuantum
  let program := wordHadamardProgram
    (QubitLayout.canonical (Arithmetic.Point.Window.encoding w).width) .empty
    shape.source shape.source_injective
  have placed := unitaryOfEqualWires_cost layout ctx.quantumLayout physical.sameWires
    program .empty .empty
  exact (congrArg (ResourcePool.count (model := NativeModel) (.gate focus)) placed).trans
    (hadamard_word_count shape.source shape.source_injective focus)

private lemma digit_hadamard_time (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    (Sequence.digitH (capacity := w) physical.sameWires stream width
      bounded).evaluatedEventDepth Resource.Event.quantumDuration = 1 := by
  unfold Sequence.digitH UnitaryCircuit.evaluatedEventDepth
  rw [unitaryOfEqualWires_depth, ← UnitaryCircuit.evaluatedEventDepth,
    wordHadamardProgram_quantumTime]
  simp

private lemma unseed_gate_le {high low : Nat} {bounded : high + low ≤ 15}
    (data : WindowProgramData params w high low ctx bounded)
    (focus : AlgorithmGate.Coordinate) :
    pureGateCount focus data.unseedPointProgram ≤ singleGateLimit 4 focus := by
  unfold pureGateCount WindowProgramData.unseedPointProgram
  rw [AlgorithmGate.algorithmGate_emptyAdjoints_eventCost]
  exact seed_program_gate_le data.physical focus

private lemma unseed_time_le {high low : Nat} {bounded : high + low ≤ 15}
    (data : WindowProgramData params w high low ctx bounded) :
    data.unseedPointProgram.evaluatedEventDepth Resource.Event.quantumDuration ≤ 1 := by
  unfold WindowProgramData.unseedPointProgram
  rw [AlgorithmGate.algorithmGate_emptyAdjoints_quantumTime]
  exact Seed.program_quantumTime data.physical

private lemma enable_gate (w : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (focus : AlgorithmGate.Coordinate) :
    pureGateCount focus (Arithmetic.Point.Window.Enable.program w stream width bounded) =
      enableCount focus width :=
  Arithmetic.Point.Call.Control.PreciseResources.enable_program_count w stream width bounded
    focus

private lemma clear_enable_gate (w : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (focus : AlgorithmGate.Coordinate) :
    pureGateCount focus (Arithmetic.Point.Window.Enable.inverseProgram w stream width bounded) =
      enableCount focus width :=
  (Arithmetic.Point.Window.Enable.inverseProgram_count w stream width bounded
    (.gate focus)).trans (enable_gate w stream width bounded focus)

private lemma enable_time (w : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    (Arithmetic.Point.Window.Enable.program w stream width bounded).evaluatedEventDepth
      Resource.Event.quantumDuration = transferTime .normal width :=
  Arithmetic.Point.Window.Enable.program_quantumTime w stream width bounded

private lemma clear_enable_time (w : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    (Arithmetic.Point.Window.Enable.inverseProgram w stream width bounded).evaluatedEventDepth
      Resource.Event.quantumDuration = transferTime .normal width :=
  Arithmetic.Point.Window.Enable.inverseProgram_quantumTime w stream width bounded

private lemma normal_gate (positive : 1 ≤ w) (focus : AlgorithmGate.Coordinate) :
    pureGateCount focus (Arithmetic.Point.Chain.Normal.program w) =
      normalGateLimit w focus := by
  have count := Arithmetic.Point.Chain.Normal.program_native_counts w positive
  cases focus with
  | toffoli => exact count.1
  | cnot => exact count.2.1
  | singleQubit => exact count.2.2

private lemma clear_normal_gate (positive : 1 ≤ w) (focus : AlgorithmGate.Coordinate) :
    pureGateCount focus (Arithmetic.Point.Chain.Normal.inverseProgram w) =
      normalGateLimit w focus :=
  (Arithmetic.Point.Chain.Normal.inverseProgram_count w (.gate focus)).trans
    (normal_gate positive focus)

private lemma normal_time (w : Nat) :
    (Arithmetic.Point.Chain.Normal.program w).evaluatedEventDepth Resource.Event.quantumDuration =
      normalTimeLimit w :=
  Arithmetic.Point.Chain.Normal.program_quantumTime w


private lemma clear_normal_time (w : Nat) :
    (Arithmetic.Point.Chain.Normal.inverseProgram w).evaluatedEventDepth
      Resource.Event.quantumDuration = normalTimeLimit w :=
  Arithmetic.Point.Chain.Normal.inverseProgram_quantumTime w

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
