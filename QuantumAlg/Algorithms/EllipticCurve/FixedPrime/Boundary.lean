/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Corrections
import all QuantumAlg.Components.QuditShift.Reset.Circuit.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation

/-! # Wire placement and the same-cell reset of the retained bank -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Boundary

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Sampling Sampling.Recovery QuantumFourierTransform.Semiclassical.Window

/-- Verification and retained results leave the original physical bank unchanged. -/
lemma retry_systemCount (base : RuntimeCtx .quantum) (w s : Nat)
    (empty : base.quantumWires = []) :
    (RetryContext base w s empty).systemCount = (encoding w).width := by
  have size := congrArg List.length (retryPhysicalWires base w s empty)
  simpa only [QuantumLayout.wires_length] using size.symm

def retry_load_positions {ctx : RuntimeCtx .quantum} {capacity : Nat}
    (bank : OwnedBank ctx)
    (physical : QubitLayout (encoding capacity).width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires) :
    Fin (capacity + capacity) ↪ Fin bank.count :=
  let word := Initialization.word capacity
  let correspondence := positionsOfEqualWires physical.toQuantum bank.layout sameBank
  let distinct := Initialization.word_distinct capacity
  ⟨fun index => correspondence (word.bit index).wire, correspondence.injective.comp distinct⟩

lemma retry_load_placement {ctx : RuntimeCtx .quantum} {capacity : Nat}
    (bank : OwnedBank ctx)
    (physical : QubitLayout (encoding capacity).width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires) (index : Fin (capacity + capacity)) :
    let word := Initialization.word capacity
    physical.toQuantum.wire (word.bit index).wire =
      bank.layout.wire (retry_load_positions bank physical sameBank index) :=
  let word := Initialization.word capacity
  (wireAtCorrespondingPosition physical.toQuantum bank.layout sameBank
    (word.bit index).wire).symm

lemma reset_window_pool_le {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (output : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) (path : (actualWindowResetCode ports output services).Path) :
    (actualWindowResetCode ports output services).resourcePool path ≤
      ResourcePool.scale active (oneScopedResetPool services) := by
  let bitCode := fun bit : Fin active => resetWire (ports.wires bit) (ports.qubits bit)
    output services
  let reset := Circuit.forRange active bitCode
  have embedded := Circuit.resourcePool_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) reset path
  exact embedded.trans_le (Circuit.forRange_pool_le active bitCode (oneScopedResetPool services)
    (fun bit selected => reset_wire_pool_le (ports.wires bit) (ports.qubits bit)
      output services selected) path)

lemma pack_checked_trace {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat}
    (services : ClassicalOracleModel) (ports : VerificationPorts ctx width scalarWidth)
    (path : (packCheckedOutput services ports).Path) :
    ∃ coordinate : (StoredWordInput.model services).ClassicalCoordinate,
      (packCheckedOutput services ports).eventTrace path = [.classicalOperation coordinate] := by
  unfold packCheckedOutput at path ⊢
  dsimp only [retainRetryOutput, Circuit.eventTrace, List.nil_append]
  rw [BitWord.bitWord_instruction_eventTrace]
  exact ⟨_, rfl⟩

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Boundary
