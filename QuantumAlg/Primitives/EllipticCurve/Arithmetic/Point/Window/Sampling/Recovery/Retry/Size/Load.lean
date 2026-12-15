/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Size.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Size
import all QuantumAlg.Components.Gates.ClassicalMask.Paid.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Every retry charges the new sampled point, the bank reset and both copied coordinates -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Sampling.Recovery

private lemma stored_coordinates_static_size {ctx : RuntimeCtx .quantum} {w : Nat}
    (bank : OwnedBank ctx) (physical : QubitLayout (Arithmetic.Point.Window.encoding w).width)
    (positions : Fin (w + w) ↪ Fin bank.count)
    (placement : ∀ index,
      physical.toQuantum.wire ((Arithmetic.Point.Window.Initialization.word w).bit index).wire =
        bank.layout.wire (positions index))
    (x y : CInputRef ctx (.unsignedWord w)) (services : ClassicalOracleModel) :
    (Arithmetic.Point.Window.Initialization.Stored.code bank physical positions placement x y
      services).size =
      6 + 9 * (w + w) := by
  unfold Arithmetic.Point.Window.Initialization.Stored.code Gate.ClassicalMask.WordPair.code
  rw [Gate.ClassicalMask.paidCode_size]
  omega

private lemma restart_static_components {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} (draw reset load : Circuit model ctx ctx)
    (drawBound resetBound loadBound : Nat)
    (drawSize : draw.size ≤ drawBound) (resetSize : reset.size ≤ resetBound)
    (loadSize : load.size ≤ loadBound) :
    (draw.seq (reset.seq load)).size ≤ 2 + drawBound + resetBound + loadBound := by
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size]
  omega

private def reloadStaticEnvelope (width scalarWidth systems : Nat) : Nat :=
  2 + (1208 * scalarWidth + 36) + (2 + 8 * systems) + (6 + 9 * (width + width))

private lemma restart_static_size {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    (bank : OwnedBank ctx) (physical : QubitLayout (Arithmetic.Point.Window.encoding w).width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (positions : Fin (w + w) ↪ Fin bank.count)
    (placement : ∀ index,
      physical.toQuantum.wire ((Arithmetic.Point.Window.Initialization.word w).bit index).wire =
        bank.layout.wire (positions index))
    (input : CInputRef ctx (Input.shape w scalarWidth))
    (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (scratch : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) :
    (restartSameBank bank physical same positions placement input raw scratch services).size ≤
      reloadStaticEnvelope w scalarWidth ctx.systemCount := by
  unfold restartSameBank reloadStaticEnvelope
  apply restart_static_components
  · exact (@OffsetPoint.Runtime.into_size (StoredWordInput.model services) _ ctx w scalarWidth
      input raw).le
  · exact full_bank_static_size_le physical same scratch services
  · exact (stored_coordinates_static_size bank physical positions placement _ _ services).le

private lemma retry_load_static_size (base : RuntimeCtx .quantum) (w scalarWidth : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w scalarWidth)) :
    (retryLoad base w scalarWidth empty services input).size ≤
      reloadStaticEnvelope w scalarWidth (RetryContext base w scalarWidth empty).systemCount := by
  unfold retryLoad
  apply restart_static_size

private lemma retry_system_count (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) :
    (RetryContext base capacity scalarWidth empty).systemCount =
      (Window.encoding capacity).width := by
  have count := congrArg List.length (retryPhysicalWires base capacity scalarWidth empty)
  simpa only [Factory.Prepared.layout, QuantumLayout.wires_length] using count.symm

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
