/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Word
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport

/-! # The same Fourier ports through actual classical allocation frames -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

namespace Query.Sparse.Source

/-- Move only existing physical positions and the same writable result references. -/
private def actualWindowPortsTransport {outer inner : RuntimeCtx .quantum}
    {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports outer totalBits active)
    (transport : Transport outer inner)
    (same : outer.quantumLayout.wires = inner.quantumLayout.wires) :
    QuantumFourierTransform.Semiclassical.Window.Ports inner totalBits active where
  stream := ports.stream
  start := ports.start
  within := ports.within
  wires := ports.wires.trans
    (positionsOfEqualWires outer.quantumLayout inner.quantumLayout same).toEmbedding
  qubits index :=
    (congrArg QuantumWire.dimension
      (wireAtCorrespondingPosition outer.quantumLayout inner.quantumLayout same
        (ports.wires index))).trans (ports.qubits index)
  results := fun index => transport.liftWrite (ports.results index)
  results_injective := by
    intro left right equal
    apply ports.results_injective
    exact (transport.liftWrite_key (ports.results left)).symm.trans
      (equal.trans (transport.liftWrite_key (ports.results right)))

/-- Each original result cell retains its actual physical storage key. -/
private lemma actual_window_ports_result_key {outer inner : RuntimeCtx .quantum}
    {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports outer totalBits active)
    (transport : Transport outer inner)
    (same : outer.quantumLayout.wires = inner.quantumLayout.wires)
    (index : QuantumFourierTransform.Semiclassical.Window.BitPosition totalBits) :
    ((actualWindowPortsTransport ports transport same).results index).key =
      (ports.results index).key :=
  transport.liftWrite_key (ports.results index)

/-- The original parallel-H word uses precisely its own real digit positions. -/
private lemma actual_word_digit_position
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (bit : Fin (width + 1)) :
    QuantumFourierTransform.Semiclassical.Window.placedWordWires
        (QubitLayout.canonical (encoding capacity).width) physical.sameWires
        (Enable.layout capacity stream width bounded).source
        (Enable.layout capacity stream width bounded).source_injective bit =
      physical.windowPlacement.position (digitBit capacity stream width bounded bit).wire := by
  rfl

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
