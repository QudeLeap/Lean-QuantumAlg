/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Write
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.OutputCoordinate

/-! # Natural transport of the native readout trace to exact chronological bit positions -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def single_window_write_values {Index : Type} (width : Index → Nat)
    (index : Index) (bits : Bits (width index)) :
    WindowOutcomeBits ([index].map width) :=
  (bits, ())

private def UnitWindowTrace {ctx : RuntimeCtx .quantum} {total active : Nat}
    (position : Fin active → BitPosition total)
    (refs : BitPosition total → CWriteRef ctx (.finite 2)) (before after : Store ctx)
    (bits : Bits active) : Prop :=
  @WindowWriteTrace Unit ctx total (fun _ => active) (fun _ => position)
    refs before after [()] (single_window_write_values (fun _ : Unit => active) () bits)

private lemma unit_trace_relabel {ctx : RuntimeCtx .quantum} {total active : Nat}
    {source target : Fin active → BitPosition total}
    (same : source = target) (refs : BitPosition total → CWriteRef ctx (.finite 2))
    (before after : Store ctx) (bits : Bits active)
    (known : UnitWindowTrace source refs before after bits) :
    UnitWindowTrace target refs before after bits :=
  same ▸ known

private lemma window_trace_at_scheduled_coordinates {Index : Type}
    {ctx : RuntimeCtx .quantum} {total : Nat} {width : Index → Nat}
    (position : ∀ index, Fin (width index) → BitPosition total) (index : Index)
    (ports : Ports ctx total (width index))
    (alignment : ∀ bit, writtenReadoutCoordinate ports bit = position index bit)
    (before after : Store ctx) (bits : Bits (width index))
    (trace : @WindowWriteTrace Unit ctx total (fun _ => width index)
      (fun _ => writtenReadoutCoordinate ports) ports.results before after [()]
      (single_window_write_values (fun _ : Unit => width index) () bits)) :
    @WindowWriteTrace Index ctx total width position ports.results before after [index]
      (single_window_write_values width index bits) := by
  let UnitTrace := @unit_trace_relabel ctx total (width index)
  let renamed := @UnitTrace (writtenReadoutCoordinate ports) (position index)
    (funext alignment) ports.results before after bits trace
  exact @trace_of_scheduled_readout Index ctx total width position index ports.results
    before after bits renamed

private lemma retained_port_at_chronological_index {ctx : RuntimeCtx .quantum} {total : Nat}
    (capacity : Nat) (index : WindowIndex total)
    (ports : Ports ctx total (windowSourceWidth capacity (positionForWindowIndex index)))
    (stream : ports.stream = (chronologicalIndex total (positionForWindowIndex index)).stream)
    (origin : ports.start = (chronologicalIndex total (positionForWindowIndex index)).start) :
    ∀ bit, writtenReadoutCoordinate ports bit = scheduledActualResult capacity index bit :=
  let aligned := chronologicalIndex_positionForWindowIndex index
  retained_port_is_scheduled_coordinate capacity index ports
    (stream.trans (congrArg WindowIndex.stream aligned))
    (origin.trans (congrArg WindowIndex.start aligned)) rfl

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
