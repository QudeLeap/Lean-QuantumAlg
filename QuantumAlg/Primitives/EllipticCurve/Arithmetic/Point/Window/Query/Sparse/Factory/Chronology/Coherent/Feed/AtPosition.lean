/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.AdvanceLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ChronologicalLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PlacedInput

/-! # The fed physical digit and consumed label agree with the exact scheduled position -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling Window.Source Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def original_chronological_cut_data {width : Nat} (capacity : Nat)
    (position : Fin (completedWindowCount width)) (Reference : Register)
    (original : (PairedWindowSource width).Index) (external : Reference.Index) :=
  let reference : ((PairedWindowSource width).prod Reference).Index :=
    (sourceCutAt width position.val original, external)
  let cut := original_cut_at_position capacity position original reference.1 rfl
  (reference, PLift.up cut)

private def scheduled_fed_basis {width : Nat} {ctx : RuntimeCtx .quantum}
    (capacity : Nat) (position : Fin (completedWindowCount width))
    (ports : Ports ctx width (windowSourceWidth capacity position))
    (Reference : Register) (prepared : ctx.register.Index)
    (original : (PairedWindowSource width).Index) (external : Reference.Index) :=
  let coordinates := chronologicalCutCoordinates capacity position
  let partition := coordinates.trans (segmentPartition (windowSourceStart position)
    (windowSourceWidth capacity position) (windowSourceLater position))
  let current := sourceCutAt width position.val original
  selectedFeedBasis ports partition Reference (prepared, (current, external))

private lemma scheduled_feed_selected_digit {width : Nat} {ctx : RuntimeCtx .quantum}
    (capacity : Nat) (position : Fin (completedWindowCount width))
    (ports : Ports ctx width (windowSourceWidth capacity position))
    (Reference : Register) (prepared : ctx.register.Index)
    (original : (PairedWindowSource width).Index) (external : Reference.Index) :
    let active := windowSourceWidth capacity position
    let coordinates := chronologicalCutCoordinates capacity position
    let partition := coordinates.trans (segmentPartition (windowSourceStart position)
      active (windowSourceLater position))
    let fed := scheduled_fed_basis capacity position ports Reference prepared original external
    binaryEquiv active (bankCoordinates ports.wires ports.qubits fed.1).1 =
      (partition original).1 :=
  let current := original_chronological_cut_data capacity position Reference original external
  actual_feed_selected_label ports (chronologicalCutCoordinates capacity position) Reference
    (prepared, current.1) original current.2.down

private lemma scheduled_feed_consumes_source {width : Nat} {ctx : RuntimeCtx .quantum}
    (capacity : Nat) (position : Fin (completedWindowCount width))
    (ports : Ports ctx width (windowSourceWidth capacity position))
    (Reference : Register) (prepared : ctx.register.Index)
    (original : (PairedWindowSource width).Index) (external : Reference.Index)
    (blank : (bankCoordinates ports.wires ports.qubits prepared).1 =
      Partner.zeroBits (windowSourceWidth capacity position)) :
    let fed := scheduled_fed_basis capacity position ports Reference prepared original external
    fed.2.1 = sourceCutAt width (position.val + 1) original :=
  let current := original_chronological_cut_data capacity position Reference original external
  let coords := chronologicalCutCoordinates capacity position
  let next := selected_feed_advances_cut_label ports coords Reference
    (prepared, current.1) original blank current.2.down
  next_cut_at_position capacity position original _ next

private def sparse_bank_cleared_input_digit {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (input numerator : Fin (Nat.pow 2 capacity)) :=
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let physical := (bankTerminalColumnData bank).physical
  let read := actual_window_scope_digit bank ports positions
  fed_cleared_seed_bit_slice physical bank.stream bank.bounded moved read input numerator

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
