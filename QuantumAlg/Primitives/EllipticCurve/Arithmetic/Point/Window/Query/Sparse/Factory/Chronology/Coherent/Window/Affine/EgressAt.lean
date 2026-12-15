/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ScheduledChoice
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source

/-! # The actual selected digit and remaining source label exit the paid affine scopes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve QuantumAlg.EllipticCurve.FullRange
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def affine_word_readout_selection {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount width : Nat} {outer : RuntimeCtx .quantum}
    (position : Fin (completedWindowCount width))
    (bank : BankScopeProgramData params capacity rowCount
      ((chronologicalIndex width position).queryHighRemaining capacity)
      ((chronologicalIndex width position).queryLowWidth capacity) outer)
    (ports : Ports outer width (windowSourceWidth capacity position))
    (input numerator : Fin (2 ^ capacity)) (Reference : Register)
    (source : Branch width) (external : Reference.Index) :=
  let index := chronologicalIndex width position
  let placed := sparseSeedBoundaryPorts (capacity := capacity)
    (high := index.queryHighRemaining capacity) (low := index.queryLowWidth capacity) ports
  let physical := (bankTerminalColumnData bank).physical
  let seed := clearedSeededHeadBasis physical input numerator
  let digits := sourceSegmentPartition (before := windowSourceStart position)
    (active := windowSourceWidth capacity position) (later := windowSourceLater position)
    (chronologicalCutCoordinates capacity position)
  let reference := (sourceCutAt width position.val source, external)
  let fed := fedClearedHeadBasis physical placed digits Reference input numerator reference
  let digit := chosenScheduledDigit capacity position placed Reference seed source external
  PLift.up (show (bankCoordinates placed.wires placed.qubits fed.1).1 = digit from rfl)

private def transport_affine_basis_index {Source Target : Type}
    (place : Source → Target) {left right : Source} (same : PLift (left = right)) :
    PLift (place left = place right) :=
  PLift.up (congrArg place same.down)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)

private def literal_sparse_affine_readout_selection (external : Reference.Index) :=
  let position := data.position
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index
  let words := current_original_words data
  affine_word_readout_selection position bank ports words.1 words.2 Reference
    (original_affine_branch data) external

private def literal_sparse_affine_remaining_reference (external : Reference.Index) :=
  let position := data.position
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let Ref := PairedExecutionReference scalarWidth Reference
  let consumed := literal_sparse_affine_feed_reference base capacity scalarWidth empty params
    within odd nontrivial Reference data external
  let words := next_original_affine_words data.witness data.offset data.branch position
  let raw := clearedPointLabel words.1 words.2
  transport_affine_basis_index (bank_source_basis bank Ref raw) consumed

private def literal_sparse_affine_egress (services : ClassicalOracleModel)
    (external : Reference.Index) :=
  let geometry := literal_sparse_affine_scope_geometry base capacity scalarWidth empty params
    within odd nontrivial Reference data services external
  let selected := literal_sparse_affine_readout_selection base capacity scalarWidth empty params
    within odd nontrivial Reference data external
  let remaining := literal_sparse_affine_remaining_reference base capacity scalarWidth empty
    params within odd nontrivial Reference data external
  (geometry, selected, remaining)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
