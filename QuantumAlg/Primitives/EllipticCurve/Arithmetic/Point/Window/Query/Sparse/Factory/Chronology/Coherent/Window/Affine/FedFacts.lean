/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Fed.Query
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ScopedChoice
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ScheduledChoice

/-! # The actual fed affine ket holds the original chronological digit and coordinate words -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source Query.Sparse.Sequence EncodedBit
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] bankTerminalColumnData
attribute [local irreducible] selectedFeedBasis

private def scoped_digit_wires_for_role {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (role : Fin 2) (stream : bank.stream = role) :=
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let physical := (bankTerminalColumnData bank).physical
  let readout (current : Fin 2) := ∀ bit : Fin (seedActiveWidth high low),
    moved.wires bit = physical.windowPlacement.position
      (digitBit capacity current (high + low) bank.bounded bit).wire
  let law := actual_window_scope_digit bank ports positions
  PLift.up ((congrArg readout stream).mp law)

private def seeded_window_query_digit
    {params : Arithmetic.Sparse.Parameters} {capacity width : Nat}
    {seeded : RuntimeCtx .quantum} (position : Fin (completedWindowCount width))
    (inner : Ports seeded width (windowSourceWidth capacity position))
    (physical : Call.Sparse.Parameters params capacity seeded)
    (input numerator : Fin (2 ^ capacity)) (Reference : Register)
    (source : Branch width) (external : Reference.Index) :=
  let active := windowSourceWidth capacity position
  let partition := sourceSegmentPartition (before := windowSourceStart position)
    (active := active) (later := windowSourceLater position)
    (chronologicalCutCoordinates capacity position)
  let cut := (sourceCutAt width position.val source, external)
  let index := chronologicalIndex width position
  affine_fed_query_digit physical index inner partition Reference cut input numerator


private def affine_words_fed_row_geometry {params : Arithmetic.Sparse.Parameters}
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
  let part := sourceSegmentPartition (before := windowSourceStart position)
    (active := windowSourceWidth capacity position) (later := windowSourceLater position)
    (chronologicalCutCoordinates capacity position)
  let reference := (sourceCutAt width position.val source, external)
  let physical := (bankTerminalColumnData bank).physical
  original_fed_geometry_with_query physical index placed part Reference reference input numerator
    source


private lemma paid_query_at_seeded_columns
    {params : Arithmetic.Sparse.Parameters} {capacity width : Nat}
    {first seeded : RuntimeCtx .quantum} (position : Fin (completedWindowCount width))
    (outer : Ports first width (windowSourceWidth capacity position))
    (inner : Ports seeded width (windowSourceWidth capacity position))
    (physical : Call.Sparse.Parameters params capacity seeded)
    (input numerator : Fin (2 ^ capacity))
    (Reference : Register) (source : Branch width) (external : Reference.Index)
    (align : ScheduledPhasePorts capacity position outer) :
    seeded_window_query_digit position inner physical input numerator Reference source external =
      originalWindowQueryDigit source (chronologicalIndex width position) capacity := by
  let index := chronologicalIndex width position
  let geometry := chronologicalCutCoordinates capacity position
  let cleared := clearedSeededHeadBasis physical input numerator
  let cut := original_chronological_cut_data capacity position Reference source external
  let observed := actual_feed_selected_label inner geometry Reference
    (cleared, cut.1) source cut.2.down
  let start := scheduled_source_start_of_ports capacity position outer align
  let target := selected_segment_original_table_digit index outer (window_source_widths
    capacity position) start align.sameStream align.sameStart source
  exact observed.trans target.down

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)

private def actual_affine_scope_role (position : ChronologicalPosition scalarWidth) :=
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd
    nontrivial index
  let positions := affine_window_positions base capacity scalarWidth empty params within odd
    nontrivial position
  scoped_digit_wires_for_role bank ports positions index.stream rfl

private def actual_scoped_fed_geometry (external : Reference.Index) :=
  let position := data.position
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index
  let words := current_original_words data
  let width := Nat.add scalarWidth 4
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let geometry := @affine_words_fed_row_geometry params capacity _ width outer position
  geometry bank ports words.1 words.2 Reference (original_affine_branch data) external

private def actual_affine_selected_label (external : Reference.Index) :=
  let width := Nat.add scalarWidth 4
  let position := data.position
  let index := chronologicalIndex width position
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let high := index.queryHighRemaining capacity
  let low := index.queryLowWidth capacity
  let inner := sparseSeededContext outer capacity high low
  let evaluate := @paid_query_at_seeded_columns params capacity width outer inner position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index
  let moved := sparseSeedBoundaryPorts (capacity := capacity)
    (high := high) (low := low) ports
  let physical := (bankTerminalColumnData bank).physical
  let words := current_original_words data
  let aligned := literal_sparse_window_phase_ports base capacity scalarWidth empty params within
    odd nontrivial position
  PLift.up (evaluate ports moved physical words.1 words.2 Reference
    (original_affine_branch data) external aligned)

private def actual_scoped_fed_placed_geometry (external : Reference.Index) :=
  let geometry := actual_scoped_fed_geometry base capacity scalarWidth empty params within
    odd nontrivial Reference data external
  let placement := actual_affine_scope_role base capacity scalarWidth empty params within odd
    nontrivial data.position
  geometry placement.down

private def actual_scheduled_affine_fed_facts (external : Reference.Index) :=
  let select := actual_scoped_fed_placed_geometry base capacity scalarWidth empty params within
    odd nontrivial Reference data external
  let observed := actual_affine_selected_label base capacity scalarWidth empty params within odd
    nontrivial Reference data external
  select observed.down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
