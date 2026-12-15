/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PortAlignment
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.BranchLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ScheduledChoice

/-! # Each chronological position supplies the same placed digit and next Reference label -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve QuantumAlg.EllipticCurve.FullRange
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def bank_affine_seeded_basis {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (data : OriginalAffineColumnInputs params capacity scalarWidth) :
    (sparseSeededContext outer capacity high low).register.Index :=
  let physical := (bankTerminalColumnData bank).physical
  let words := current_original_words data
  clearedSeededHeadBasis physical words.1 words.2

private def bank_affine_original_basis {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (data : OriginalAffineColumnInputs params capacity scalarWidth) : outer.register.Index :=
  let raw := affinePrefixRaw data.witness data.offset data.branch data.position.val
  rawPointBasis (capacity := capacity) (ctx := outer) bank.same raw

private def original_affine_branch {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} (data : OriginalAffineColumnInputs params capacity scalarWidth) :
    (PairedWindowSource (scalarWidth + 4)).Index :=
  data.branch

private def original_affine_cut_reference {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (Reference : Register) (external : Reference.Index) :
    (PairedExecutionReference scalarWidth Reference).Index :=
  (@original_chronological_cut_data (scalarWidth + 4) capacity data.position Reference
    (original_affine_branch data) external).1

private def affine_word_feed_reference {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount width : Nat} {outer : RuntimeCtx .quantum}
    (position : Fin (completedWindowCount width))
    (bank : BankScopeProgramData params capacity rowCount
      ((chronologicalIndex width position).queryHighRemaining capacity)
      ((chronologicalIndex width position).queryLowWidth capacity) outer)
    (ports : Ports outer width (windowSourceWidth capacity position))
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (input numerator : Fin (2 ^ capacity)) (Reference : Register)
    (source : Branch width) (external : Reference.Index) :=
  let index := chronologicalIndex width position
  let moved := sparseSeedBoundaryPorts (capacity := capacity)
    (high := index.queryHighRemaining capacity) (low := index.queryLowWidth capacity) ports
  let seed := clearedSeededHeadBasis (bankTerminalColumnData bank).physical input numerator
  let consume := scheduled_feed_reference capacity position moved Reference seed source external
  let blank := sparse_bank_cleared_input_digit bank ports positions input numerator
  PLift.up (consume blank.down)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)

private lemma affine_window_positions (position : ChronologicalPosition scalarWidth)
    (bit : Fin (windowSourceWidth capacity position)) :
    let index := chronologicalIndex (scalarWidth + 4) position
    let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
      nontrivial index
    let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
      index
    ports.wires bit = commonWindowWire bank bit :=
  rfl

private def literal_sparse_affine_phase_prefix (external : Reference.Index) :=
  let width := Nat.add scalarWidth 4
  let position : Fin (completedWindowCount width) := data.position
  let index : WindowIndex width := chronologicalIndex width position
  let high := @WindowIndex.queryHighRemaining width index capacity
  let low := @WindowIndex.queryLowWidth width index capacity
  let ctx := chronologicalRetainedContext base capacity scalarWidth empty
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index
  let placed := @sparseSeedBoundaryPorts capacity high low width ctx ports
  let prep := bank_affine_original_basis bank data
  let seed := bank_affine_seeded_basis bank data
  let aligned := literal_sparse_window_phase_ports base capacity scalarWidth empty params within
    odd nontrivial position
  let inner := sparseSeededContext ctx capacity high low
  let branch := original_affine_branch data
  let phase := @scheduled_feed_scope_phase width ctx inner capacity position
    ports placed Reference prep seed branch external aligned
  PLift.up phase

private def literal_sparse_affine_feed_reference (external : Reference.Index) :=
  let position := data.position
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index
  let words := current_original_words data
  let positions := affine_window_positions base capacity scalarWidth empty params within odd
    nontrivial position
  affine_word_feed_reference position bank ports positions words.1 words.2 Reference
    (original_affine_branch data) external

private def literal_sparse_affine_scope_geometry (services : ClassicalOracleModel)
    (external : Reference.Index) :=
  let position := data.position
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index
  let positions := affine_window_positions base capacity scalarWidth empty params within odd
    nontrivial position
  let part := (chronologicalCutCoordinates capacity position).trans
    (segmentPartition (windowSourceStart position) (windowSourceWidth capacity position)
      (windowSourceLater position))
  let reference := original_affine_cut_reference data Reference external
  exact_original_affine_geometry bank ports positions part services Reference data reference

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
