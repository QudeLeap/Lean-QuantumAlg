/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.GeometryAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.FedFacts

/-! # The actual retry head feeds the selected chronological digit into its paid arithmetic -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def actual_retry_digit_wires (position : ChronologicalPosition scalarWidth) :=
  let index := @chronologicalIndex (Nat.add scalarWidth 4) position
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  scoped_digit_wires_for_role bank ports (fun _ => rfl) index.stream rfl

variable (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)

private def actual_retry_fed_placed (external : Reference.Index) :=
  let total := Nat.add scalarWidth 4
  let position := data.position
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let words := current_original_words data
  let geometry := @affine_words_fed_row_geometry params capacity _ total _ position bank ports
    words.1 words.2 Reference (original_affine_branch data) external
  let wires := actual_retry_digit_wires base capacity scalarWidth empty params within odd
    nontrivial position
  geometry wires.down

private def actual_retry_fed_query (external : Reference.Index) :=
  let total := Nat.add scalarWidth 4
  let position := data.position
  let index := @chronologicalIndex total position
  let high := index.queryHighRemaining capacity
  let low := index.queryLowWidth capacity
  let outer := RetryContext base capacity scalarWidth empty
  let inner := sparseSeededContext outer capacity high low
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let physical := (bankTerminalColumnData bank).physical
  let aligned := actual_retry_phase_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let words := current_original_words data
  let certify := @paid_query_at_seeded_columns params capacity total outer inner position
  PLift.up (certify ports moved physical words.1 words.2 Reference
    (original_affine_branch data) external aligned.down)

private def actual_retry_fed_facts (external : Reference.Index) :=
  let geometry := actual_retry_fed_placed base capacity scalarWidth empty params within odd
    nontrivial Reference data external
  let paidQuery := actual_retry_fed_query base capacity scalarWidth empty params within odd
    nontrivial Reference data external
  geometry paidQuery.down

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
