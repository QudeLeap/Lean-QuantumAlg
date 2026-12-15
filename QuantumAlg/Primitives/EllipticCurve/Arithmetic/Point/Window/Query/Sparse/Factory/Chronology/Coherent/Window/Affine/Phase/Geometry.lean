/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.EgressAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair

/-! # Actual affine geometry at a retained measured window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure AffinePhaseGeometry
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (Reference : Register) where
  source : QuantumAlg.EllipticCurve.FullRange.Branch total
  initial : (ctx.register.prod Reference).Index
  final : (ctx.register.prod Reference).Index
  chosen : Bits active
  nativeDigit : Bits active
  amplitude : ℂ
  lengths : RetainedWindowLengths ports
  released : AffineEgressColumns ports Reference nativeDigit
  seesDigit : nativeDigit = chosen
  reaches : released.released = final
  chosenPrefix : FourierPrefixExtension ports (pairedSourceWord total source ports.stream) chosen

private def phase_equation_target {Value : Type} {left right : Value}
    (_same : left = right) : Value :=
  right

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (Reference : Register)
  (data : OriginalAffineColumnInputs params capacity scalarWidth)

private def original_affine_measured_digit (external : Reference.Index) :=
  let width := Nat.add scalarWidth 4
  let position := data.position
  let index := chronologicalIndex width position
  let retained := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index
  let placed := sparseSeedBoundaryPorts (capacity := capacity)
    (high := index.queryHighRemaining capacity) (low := index.queryLowWidth capacity) ports
  let seed := bank_affine_seeded_basis retained data
  chosenScheduledDigit capacity position placed Reference seed (original_affine_branch data)
    external

private def original_affine_next_raw :=
  let words := @next_original_affine_words capacity scalarWidth data.witness data.offset
    data.branch data.position
  clearedPointLabel words.1 words.2

private def literal_affine_phase_geometry (external : Reference.Index) :=
  let total := Nat.add scalarWidth 4
  let position := data.position
  let index := chronologicalIndex total position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index
  let coordinates := @chronologicalCutCoordinates total capacity position
  let active := windowSourceWidth capacity position
  let part := sourceSegmentPartition (S := PairedWindowSource total)
    (before := windowSourceStart position) (active := active)
    (later := windowSourceLater position) coordinates
  let Ref := PairedExecutionReference scalarWidth Reference
  let reference := original_affine_cut_reference data Reference external
  let fed := affine_fed_basis bank ports part Reference data reference
  let native := affine_native_result_basis bank ports coordinates Reference data reference
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let scope := paid_inserted_frame_register (outer := outer) (capacity := capacity)
    (high := index.queryHighRemaining capacity) (low := index.queryLowWidth capacity) services Ref
  let result := literal_sparse_affine_egress base capacity scalarWidth empty params within odd
    nontrivial Reference data services external
  let lengths := literal_sparse_window_phase_lengths base capacity scalarWidth empty params within
    odd nontrivial position
  let chosen := (literal_sparse_affine_phase_prefix base capacity scalarWidth empty params within
    odd nontrivial Reference data external).down
  let digit := original_affine_measured_digit base capacity scalarWidth empty params within odd
    nontrivial Reference data external
  let remaining := result.2.2.down
  let next := phase_equation_target remaining
  let raw := original_affine_next_raw capacity scalarWidth params data
  let original := affine_input_basis bank Ref data reference
  let columns := affine_egress_columns bank ports Ref scope fed native raw result.1.down
  @AffinePhaseGeometry.mk outer total active ports Ref (original_affine_branch data)
    original next digit _ (Inputs.originalPointWordAmplitude capacity) lengths columns
    result.2.1.down remaining chosen

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
