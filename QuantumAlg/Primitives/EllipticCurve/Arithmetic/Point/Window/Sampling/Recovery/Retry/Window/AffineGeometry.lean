/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.EgressAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.FedFacts
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Measured
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Cursor.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ScopedChoice
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ScheduledChoice
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual

/-! # The actual retry window has the scheduled paired labels and Fourier lengths -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def affine_geometry_for_window_ports {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth rows : Nat} {ctx : RuntimeCtx .quantum}
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (bank : BankScopeProgramData params capacity rows
      ((chronologicalIndex (scalarWidth + 4) data.position).queryHighRemaining capacity)
      ((chronologicalIndex (scalarWidth + 4) data.position).queryLowWidth capacity) ctx)
    (ports : Ports ctx (scalarWidth + 4) (windowSourceWidth capacity data.position))
    (aligned : ScheduledPhasePorts capacity data.position ports)
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (services : ClassicalOracleModel) (Reference : Register) (external : Reference.Index) :=
  let total := Nat.add scalarWidth 4
  let position := data.position
  let index := chronologicalIndex total position
  let high := index.queryHighRemaining capacity
  let low := index.queryLowWidth capacity
  let active := windowSourceWidth capacity position
  let coordinates := @chronologicalCutCoordinates total capacity position
  let before := windowSourceStart position
  let later := windowSourceLater position
  let partition := sourceSegmentPartition (S := PairedWindowSource total)
    (before := before) (active := active) (later := later) coordinates
  let paired := PairedExecutionReference scalarWidth Reference
  let source := original_affine_branch data
  let reference := original_affine_cut_reference data Reference external
  let words := current_original_words data
  let origin := affine_input_basis bank paired data reference
  let fed := affine_fed_basis bank ports partition Reference data reference
  let next := affine_native_result_basis bank ports coordinates Reference data reference
  let classical := bank_affine_original_basis bank data
  let seed := bank_affine_seeded_basis bank data
  let placed := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let lengths := window_phase_lengths_at_cut capacity position ports aligned
  let digit := chosenScheduledDigit capacity position placed Reference seed source external
  let chosen := scheduled_feed_scope_phase capacity position ports placed Reference classical seed
    source external aligned
  let selected := affine_word_readout_selection position bank ports words.1 words.2
    Reference source external
  let remaining := affine_word_feed_reference position bank ports positions words.1 words.2
    Reference source external
  let raw := original_affine_next_raw capacity scalarWidth params data
  let finished := congrArg (bank_source_basis bank paired raw) remaining.down
  let scope := paid_inserted_frame_register (outer := ctx) (capacity := capacity)
    (high := high) (low := low) services paired
  let geometry := exact_original_affine_geometry bank ports positions partition services
    Reference data reference
  let columns := affine_egress_columns bank ports paired scope fed next raw geometry.down
  @AffinePhaseGeometry.mk ctx total active ports paired source origin
    (phase_equation_target finished) digit _ (Inputs.originalPointWordAmplitude capacity)
    lengths columns selected.down finished chosen

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
