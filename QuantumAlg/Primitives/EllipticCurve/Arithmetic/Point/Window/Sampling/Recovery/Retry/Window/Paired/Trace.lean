/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Retry.Protected.ReadFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.CoordinateSchedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Trace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.TraceCoordinate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Protected.AlignedTrace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MaskFamily

/-! # Both measured streams are read from the same actual chronological record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)

private def RetryOneWindowWrite : Prop :=
  let ctx := RetryContext base capacity scalarWidth empty
  let ref := PairedExecutionReference scalarWidth Reference
  let total := Nat.add scalarWidth 4
  let window := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := retryFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let domain := retryWindowInputDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let arithmetic := RetryArithmeticMask base capacity scalarWidth empty params within odd
    nontrivial services
  let width := pairedActualReadoutWidth capacity scalarWidth
  let finite := retryMeasuredMaskFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := certified_retry_measured_step base capacity scalarWidth empty params within odd
    nontrivial services environment Reference spec
  let results := retryResult base capacity scalarWidth empty
  @OneWindowWriteTrace total ctx BitWord.model services window ref step domain arithmetic width
    finite one (scheduledActualResult capacity) results

private lemma retry_real_window_trace :
    RetryOneWindowWrite base capacity scalarWidth empty params within odd nontrivial
      services environment spec Reference := by
  dsimp only [RetryOneWindowWrite, OneWindowWriteTrace]
  intro index History historyFinite state clear entry mask
  let total := Nat.add scalarWidth 4
  let position := positionForWindowIndex index
  let numerical := @chronologicalIndex (Nat.add scalarWidth 4) position
  let outer := RetryContext base capacity scalarWidth empty
  let width := pairedActualReadoutWidth capacity scalarWidth
  let ports := retryWindowPorts base capacity scalarWidth empty params within odd
    nontrivial numerical
  refine @window_trace_at_scheduled_coordinates (WindowIndex total) outer total width
    (scheduledActualResult capacity) index ports ?_ entry.1 _ mask.2 ?_
  · exact @retained_port_at_chronological_index outer total capacity index ports rfl rfl
  · let bank := retryWindowData base capacity scalarWidth empty params within odd
      nontrivial numerical
    let scratch := retryResetResult base capacity scalarWidth empty
    let coordinates := chronologicalCutCoordinates capacity position
    let free := retry_scheduled_result_keys base capacity scalarWidth empty params within odd
      nontrivial numerical
    let high := numerical.queryHighRemaining capacity
    let low := numerical.queryLowWidth capacity
    let rowCount := ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.windowBaseCount
      scalarWidth
    let last := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
      services index
    let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
      nontrivial services environment Reference index
    let trace := @protected_aligned_readout_trace params capacity (Nat.mul 2 (Nat.succ rowCount))
      high low total (windowSourceStart position) (windowSourceLater position) outer bank ports
      scratch (PairedWindowSource total) coordinates services environment spec Reference History
      historyFinite state clear free last same
    exact (trace entry mask).down

private def retry_actual_chronological_write_trace :=
  let window := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := retryFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let domain := retryWindowInputDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let arithmetic := RetryArithmeticMask base capacity scalarWidth empty params within odd
    nontrivial services
  let width := pairedActualReadoutWidth capacity scalarWidth
  let finite := retryMeasuredMaskFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := certified_retry_measured_step base capacity scalarWidth empty params within odd
    nontrivial services environment Reference spec
  let results := retryResult base capacity scalarWidth empty
  let actual := retry_real_window_trace base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference
  let ctx := RetryContext base capacity scalarWidth empty
  let total := Nat.add scalarWidth 4
  let ref := PairedExecutionReference scalarWidth Reference
  let observe := @actual_fed_result_trace total ctx BitWord.model services window environment ref
    step domain arithmetic width finite one (scheduledActualResult capacity) results
  PLift.up (observe actual (schedule total) (ordered_scheduled_readouts total capacity))

private lemma retry_arithmetic_step_mass (index : WindowIndex (Nat.add scalarWidth 4)) :
    letI := retry_arithmetic_mask_finite base capacity scalarWidth empty params within odd
      nontrivial services index
    ∑ _outcome : RetryArithmeticMask base capacity scalarWidth empty params within odd
      nontrivial services index, ‖Inputs.originalPointWordAmplitude capacity‖ ^ 2 = 1 := by
  let column := retryMaskColumnAt base capacity scalarWidth empty params within odd nontrivial index
  exact chronological_point_recorded_mass column.physical column.source (services := services)

private lemma retry_arithmetic_mask_mass (indices : List (WindowIndex (Nat.add scalarWidth 4))) :
    let mask := RetryArithmeticMask base capacity scalarWidth empty params within odd
      nontrivial services
    let finite := retry_arithmetic_mask_finite base capacity scalarWidth empty params within odd
      nontrivial services
    letI := chronologicalMaskFintype finite indices
    ∑ outcome : ChronologicalMasks mask indices,
      ‖arithmeticMaskAmplitude (fun _ _ => Inputs.originalPointWordAmplitude capacity)
        indices outcome‖ ^ 2 = 1 :=
  arithmetic_mask_mass
    (retry_arithmetic_mask_finite base capacity scalarWidth empty params within odd
      nontrivial services) (fun _ _ => Inputs.originalPointWordAmplitude capacity)
    (retry_arithmetic_step_mass base capacity scalarWidth empty params within odd
      nontrivial services) indices

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
