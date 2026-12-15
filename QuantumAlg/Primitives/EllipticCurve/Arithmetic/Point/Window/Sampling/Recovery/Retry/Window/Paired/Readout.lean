/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Trace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Trace.Frequency
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Frequency.Size

/-! # The chronological retry record determines both measured frequencies -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] Sampling.schedule

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)

private abbrev RetryChronologicalFrequencyMask : Type :=
  let arithmetic := RetryArithmeticMask base capacity scalarWidth empty params within odd
    nontrivial services
  let width := pairedActualReadoutWidth capacity scalarWidth
  ChronologicalMasks
    (fun index => arithmetic index × QuantumAlg.QuantumFourierTransform.Semiclassical.Bits
      (width index)) (schedule (Nat.add scalarWidth 4))

private abbrev RetryChronologicalReadoutEntry (ctx : RuntimeCtx .quantum)
    (oracle : ClassicalOracleModel) (H : Type) : Type :=
  Store ctx × (oracle.HiddenState × H)

private def retry_initial_frequency_from_written
    (record : RetryChronologicalFrequencyMask base capacity scalarWidth empty params within odd
      nontrivial services → Store (RetryContext base capacity scalarWidth empty)) :=
  let total := Nat.add scalarWidth 4
  let ctx := RetryContext base capacity scalarWidth empty
  let indices := schedule total
  let widths := pairedActualReadoutWidth capacity scalarWidth
  let arithmetic := RetryArithmeticMask base capacity scalarWidth empty params within odd
    nontrivial services
  let result := retryResult base capacity scalarWidth empty
  @recorded_frequency_after_trace (WindowIndex total) ctx total arithmetic widths indices
    record result (scheduledActualResult capacity) (sparseFrequencyPairSize capacity scalarWidth)

private def retry_certified_fed_product (indices : List (WindowIndex (scalarWidth + 4))) :=
  let window := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := retryFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let legal := retryWindowInputDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let mask := RetryMeasuredMask base capacity scalarWidth empty params within odd nontrivial
    services
  let finite := retryMeasuredMaskFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := certified_retry_measured_step base capacity scalarWidth empty params within odd
    nontrivial services environment Reference spec
  certified_fed_outcome_product (window := window) environment
    (PairedExecutionReference scalarWidth Reference) step legal mask finite one indices

private def retry_initial_frequency_product :=
  let indices := schedule (Nat.add scalarWidth 4)
  retry_certified_fed_product base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference indices

private lemma retry_initial_frequency_write_trace :
    let trace := retry_actual_chronological_write_trace base capacity scalarWidth empty
      params within odd nontrivial services environment spec Reference
    type_of% trace.down :=
  let trace := retry_actual_chronological_write_trace base capacity scalarWidth empty
    params within odd nontrivial services environment spec Reference
  trace.down

private def retry_recorded_frequency_at_initial (History : Type) [historyFinite : Fintype History]
    (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History) :=
  let indices := schedule (Nat.add scalarWidth 4)
  let ctx := RetryContext base capacity scalarWidth empty
  let finite := retryMeasuredMaskFinite base capacity scalarWidth empty params within odd
    nontrivial services
  letI := chronologicalMaskFintype finite indices
  let whole := @retry_initial_frequency_product base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference History historyFinite state
  let observed := @retry_initial_frequency_write_trace base capacity scalarWidth empty params
    within odd nontrivial services environment spec Reference History historyFinite state
  let frequency := retry_initial_frequency_from_written base capacity scalarWidth empty params
    within odd nontrivial services
  fun ready =>
    let records := (whole ready).kernel.record
    let observedAt := observed ready
    fun (entry : RetryChronologicalReadoutEntry ctx services History) =>
      let record := fun raw => (records entry raw).1
      let witnessed := observedAt entry
      let written := fun raw => (witnessed raw).1
      frequency record written

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
