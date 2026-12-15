/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.ScheduleWrites
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Frequency.Size

/-! # The exact sparse outcome pairs enumerate the actual retained two-stream frequencies -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)

private abbrev SparseInitialFrequencyMask : Type :=
  let arithmetic := PairedArithmeticOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let width := pairedActualReadoutWidth capacity scalarWidth
  ChronologicalMasks
    (fun index => arithmetic index × QuantumAlg.QuantumFourierTransform.Semiclassical.Bits
      (width index)) (schedule (Nat.add scalarWidth 4))

private abbrev SparseInitialReadoutEntry (ctx : RuntimeCtx .quantum)
    (oracle : ClassicalOracleModel) (H : Type) : Type :=
  Store ctx × (oracle.HiddenState × H)

private def sparse_initial_frequency_from_written
    (record : SparseInitialFrequencyMask base capacity scalarWidth empty params within odd
      nontrivial services → Store (chronologicalRetainedContext base capacity scalarWidth empty)) :=
  let total := Nat.add scalarWidth 4
  let ctx := chronologicalRetainedContext base capacity scalarWidth empty
  let indices := schedule total
  let widths := pairedActualReadoutWidth capacity scalarWidth
  let arithmetic := PairedArithmeticOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let result := retainedWindowResults
    (chronologicalPreparedContext base capacity scalarWidth empty) total
  @recorded_frequency_after_trace (WindowIndex total) ctx total arithmetic widths indices
    record result (scheduledActualResult capacity) (sparseFrequencyPairSize capacity scalarWidth)

private def sparse_initial_frequency_product :=
  let indices := schedule (Nat.add scalarWidth 4)
  sparse_certified_fed_product base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference indices

private lemma sparse_initial_frequency_write_trace :
    let trace := sparse_actual_chronological_write_trace base capacity scalarWidth empty
      params within odd nontrivial services environment spec Reference
    type_of% trace.down :=
  let trace := sparse_actual_chronological_write_trace base capacity scalarWidth empty
    params within odd nontrivial services environment spec Reference
  trace.down

private def sparse_recorded_frequency_at_initial (History : Type) [historyFinite : Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History) :=
  let indices := schedule (Nat.add scalarWidth 4)
  let ctx := chronologicalRetainedContext base capacity scalarWidth empty
  let finite := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  letI := chronologicalMaskFintype finite indices
  let whole := @sparse_initial_frequency_product base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference History historyFinite state
  let observed := @sparse_initial_frequency_write_trace base capacity scalarWidth empty params
    within odd nontrivial services environment spec Reference History historyFinite state
  let frequency := sparse_initial_frequency_from_written base capacity scalarWidth empty params
    within odd nontrivial services
  fun ready =>
    let records := (whole ready).kernel.record
    let observedAt := observed ready
    fun (entry : SparseInitialReadoutEntry ctx services History) =>
      let record := fun raw => (records entry raw).1
      let witnessed := observedAt entry
      let written := fun raw => (witnessed raw).1
      frequency record written

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
