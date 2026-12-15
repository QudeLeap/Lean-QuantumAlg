/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.ScheduleWrites
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Trace
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Trace.Coverage

/-! # All 520 recorded positions of the opening and retry readouts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open Arithmetic.P256.Point.Window.Sampling (p256_width p256_odd p256_nontrivial)
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

open ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

/-- There are 520 recorded bit slots, each with a distinct two-stream cell. -/
private lemma p256_scheduled_trace_coverage :
    Fintype.card (TraceSlot (scheduledTraceWidths 260 256)) = 520 ∧
    Function.Bijective (scheduledTraceCell 260 256) :=
  ⟨scheduledTraceSlot_count 260 256, scheduledTraceCell_bijective 260 256⟩

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec 256) (Reference : Register)
  (History : Type) [historyFinite : Fintype History]

/-- Every opening mask returns the unique recorded bit at each of the 520 cells. -/
private def opening_all_retained_values
    (state : State (chronologicalRetainedContext base 256 256 empty)
      (PairedExecutionReference 256 Reference) (services.HiddenState × History)) :=
  let trace := @sparse_actual_chronological_write_trace base 256 256 empty
    Arithmetic.P256.SparseInstance.parameters p256_width p256_odd p256_nontrivial
    services environment spec Reference
  let recorded := @trace.down History historyFinite state
  PLift.up (fun ready entry mask =>
    @scheduledTraceCell_values 260 256 (chronologicalRetainedContext base 256 256 empty)
      (retainedWindowResults (chronologicalPreparedContext base 256 256 empty) 260)
      _ _ (recorded ready entry mask).1)

/-- Every retry mask returns the unique recorded bit at each of the 520 cells. -/
private def retry_all_retained_values
    (state : State (RetryContext base 256 256 empty)
      (PairedExecutionReference 256 Reference) (services.HiddenState × History)) :=
  let trace := @retry_actual_chronological_write_trace base 256 256 empty
    Arithmetic.P256.SparseInstance.parameters p256_width p256_odd p256_nontrivial
    services environment spec Reference
  let recorded := @trace.down History historyFinite state
  PLift.up (fun ready entry mask =>
    @scheduledTraceCell_values 260 256 (RetryContext base 256 256 empty)
      (retryResult base 256 256 empty) _ _ (recorded ready entry mask).1)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
