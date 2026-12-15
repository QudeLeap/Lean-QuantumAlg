/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Trace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.WriteShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Trace.Frequency
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.Certified
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.ReadoutTrace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.TraceCoordinate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Protected.Readback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Protected.AlignedTrace

/-! # Both measured streams are read from the same actual chronological record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private lemma sparse_readback_result_keys (index : WindowIndex (scalarWidth + 4)) :
    ReadbackResultKeysFree
      (chronologicalRetainedBank base capacity scalarWidth empty params within odd nontrivial index)
      (chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index)
      (chronologicalScratch base capacity scalarWidth empty) := by
  dsimp only [ReadbackResultKeysFree]
  intro position
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let total := Nat.add scalarWidth 4
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  let scratch := retained_reset_scratch_avoids_result (ctx := ctx) total position
  let work := retained_point_work_avoids_result bank total position
  let scopes := retained_feedback_result_read_free bank total position
  exact ⟨scratch, work, scopes.down⟩

variable
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)

private lemma sparse_real_window_trace :
    SparseOneWindowWrite base capacity scalarWidth empty params within odd nontrivial
      services environment spec Reference := by
  dsimp only [SparseOneWindowWrite, OneWindowWriteTrace]
  intro index History historyFinite state clear entry mask
  let total := Nat.add scalarWidth 4
  let position := positionForWindowIndex index
  let numerical := @chronologicalIndex (scalarWidth + 4) position
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let width := pairedActualReadoutWidth capacity scalarWidth
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd
    nontrivial numerical
  refine @window_trace_at_scheduled_coordinates (WindowIndex total) outer total width
    (scheduledActualResult capacity) index ports ?_ entry.1 _ mask.2 ?_
  · exact @retained_port_at_chronological_index outer total capacity index ports rfl rfl
  · let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
      nontrivial numerical
    let scratch := chronologicalScratch base capacity scalarWidth empty
    let coordinates := chronologicalCutCoordinates capacity position
    let free := sparse_readback_result_keys base capacity scalarWidth empty params within odd
      nontrivial numerical
    let high := numerical.queryHighRemaining capacity
    let low := numerical.queryLowWidth capacity
    let rowCount := ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.windowBaseCount
      scalarWidth
    let last := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
      services index
    let same := paired_window_code_at base capacity scalarWidth empty params within odd
      nontrivial services index
    let trace := @protected_aligned_readout_trace params capacity (Nat.mul 2 (Nat.succ rowCount))
      high low total (windowSourceStart position) (windowSourceLater position) outer bank ports
      scratch (PairedWindowSource total) coordinates services environment spec Reference History
      historyFinite state clear free last same
    exact (trace entry mask).down

private def sparse_actual_chronological_write_trace :=
  let window := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let domain := pairedWindowClearDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let arithmetic := PairedArithmeticOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let width := pairedActualReadoutWidth capacity scalarWidth
  let finite := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := sparse_certified_fed_step base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference
  let results := retainedWindowResults
    (chronologicalPreparedContext base capacity scalarWidth empty) (scalarWidth + 4)
  let actual := sparse_real_window_trace base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference
  let ctx := chronologicalRetainedContext base capacity scalarWidth empty
  let total := Nat.add scalarWidth 4
  let ref := PairedExecutionReference scalarWidth Reference
  let observe := @actual_fed_result_trace total ctx BitWord.model services window environment ref
    step domain arithmetic width finite one (scheduledActualResult capacity) results
  PLift.up (observe actual (schedule total) (ordered_scheduled_readouts total capacity))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
