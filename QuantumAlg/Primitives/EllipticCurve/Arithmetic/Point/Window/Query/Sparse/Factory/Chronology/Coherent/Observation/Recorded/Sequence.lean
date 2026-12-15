/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Join
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Rows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Telescope

/-! # Complete outcome products follow the existing chronological state and domain recursion -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

noncomputable section

variable {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} (window : WindowIndex totalBits →
    Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true)
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
    services).Environment) (Reference : Register)
  (step : WindowStepState window Reference)
  (domain : WindowInputDomain totalBits ctx services Reference)
  (outcome : WindowIndex totalBits → Type) (finite : ∀ index, Fintype (outcome index))

private def identity_fed_record_kernel (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :=
  let update (entry : Store ctx × (services.HiddenState × History)) :=
    (entry.1, (entry.2.1, (entry.2.2, ())))
  let recorded := measured_classical_map state update
  have actual : recorded.output = fedWindowSequence window environment Reference step [] History
      state := by
    rw [fed_window_sequence_nil]
    simp only [sequenceCode, Circuit.execute_id_mapClassical]
    exact ExecutionState.executionState_mapClassical_congr_decision state update _
      (fun _ => rfl) _ _
  certify_kernel_output recorded actual

private def certified_fed_outcome_product
    (one : ∀ index (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      domain index History state →
      letI := finite index
      AlignedMeasuredColumn (Outcome := outcome index) state (step index History state))
    (indices : List (WindowIndex totalBits)) :
    ∀ (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      windowSequenceDomain window Reference step domain indices History state →
      letI := chronologicalMaskFintype finite indices
      AlignedMeasuredColumn (Outcome := ChronologicalMasks outcome indices) state
        (fedWindowSequence window environment Reference step indices History state) := by
  induction indices with
  | nil =>
      intro History _ state _
      exact identity_fed_record_kernel window environment Reference step History state
  | cons index rest inductionHypothesis =>
      intro History _ state legal
      letI := finite index
      letI := chronologicalMaskFintype finite rest
      letI := chronologicalMaskFintype finite (index :: rest)
      let head := one index History state legal.1
      let next := step index History state
      let tail := inductionHypothesis (History × (window index).Path) next legal.2
      let combined := aligned_chronology_record_step (Hidden := services.HiddenState)
        (History := History) (First := (window index).Path)
        (Last := (sequenceCode window rest).Path) head tail
      have actual := fed_window_sequence_cons window environment Reference step index rest
        History state
      exact certify_kernel_output combined.kernel (combined.exactOutput.trans actual.symm)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
