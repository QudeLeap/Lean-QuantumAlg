/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Retagged.PhaseObservation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Retagged.Observation.RawProjection

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Retagged.Phase.Observations

/-! # The scheduled output uses the certified paired window operator and Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  (external : Reference.Index)
  (index : WindowIndex (Nat.add scalarWidth 4))
  (rest : ScheduledWindowSuffix scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))

attribute [local irreducible] chronologicalIndex positionForWindowIndex bankTerminalColumnData

attribute [local irreducible] raw_fed_measured_window_blocks raw_fed_bank_partition_blocks

variable
    (entry : RetainedReadoutEntry (chronologicalPreparedContext base capacity scalarWidth empty)
      (Nat.add scalarWidth 4) services History)
    (mask : PairedMeasuredOutcome base capacity scalarWidth empty params within odd nontrivial
      services index)

private def sparse_phase_scheduled_window :=
  let spec := @original_field_specification params capacity scalarWidth data
  @sparse_certified_fed_step base capacity scalarWidth empty params within odd nontrivial
    services environment spec Reference index History historyFinite state clear

private def sparse_returned_phase_observation :=
  @sparse_retagged_phase_observation_at_mask base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data external index History historyFinite
    state clear entry mask

private def SparseScheduledFieldsAgree : Prop :=
  let observed := @sparse_returned_phase_observation base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data external index History historyFinite
    state clear entry mask
  let actual := @sparse_phase_scheduled_window base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data index History historyFinite state clear
  @Eq (HilbertOperator _) observed.actual (actual.kernel.operator entry mask) ∧
    @Eq (Store (chronologicalRetainedContext base capacity scalarWidth empty))
    observed.returned (actual.kernel.record entry mask).1

private lemma sparse_scheduled_fields_agree :
    @SparseScheduledFieldsAgree base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data external index History historyFinite state clear
      entry mask := by
  dsimp only [SparseScheduledFieldsAgree, sparse_returned_phase_observation,
    sparse_retagged_phase_observation_at_mask,
    scheduled_observation_on_readout, observe_protected_phase,
    phase_observation_from_protected_reads,
    sparse_indexed_affine_retagged_reads, actual_sparse_indexed_paid_view,
    recorded_windows_with_named_reader, observation_with_named_paid_reader,
    sparse_indexed_retagged_reads, retained_bank_observations_with_reads,
    retained_indexed_observation_at, retained_indexed_store_projection,
    phase_observations_of_equalities, raw_fed_aligned_projections, sparse_phase_scheduled_window,
    sparse_certified_fed_step, certified_paired_window_kernel]
  constructor <;> congr 1

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
