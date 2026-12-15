/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Admission
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.At.IndexAndEntry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Step

/-! # The measured sparse retry realizes the phase on its original input and mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Sampling (WindowIndex)
open Sampling.Recovery (ActualRetryRowsReady)
open Window.Source (originalCompleteBranch rawOffsetDomain originalFirstGoodEvent)
open Query.Sparse.Source.PreparedReset (FirstWindowLargeOrder)

noncomputable section

attribute [local irreducible] native_measure_affine_domain raw_fed_measured_window_blocks
  affine_native_result_basis

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ w)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (R : Register) (witness : ClassicalRoutines.EllipticCurve.Input.Witness w s)
  (offset : CShape.Value (ClassicalRoutines.EllipticCurve.PointEquality.RawPointShape w))
  (branch : originalCompleteBranch s) (external : R.Index)
  (modulus : @AffineFieldMatches w s params witness)
  (large : @FirstWindowLargeOrder w s witness)
  (legal : @rawOffsetDomain w s witness offset)
  (good : @originalFirstGoodEvent w s witness offset branch = true)
  (index : WindowIndex (Nat.add s 4)) {H : Type} [finite : Fintype H]
  (state : ActualPairedRetryState base w s empty services R H)
  (ready : retryWindowInputDomain base w s empty params within odd nontrivial services R
    index H state)
  (entry : AffinePointNativeRecord (outer := RetryContext base w s empty) services H)
  (mask : RetryMeasuredMask base w s empty params within odd nontrivial services index)
  (same : entry.1.read (.storage (retryRawWrite base w s empty).toCStorageRef) = offset)
  (rows : ActualRetryRowsReady base w s empty params within odd nontrivial witness entry.1)

attribute [local irreducible] Sampling.windowCount ScheduledPathProtectedReads
  raw_fed_path_paid_store_readback

private def SparseGeometryAt (data : OriginalAffineColumnInputs params w s) : Prop :=
  let geometry := @retry_native_field_geometry_at_cut base w s empty params within odd
    nontrivial services R data external
  let read := @retry_scheduled_path_store_at base w s empty params within odd nontrivial
    services environment witness.curve.field R index H finite state ready
  let op := @retry_scheduled_path_operator_at base w s empty params within odd nontrivial
    services environment witness.curve.field R index H finite state ready
  cutAtGeometry geometry (positionForWindowIndex index).val entry.1 (read entry mask)
    (op entry mask)

include same rows in
private lemma sparse_retry_phase :
    let data := @affine_data_at_scheduled_index params w s witness offset branch index
      modulus large legal good
    @SparseGeometryAt base w s empty params within odd nontrivial services environment R
      witness external index H finite state ready entry mask data := by
  intro data
  let reference := original_affine_cut_reference data R external
  let certified := @retry_native_domain_from_paid_reads base w s empty params within odd
    nontrivial services environment R data H finite state ready external entry same rows
  let geometry := @retry_native_field_geometry_at_cut base w s empty params within odd
    nontrivial services R data external
  let released := @released_raw_basis_eq_input base w s empty params within odd nontrivial
    services R data external
  let amplitude := @actual_retry_phase_geometry_amplitude base w s empty params within odd
    nontrivial services R data external
  let phase := @retry_phase_at_index_and_entry base w s empty params within odd nontrivial
    services environment R index H finite state ready entry data reference
  let observed := @retry_scheduled_paid_reads_for_entry base w s empty params within odd
    nontrivial services environment witness.curve.field R index H finite state ready entry mask
  exact (phase mask.1 mask.2 certified geometry released
    (@Eq.refl _ geometry.initial) amplitude observed).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
