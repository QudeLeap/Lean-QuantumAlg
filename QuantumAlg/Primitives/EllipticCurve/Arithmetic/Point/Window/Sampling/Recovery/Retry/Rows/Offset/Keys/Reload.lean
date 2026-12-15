/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.ReadKeys

/-! # The same reloaded offset is protected from the actual reset and measured-result writes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open ClassicalRoutines.EllipticCurve

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])

private def retry_window_offset_ref :
    CInputRef (RetryContext base capacity scalarWidth empty)
      (PointEquality.RawPointShape capacity) :=
  .storage (retryRawWrite base capacity scalarWidth empty).toCStorageRef

private lemma retry_offset_read_keys :
    let old := Factory.Prepared.offsetRead base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty
    (retry_window_offset_ref base capacity scalarWidth empty).storageKeys =
      (MeasurementCells.liftInput 2 old (retryPositionsCount scalarWidth)).storageKeys := by
  unfold retry_window_offset_ref
  rw [retryRawWrite_is_original_offset base capacity scalarWidth empty,
    Transport.liftInput_storageKeys]

private lemma retry_reset_keeps_offset_key :
    (retryResetResult base capacity scalarWidth empty).key ∉
      (retry_window_offset_ref base capacity scalarWidth empty).storageKeys := by
  rw [retry_offset_read_keys base capacity scalarWidth empty]
  unfold retryResetResult
  rw [Transport.liftWrite_key]
  let old := Factory.Prepared.offsetRead base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty
  exact MeasurementCells.reference_not_mem_liftInput 2 old (retryPositionsCount scalarWidth) 0

private lemma retry_results_keep_offset_key (position : BitPosition (Nat.add scalarWidth 4)) :
    (retryResult base capacity scalarWidth empty position).key ∉
      (retry_window_offset_ref base capacity scalarWidth empty).storageKeys := by
  rw [retry_offset_read_keys base capacity scalarWidth empty]
  unfold retryResult
  rw [Transport.liftWrite_key]
  let old := Factory.Prepared.offsetRead base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty
  exact retained_results_avoid_lifted_input (Nat.add scalarWidth 4) old position

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
