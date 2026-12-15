/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Work
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.ReadKeys
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Common.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ResultReads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RecordKeys

/-! # Transport the original result-cell separation to the current paid work frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Sampling Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma key_separation_of_same_lists {beforeWork afterWork beforeRead afterRead :
    List StorageKey} (work : afterWork = beforeWork) (read : afterRead = beforeRead)
    (free : KeysSeparated beforeWork beforeRead) : KeysSeparated afterWork afterRead := by
  rw [work, read]
  exact free

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def original_paid_work_frame (index : WindowIndex (scalarWidth + 4)) :=
  let old := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  (retainWindowBankData old (scalarWidth + 4)).frame

private def retry_paid_work_frame (index : WindowIndex (scalarWidth + 4)) :=
  (retryWindowData base capacity scalarWidth empty params within odd nontrivial index).frame

private lemma retry_paid_work_frame_transport (index : WindowIndex (scalarWidth + 4)) :
    let before := original_paid_work_frame base capacity scalarWidth empty params within odd
      nontrivial index
    let after := retry_paid_work_frame base capacity scalarWidth empty params within odd
      nontrivial index
    after = before.transport (retryTransport base capacity scalarWidth empty) :=
  rfl

private lemma original_retry_work_keys (index : WindowIndex (scalarWidth + 4)) :
    let before := original_paid_work_frame base capacity scalarWidth empty params within odd
      nontrivial index
    let after := retry_paid_work_frame base capacity scalarWidth empty params within odd
      nontrivial index
    after.workKeys = before.workKeys := by
  let before := original_paid_work_frame base capacity scalarWidth empty params within odd
    nontrivial index
  let lift := retryTransport base capacity scalarWidth empty
  let same := retry_paid_work_frame_transport base capacity scalarWidth empty params within odd
    nontrivial index
  exact (congrArg WindowTables.Outer.Frame.workKeys same).trans
    (WindowTables.Outer.Frame.workKeys_transport before lift)

private lemma lifted_result_cell_storage_keys {prior current : RuntimeCtx .quantum}
    (lift : Transport prior current) (cell : CWriteRef prior (.finite 2)) :
    (CInputRef.storage (lift.liftWrite cell).toCStorageRef).storageKeys =
      (CInputRef.storage cell.toCStorageRef).storageKeys :=
  Transport.liftInput_storageKeys lift (.storage cell.toCStorageRef)

private def OriginalRetryResultKeys (cell : BitPosition (scalarWidth + 4)) : Prop :=
  let prepared := chronologicalPreparedContext base capacity scalarWidth empty
  let old := CInputRef.storage (retainedWindowResults prepared (scalarWidth + 4)
    cell).toCStorageRef
  (retry_result_read base capacity scalarWidth empty cell).storageKeys = old.storageKeys

private lemma original_retry_result_keys (cell : BitPosition (scalarWidth + 4)) :
    OriginalRetryResultKeys base capacity scalarWidth empty cell :=
  let prepared := chronologicalPreparedContext base capacity scalarWidth empty
  let lift := retryTransport base capacity scalarWidth empty
  let old := @retainedWindowResults prepared _ cell
  lifted_result_cell_storage_keys lift old

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
