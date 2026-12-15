/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Reads

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program

/-! # Fresh draws write the old offset cell without altering the original caller input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalWorkspace ClassicalRoutines.EllipticCurve
open Sampling.Recovery

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])

private lemma retryOffset_key :
    (retryRawWrite base capacity scalarWidth empty).key =
      (SmallOrder.Prefix.post base scalarWidth).canonicalFreshKey := by
  let post := SmallOrder.Prefix.post base scalarWidth
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let tables := WindowTables.Outer.sharedShapes capacity (2 * (rows + 1))
  let released := OffsetPoint.Runtime.resultRef post capacity
  let extension := RetainedCells.transport (OffsetPoint.Runtime.resultCtx post capacity) tables
  let bankView := Factory.Prepared.transport base capacity scalarWidth rows empty
  let inner : CWriteRef (Factory.Prepared.classicalCtx base capacity scalarWidth rows)
      (PointEquality.RawPointShape capacity) := extension.liftWrite released
  calc
    _ = (retryPreparedOffset base capacity scalarWidth empty).key :=
      (Transport.liftWrite_key _ _).trans (MeasurementCells.liftWrite_key 2 _ _)
    _ = inner.key := Transport.liftWrite_key bankView inner
    _ = released.key := Transport.liftWrite_key extension released
    _ = _ := rfl

private lemma prepared_input_keys {shape : CShape} (input : CInputRef base shape) :
    (originalPreparedRead base capacity scalarWidth empty input).storageKeys =
      (SmallOrder.Prefix.liftInput scalarWidth input).storageKeys := by
  let post := SmallOrder.Prefix.post base scalarWidth
  let read : CInputRef post shape := SmallOrder.Prefix.liftInput scalarWidth input
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let tables := WindowTables.Outer.sharedShapes capacity (2 * (rows + 1))
  let extension := RetainedCells.transport (OffsetPoint.Runtime.resultCtx post capacity) tables
  let bankView := Factory.Prepared.transport base capacity scalarWidth rows empty
  let entered : CInputRef (OffsetPoint.Runtime.resultCtx post capacity) shape :=
    OffsetPoint.Runtime.Preparation.afterOffset read
  let inner : CInputRef (Factory.Prepared.classicalCtx base capacity scalarWidth rows) shape :=
    extension.liftInput entered
  calc
    _ = inner.storageKeys := Transport.liftInput_storageKeys bankView inner
    _ = entered.storageKeys := Transport.liftInput_storageKeys extension entered
    _ = read.storageKeys := CInputRef.storageKeys_underRetained
      read post.canonicalFreshKey (PointEquality.RawPointShape capacity)
      post.canonicalFreshKey_fresh

private lemma retryBorrowed_keys {shape : CShape} (input : CInputRef base shape) :
    (retryBorrowedInput base capacity scalarWidth empty input).storageKeys =
      (SmallOrder.Prefix.liftInput scalarWidth input).storageKeys := by
  let previous := originalRetainedRead base capacity scalarWidth empty input
  let source := originalPreparedRead base capacity scalarWidth empty input
  let transported := retryTransport base capacity scalarWidth empty
  exact (Transport.liftInput_storageKeys transported previous).trans
    ((MeasurementCells.liftInput_storageKeys 2 source (retryPositionsCount scalarWidth)).trans
      (prepared_input_keys base capacity scalarWidth empty input))

private lemma retry_raw_avoids_borrowed {shape : CShape} (input : CInputRef base shape) :
    (retryRawWrite base capacity scalarWidth empty).key ∉
      (retryBorrowedInput base capacity scalarWidth empty input).storageKeys := by
  let post := SmallOrder.Prefix.post base scalarWidth
  let read := SmallOrder.Prefix.liftInput scalarWidth input
  have separate : post.canonicalFreshKey ∉ read.storageKeys :=
    fun present => post.canonicalFreshKey_fresh (CInputRef.storageKeys_subset_context read present)
  rw [retryOffset_key base capacity scalarWidth empty,
    retryBorrowed_keys base capacity scalarWidth empty input]
  exact separate

private lemma retry_load_keeps_valid_input
    {services : ClassicalOracleModel} (environment : (StoredWordInput.model services).Environment)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (witness : Input.Witness capacity scalarWidth) :
    CircuitReadSupport environment (retryBorrowedInput base capacity scalarWidth empty input)
      (Input.valid witness) (retryLoad base capacity scalarWidth empty services input) := by
  let read := retryBorrowedInput base capacity scalarWidth empty input
  have fresh := retry_raw_avoids_borrowed base capacity scalarWidth empty input
  have reset := retry_reset_avoids_input base capacity scalarWidth empty input
  intro Reference History _ state supported
  unfold retryLoad
  exact restart_keeps_borrowed environment read (Input.valid witness) _ _ _ _ _
    witness read _ _ fresh reset Reference state supported supported

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
