/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Reload.Paid
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Rejected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.OffsetDomain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.RetryPlacement

/-! # The true same-bank reload preserves the paid table and adds its fresh legal offset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling Sampling.Recovery ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  {services : ClassicalOracleModel} {Reference : Register}
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

private lemma actual_retry_load_has_legal_offset
    {History : Type} [Fintype History]
    (failed : State (RetryContext base capacity scalarWidth empty)
      Reference (services.HiddenState × History))
    (legal : ReadSupport failed (retryBorrowedInput base capacity scalarWidth empty input)
      (Input.valid witness)) :
    let code := retryLoad base capacity scalarWidth empty services input
    let raw := (retryRawWrite base capacity scalarWidth empty).toCStorageRef
    ReadSupport (code.execute environment Reference failed) (.storage raw)
      (Window.Source.rawOffsetDomain witness) := by
  let bank := retryOwnedBank base capacity scalarWidth empty
  let layout := Factory.Prepared.layout capacity
  let physical := retryPhysicalWires base capacity scalarWidth empty
  let position := actual_retry_offset_placement base capacity scalarWidth empty
  let borrowed := retryBorrowedInput base capacity scalarWidth empty input
  let raw := retryRawWrite base capacity scalarWidth empty
  let scratch := retryResetResult base capacity scalarWidth empty
  exact restart_offset_is_legal environment bank layout physical position.1 position.2.down
    borrowed raw scratch witness failed legal

private lemma prepared_retry_row_from_original_point
    (witness : Input.Witness capacity scalarWidth) (index : WindowIndex (scalarWidth + 4))
    (value : (divisionOperandShape capacity).Value)
    (original : divisionOperandDomain witness.curve
      (signedRowPoint witness (index.stream.val != 0) (originalWindowTableIndex index)) value) :
    divisionOperandDomain witness.curve (originalWindowPoint witness index) value :=
  original_window_factory_point witness index ▸ original

private def actual_paid_rows_from_retry_record
    (witness : Input.Witness capacity scalarWidth)
    (store : Store (RetryContext base capacity scalarWidth empty))
    (rows : ∀ index,
      RetryPaidOperandDomain capacity scalarWidth witness index
        (store.read (retryPaidTableOperand base capacity scalarWidth empty params within odd
          nontrivial index))) :=
  let ctx := RetryContext base capacity scalarWidth empty
  let readAt := @Store.read .quantum ctx (divisionOperandShape capacity) store
  let width := Nat.add scalarWidth 4
  let current (position : ChronologicalPosition scalarWidth) : WindowIndex width :=
    @chronologicalIndex width position
  let affine := @originalWindowPoint capacity scalarWidth width witness
  let classify := @divisionOperandDomain capacity witness.curve
  let observed (position : ChronologicalPosition scalarWidth) :=
    actualRetryPaidOperandRead base capacity scalarWidth empty params within odd nontrivial position
  let indexed (position : ChronologicalPosition scalarWidth) :=
    retryPaidTableOperand base capacity scalarWidth empty params within odd nontrivial
      (current position)
  let domain (position : ChronologicalPosition scalarWidth)
      (read : CInputRef ctx (divisionOperandShape capacity)) : Prop :=
    classify (affine (current position)) (readAt read)
  let compare (position : ChronologicalPosition scalarWidth) :
      indexed position = observed position := rfl
  let build := @prepared_retry_row_from_original_point capacity scalarWidth witness
  let onIndexed (position : ChronologicalPosition scalarWidth) :
      domain position (indexed position) :=
    build (current position) (readAt (indexed position)) (rows (current position))
  let bind (position : ChronologicalPosition scalarWidth) : domain position (observed position) :=
    (congrArg (domain position) (compare position)).mp (onIndexed position)
  @PLift.up (ActualRetryRowsReady base capacity scalarWidth empty params within odd nontrivial
    witness store) bind

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
