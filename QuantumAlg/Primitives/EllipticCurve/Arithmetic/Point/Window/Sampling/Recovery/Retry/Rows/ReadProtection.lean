/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.OperandTransport
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Key.Refs
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # The actual reset and measured result cells are disjoint from paid operand reads. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

open Execution ClassicalWorkspace Window.Source Query.Sparse.Source
open Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma measured_operand_keys_after_retry_transport
    {ctx last : RuntimeCtx .quantum} {width rows : Nat}
    (frame : WindowTables.Outer.Frame ctx width rows) (row : Fin rows) (count : Nat)
    (move : Transport (MeasurementCells.context ctx 2 count) last) :
    (divisionOperands ((frame.transport (windowResultTransport ctx count)).transport move)
      row).storageKeys =
      (MeasurementCells.liftInput 2 (divisionOperands frame row) count).storageKeys := by
  let read := MeasurementCells.liftInput 2 (divisionOperands frame row) count
  have sameRef := division_operands_transport_after_measurement frame row count move
  exact (congrArg CInputRef.storageKeys sameRef).symm.trans
    (Transport.liftInput_storageKeys move read)

private lemma operand_key_equalities {Keys : Type} {actual moved measured retained : Keys}
    (alignment : actual = moved) (lifted : moved = measured) (kept : measured = retained) :
    actual = retained :=
  alignment.trans (lifted.trans kept)

section

private lemma measured_storage_keys_along_read_eq {ctx : RuntimeCtx .quantum}
    {shape : CShape} {first last : CInputRef ctx shape} (count : Nat)
    (same : first = last) :
    (MeasurementCells.liftInput 2 first count).storageKeys =
      (MeasurementCells.liftInput 2 last count).storageKeys :=
  congrArg (fun read : CInputRef ctx shape => (MeasurementCells.liftInput 2 read count).storageKeys)
    same

variable (base : RuntimeCtx .quantum) (w scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ w) (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (position : ChronologicalPosition scalarWidth)

private def preparedRetryOperandRead :
    CInputRef (chronologicalPreparedContext base w scalarWidth empty) (divisionOperandShape w) :=
  let index := Sampling.chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalBankProgramData base w scalarWidth empty params within odd
    nontrivial index
  divisionOperands bank.frame bank.row

private lemma retry_operands_measurement_keys :
    let old := preparedRetryOperandRead base w scalarWidth empty params within odd nontrivial
      position
    let count := retryPositionsCount scalarWidth
    (actualRetryPaidOperandRead base w scalarWidth empty params within odd nontrivial
      position).storageKeys = (MeasurementCells.liftInput 2 old count).storageKeys := by
  intro old count
  let index := @Sampling.chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalBankProgramData base w scalarWidth empty params within odd
    nontrivial index
  let retained := windowResultTransport
    (chronologicalPreparedContext base w scalarWidth empty) count
  let next := retryTransport base w scalarWidth empty
  let frame := bank.frame
  let row := bank.row
  have same : (actualRetryPaidOperandRead base w scalarWidth empty params within odd
      nontrivial position).storageKeys =
        (divisionOperands ((frame.transport retained).transport next) row).storageKeys := rfl
  let lifted := measured_operand_keys_after_retry_transport frame row count next
  have original : divisionOperands frame row = old := rfl
  let preserved := measured_storage_keys_along_read_eq count original
  exact operand_key_equalities same lifted preserved

end

private lemma measurement_key_avoids_old_read {ctx : RuntimeCtx .quantum} {shape : CShape}
    (read : CInputRef ctx shape) (count : Nat) (index : Fin count) :
    (MeasurementCells.reference ctx 2 count index).key ∉ read.storageKeys := by
  have retainedFree := MeasurementCells.reference_not_mem_liftInput 2 read count index
  rwa [MeasurementCells.liftInput_storageKeys] at retainedFree

section

variable (base : RuntimeCtx .quantum) (w scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ w) (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (position : ChronologicalPosition scalarWidth)

private lemma aligned_keys_not_mem
    {actual expected : StorageKey} {keys previous : List StorageKey}
    (sameKey : actual = expected) (sameKeys : keys = previous)
    (free : expected ∉ previous) : actual ∉ keys := by
  cases sameKey
  cases sameKeys
  exact free

private lemma retry_operand_keys_eq_prepared :
    (actualRetryPaidOperandRead base w scalarWidth empty params within odd nontrivial
      position).storageKeys =
    (preparedRetryOperandRead base w scalarWidth empty params within odd nontrivial
      position).storageKeys := by
  let old := preparedRetryOperandRead base w scalarWidth empty params within odd nontrivial position
  let count := retryPositionsCount scalarWidth
  have retained : (actualRetryPaidOperandRead base w scalarWidth empty params within odd
      nontrivial position).storageKeys = (MeasurementCells.liftInput 2 old count).storageKeys :=
    retry_operands_measurement_keys base w scalarWidth empty params within odd nontrivial position
  exact retained.trans (MeasurementCells.liftInput_storageKeys 2 old count)

private lemma retry_reset_storage_identity :
    (retryResetResult base w scalarWidth empty).key =
    (MeasurementCells.reference (chronologicalPreparedContext base w scalarWidth empty) 2
      (retryPositionsCount scalarWidth) 0).key :=
  Transport.liftWrite_key (retryTransport base w scalarWidth empty) _

private lemma retry_operands_reset_free :
    (retryResetResult base w scalarWidth empty).key ∉
      (actualRetryPaidOperandRead base w scalarWidth empty params within odd nontrivial
        position).storageKeys := by
  let old := preparedRetryOperandRead base w scalarWidth empty params within odd nontrivial position
  let free := @measurement_key_avoids_old_read
    (chronologicalPreparedContext base w scalarWidth empty) (divisionOperandShape w)
    old (retryPositionsCount scalarWidth) 0
  exact aligned_keys_not_mem (retry_reset_storage_identity base w scalarWidth empty)
    (retry_operand_keys_eq_prepared base w scalarWidth empty params within odd nontrivial position)
    free

private lemma result_key_avoids_old_read {ctx : RuntimeCtx .quantum} {shape : CShape}
    (read : CInputRef ctx shape) (total : Nat) (position : BitPosition total) :
    (retainedWindowResults ctx total position).key ∉ read.storageKeys := by
  exact measurement_key_avoids_old_read read (2 * total + 1) (windowResultIndex total position)

private lemma retry_result_storage_identity (outcome : BitPosition (Nat.add scalarWidth 4)) :
    (retryResult base w scalarWidth empty outcome).key =
    (retainedWindowResults (chronologicalPreparedContext base w scalarWidth empty)
      (Nat.add scalarWidth 4) outcome).key :=
  Transport.liftWrite_key (retryTransport base w scalarWidth empty) _

private lemma retry_operands_outcomes_free (outcome : BitPosition (Nat.add scalarWidth 4)) :
    (retryResult base w scalarWidth empty outcome).key ∉
      (actualRetryPaidOperandRead base w scalarWidth empty params within odd nontrivial
        position).storageKeys := by
  let old := preparedRetryOperandRead base w scalarWidth empty params within odd nontrivial position
  let free := @result_key_avoids_old_read (chronologicalPreparedContext base w scalarWidth empty)
    (divisionOperandShape w) old (Nat.add scalarWidth 4) outcome
  exact aligned_keys_not_mem (retry_result_storage_identity base w scalarWidth empty outcome)
    (retry_operand_keys_eq_prepared base w scalarWidth empty params within odd nontrivial position)
    free

end


end
end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
