/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.GeometryAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Row.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.RowProof

/-! # The real retry head consumes the original retained row on its exact entry Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open Sampling (chronologicalIndex windowSourceWidth windowSourceStart windowSourceLater)
open Query.Sparse.Sequence (BankScopeProgramData bankTerminalColumnData)
open ClassicalRoutines.EllipticCurve.PointEquality (RawPointShape)
open ClassicalRoutines.EllipticCurve.SmallOrder.Preparation (windowBaseCount)
open ClassicalRoutines.EllipticCurve.WindowTables.TableFrame (TableValue)
open QuantumFourierTransform.Semiclassical.Window (Ports)

noncomputable section

section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low total scalarWidth baseCount : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
  {S Rest : Register}
  (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (witness : ClassicalRoutines.EllipticCurve.Input.Witness capacity scalarWidth)
  (selection : PaidHeadRowSelection (baseCount := baseCount) bank scratch witness)
  (Reference : Register) {History : Type} [historyFinite : Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))
  (clear : LivePaidHeadZero ports state) (entry : PaidHeadInputRecord outer services History)

/-- Row admissibility certifies the selected table row in the actual head record. -/
private def PaidHeadActualEntryRow : Type :=
  let point := Window.Source.signedRowPoint witness selection.second selection.index
  let read := divisionInputs bank.frame selection.offset bank.row
  let head := @actual_supported_fed_head_operator params capacity rowCount high low total outer
    bank ports scratch S Rest partition services environment witness.curve.field Reference
    History historyFinite state clear
  divisionInputDomain witness point (entry.1.read read) →
    PLift (TableValue witness.curve (bankTerminalColumnData bank).table point
      (head.record entry).1)

private def paid_head_actual_entry_row :
    @PaidHeadActualEntryRow params capacity rowCount high low total scalarWidth baseCount
      outer bank ports scratch S Rest partition services environment witness selection Reference
      History historyFinite state clear entry :=
  @actual_head_paid_row_value params capacity rowCount high low total scalarWidth baseCount
    outer bank ports scratch S Rest partition services environment witness selection Reference
    History historyFinite state clear entry

end

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def retry_window_offset_ref :
    CInputRef (RetryContext base capacity scalarWidth empty)
      (RawPointShape capacity) :=
  .storage (retryRawWrite base capacity scalarWidth empty).toCStorageRef

private def retry_window_division_read (position : ChronologicalPosition scalarWidth) :
    CInputRef (RetryContext base capacity scalarWidth empty) (divisionInputShape capacity) :=
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let offset := retry_window_offset_ref base capacity scalarWidth empty
  divisionInputs bank.frame offset bank.row

private def RetryHeadDivisionReadFree (position : ChronologicalPosition scalarWidth) : Prop :=
  let read := retry_window_division_read base capacity scalarWidth empty params within odd
    nontrivial position
  (retryResetResult base capacity scalarWidth empty).key ∉ read.storageKeys

variable (data : OriginalAffineColumnInputs params capacity scalarWidth)

private def chosen_retry_head_row
    (free : RetryHeadDivisionReadFree base capacity scalarWidth empty params within odd
      nontrivial data.position) :=
  let total := Nat.add scalarWidth 4
  let position := data.position
  let index := chronologicalIndex total position
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := retryResetResult base capacity scalarWidth empty
  let offset := retry_window_offset_ref base capacity scalarWidth empty
  let stream := @chronologicalSecond scalarWidth position
  let row := @chronologicalTableIndex scalarWidth position
  let count := windowBaseCount scalarWidth
  let ctx := RetryContext base capacity scalarWidth empty
  @PaidHeadRowSelection.mk params capacity (Nat.mul 2 (Nat.succ count))
    (index.queryHighRemaining capacity) (index.queryLowWidth capacity) scalarWidth count
    ctx bank scratch data.witness data.large stream row offset free

private def retry_affine_head_partition (position : ChronologicalPosition scalarWidth) :=
  let total := Nat.add scalarWidth 4
  let active := windowSourceWidth capacity position
  let coordinates := @chronologicalCutCoordinates total capacity position
  sourceSegmentPartition (S := PairedWindowSource total) (before := windowSourceStart position)
    (active := active) (later := windowSourceLater position) coordinates

private def retry_affine_head_zero
    (position : ChronologicalPosition scalarWidth)
    (services : ClassicalOracleModel) (Reference : Register)
    {History : Type} [Fintype History]
    (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
    (clear : RetryPairedWindowClear base capacity scalarWidth empty params within odd
      nontrivial position services Reference state) :=
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  PLift.up (show LivePaidHeadZero ports state from clear)

/-- The original input's exact chronological position. -/
private def retry_head_row_position : ChronologicalPosition scalarWidth :=
  @OriginalAffineColumnInputs.position params capacity scalarWidth data

private def RetryHeadRowSelectionAt (position : ChronologicalPosition scalarWidth)
    (witness : ClassicalRoutines.EllipticCurve.Input.Witness capacity scalarWidth) : Type :=
  let index := @chronologicalIndex (Nat.add scalarWidth 4) position
  let count : Nat := windowBaseCount scalarWidth
  let bank := @retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := @retryResetResult base capacity scalarWidth empty
  @PaidHeadRowSelection params capacity (Nat.mul 2 (Nat.succ count))
    (index.queryHighRemaining capacity) (index.queryLowWidth capacity) scalarWidth count
    (RetryContext base capacity scalarWidth empty) bank scratch witness

/-- The actual row selected for the original input's bank and witness. -/
private def retry_head_row_selection
    (free : RetryHeadDivisionReadFree base capacity scalarWidth empty params within odd
      nontrivial (retry_head_row_position (capacity := capacity) (scalarWidth := scalarWidth)
        (params := params) (data := data))) :
    @RetryHeadRowSelectionAt base capacity scalarWidth empty params within odd nontrivial
      (retry_head_row_position (capacity := capacity) (scalarWidth := scalarWidth)
        (params := params) (data := data))
      (@OriginalAffineColumnInputs.witness params capacity scalarWidth data) :=
  @chosen_retry_head_row base capacity scalarWidth empty params within odd nontrivial data free

private def retry_head_saved_register (position : ChronologicalPosition scalarWidth) :
    Register :=
  let total := Nat.add scalarWidth 4
  let before := @Sampling.windowSourceStart total position
  let later := @Sampling.windowSourceLater total position
  sourceSavedRegister before later

/-- Fix the actual row law at the original cut before opening the state and entry. -/
private def retry_head_row_at_fixed_geometry
    (position : ChronologicalPosition scalarWidth)
    (witness : ClassicalRoutines.EllipticCurve.Input.Witness capacity scalarWidth)
    (selection : @RetryHeadRowSelectionAt base capacity scalarWidth empty params within odd
      nontrivial position witness)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) :=
  let total : Nat := Nat.add scalarWidth 4
  let count : Nat := windowBaseCount scalarWidth
  let outer := RetryContext base capacity scalarWidth empty
  let bank := @retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := @retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := @retryResetResult base capacity scalarWidth empty
  let partition := @retry_affine_head_partition capacity scalarWidth position
  let rest := @retry_head_saved_register scalarWidth position
  let atBank := @paid_head_actual_entry_row params capacity _ _ _ total scalarWidth count outer bank
  @atBank ports scratch (PairedWindowSource total) rest partition services environment
    witness selection Reference

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : RetryPairedWindowClear base capacity scalarWidth empty params within odd nontrivial
    data.position services Reference state)

private def recorded_retry_head_row
    (free : RetryHeadDivisionReadFree base capacity scalarWidth empty params within odd
      nontrivial data.position)
    (entry : PaidHeadInputRecord (RetryContext base capacity scalarWidth empty) services History) :=
  let position : ChronologicalPosition scalarWidth :=
    retry_head_row_position (capacity := capacity) (scalarWidth := scalarWidth)
      (params := params) (data := data)
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let selection := @retry_head_row_selection base capacity scalarWidth empty params within odd
    nontrivial data free
  let placed := @retry_head_row_at_fixed_geometry base capacity scalarWidth empty params within
    odd nontrivial position witness selection services environment Reference
  let supported := @retry_affine_head_zero base capacity scalarWidth empty params within odd
    nontrivial position services Reference History historyFinite state clear
  @placed History historyFinite state supported.down entry

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
