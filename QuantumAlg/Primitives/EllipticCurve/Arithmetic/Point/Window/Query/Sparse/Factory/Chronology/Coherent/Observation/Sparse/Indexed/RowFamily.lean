/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paid.Read.Choice

/-! # The genuine measured readback retains a family of chosen paid reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_bank_partition_blocks divisionInputShape

private structure ReturnedPaidReads {Store Row Value : Type}
    (read : Row → Store → Value) (original : Store) where
  returned : Store
  preserved : ∀ row, read row returned = read row original

private def evaluate_paid_read_family {ctx : RuntimeCtx .quantum} {shape : CShape}
    {Row : Type} (read : Row → CInputRef ctx shape) (row : Row) (entry : Store ctx) :
    CShape.Value shape :=
  entry.read (read row)

private def advance_with_returned_paid_reads {Entry Mask Store Row Value : Type}
    {read : Row → Store → Value} {original : Entry → Store}
    (record : ∀ (entry : Entry) (_mask : Mask), ReturnedPaidReads read (original entry))
    {current next : Store → Prop}
    (advance : ∀ first last, current first →
      (∀ row, read row last = read row first) → PLift (next last)) :=
  fun (entry : Entry) (mask : Mask) =>
    let returned := record entry mask
    fun ready => advance (original entry) returned.returned ready returned.preserved

private def retain_paid_rows_in_measured_store
    {Entry Mask Row : Type} {outer : RuntimeCtx .quantum} {shape : CShape}
    {total active : Nat} {ports : Ports outer total active} {digit : Mask → Bits active}
    (before : Entry → Store outer) (select : Row → CInputRef outer shape)
    (store : ∀ (_entry : Entry) (mask : Mask), PaidPhaseStores ports (digit mask))
    (stable : ∀ row, PaidWindowKeepsSelectedRead store before (select row)) :=
  let value := @evaluate_paid_read_family outer shape Row select
  fun (entry : Entry) (mask : Mask) =>
    @ReturnedPaidReads.mk (Store outer) Row (CShape.Value shape) value (before entry)
      (store entry mask).returned (fun row => stable row entry mask)

private def retained_paid_entry_store (ctx : RuntimeCtx .quantum) (total : Nat)
    (services : ClassicalOracleModel) (History : Type) :
    RetainedReadoutEntry ctx total services History → @Store .quantum (RetainedReadoutCtx ctx
      total) :=
  Prod.fst

private def retained_paid_outcome_digit {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx) (total : Nat)
    (services : ClassicalOracleModel) :
    SparsePhaseOutcome bank total services → Bits (seedActiveWidth high low) :=
  Prod.snd

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low ctx)
  (fit : Nat.add start (seedActiveWidth high low) ≤ total)

section Constructor

variable (services : ClassicalOracleModel) {History : Type}

private def retained_paid_readback_constructor {Row : Type}
    (choose : Row → ChosenDivisionRead bank total) :=
  let outer : RuntimeCtx .quantum := @RetainedReadoutCtx ctx total
  let ports := @retainedWindowPorts params capacity rowCount high low ctx bank total start fit
  let active := seedActiveWidth high low
  let Entry := RetainedReadoutEntry ctx total services History
  let Mask := SparsePhaseOutcome bank total services
  let digit := @retained_paid_outcome_digit params capacity rowCount high low ctx bank
    total services
  let original := retained_paid_entry_store ctx total services History
  let read (row : Row) : CInputRef outer (divisionInputShape capacity) := (choose row).retained
  @retain_paid_rows_in_measured_store Entry Mask Row outer (divisionInputShape capacity)
    total active ports digit original read

end Constructor

variable {S : Register}
  (coordinates : S.Index ≃
    (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
  [historyFinite : Fintype History]
  (state : State (RetainedReadoutCtx ctx total) (Register.prod S Reference)
    (Prod services.HiddenState History))
  (clear : RetainedReadoutClear bank fit state)

private def chosen_paid_row_readback {Row : Type} (choose : Row → ChosenDivisionRead bank total) :=
  let certify := @retained_paid_readback_constructor params capacity rowCount high low total
    start ctx bank fit services History Row choose
  let stores := @sparse_paid_phase_stores params capacity rowCount high low total start before
    later ctx bank fit S coordinates services environment spec Reference History historyFinite
    state clear
  let keeps := fun row => @actual_window_keeps_chosen_read params capacity rowCount high low
    total start before later ctx bank fit S coordinates services environment spec Reference
    History historyFinite state clear (choose row)
  certify stores keeps

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
