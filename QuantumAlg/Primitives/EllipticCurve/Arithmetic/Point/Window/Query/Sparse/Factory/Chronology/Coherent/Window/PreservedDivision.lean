/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Division.Separation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Protected.Return
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.StoreAlignment
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.OperandRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Division.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.SelectedStoreRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paid.DivisionRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Division.SelectionOutput

/-! # Each actual measured window returns the same selected offset and every original row input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_bank_partition_blocks divisionInputShape

private def PaidPhaseStores.KeepsRead {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {outcome : Bits active}
    (stores : PaidPhaseStores ports outcome) (original : Store ctx)
    {shape : CShape} (read : CInputRef ctx shape) : Prop :=
  stores.returned.read read = original.read read

private lemma complete_paid_window_read {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {outcome : Bits active}
    (stores : PaidPhaseStores ports outcome) (original : Store ctx)
    {shape : CShape} (read : CInputRef ctx shape)
    (separate : ∀ bit, (ports.output bit).key ∉ read.storageKeys)
    (prior : stores.HasPaidRead original read) : stores.KeepsRead original read :=
  window_unchanged_through_measurement ports original stores.paid stores.returned
    outcome stores.emitted read separate prior

private def PaidWindowKeepsSelectedRead {Entry Outcome : Type} {ctx : RuntimeCtx .quantum}
    {total active : Nat} {ports : Ports ctx total active} {digit : Outcome → Bits active}
    (stores : ∀ (_entry : Entry) (mask : Outcome), PaidPhaseStores ports (digit mask))
    (original : Entry → Store ctx) {shape : CShape} (read : CInputRef ctx shape) : Prop :=
  ∀ entry mask, (stores entry mask).KeepsRead (original entry) read

private lemma all_paid_window_reads_are_retained
    {Entry Outcome : Type} {ctx : RuntimeCtx .quantum}
    {total active : Nat} {ports : Ports ctx total active} {digit : Outcome → Bits active}
    (stores : ∀ (_entry : Entry) (mask : Outcome), PaidPhaseStores ports (digit mask))
    (original : Entry → Store ctx) {shape : CShape} (read : CInputRef ctx shape)
    (separate : ∀ bit, (ports.output bit).key ∉ read.storageKeys)
    (before : ∀ entry mask, (stores entry mask).HasPaidRead (original entry) read) :
    PaidWindowKeepsSelectedRead stores original read := by
  intro entry mask
  exact complete_paid_window_read (stores entry mask) (original entry) read separate
    (before entry mask)

private def paid_window_keeps_record_read {Labels Point : Type} {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active)
    (stores : ∀ (_entry : Store ctx × Labels) (mask : Point × Bits active),
      PaidPhaseStores ports mask.2)
    {shape : CShape} (read : CInputRef ctx shape) : Prop :=
  @PaidWindowKeepsSelectedRead (Store ctx × Labels) (Point × Bits active)
    ctx total active ports Prod.snd stores Prod.fst shape read

private def retained_selected_division_read {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (selection : WindowDivisionSelection bank) :
    CInputRef (RetainedReadoutCtx ctx total) (divisionInputShape capacity) :=
  selected_bank_division_ref (total := total) bank selection

section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low ctx)
  (fit : start + seedActiveWidth high low ≤ total) {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
  [historyFinite : Fintype History]
  (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
    (services.HiddenState × History)) (clear : RetainedReadoutClear bank fit state)

private def ActualWindowKeepsDivisionInputs (selection : WindowDivisionSelection bank) : Prop :=
  let stores := @sparse_paid_phase_stores params capacity rowCount high low total start
    before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear
  let ports := retainedWindowPorts bank total start fit
  let read := retained_selected_division_read (total := total) bank selection
  paid_window_keeps_record_read ports stores read

private lemma actual_window_keeps_original_division_inputs (selection : WindowDivisionSelection
  bank)
    : ActualWindowKeepsDivisionInputs bank fit coordinates services environment spec Reference
      state clear selection := by
  apply all_paid_window_reads_are_retained
  · let avoids := @retained_division_selection_output_free params capacity rowCount high low
      total start ctx bank fit selection
    exact fun bit => (avoids bit).down
  · exact sparse_paid_division_reads bank fit coordinates services environment spec Reference
      state clear selection

end

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
