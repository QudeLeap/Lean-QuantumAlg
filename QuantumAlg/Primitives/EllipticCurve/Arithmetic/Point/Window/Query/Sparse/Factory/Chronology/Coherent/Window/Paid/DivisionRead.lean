/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Division.Separation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.StoreAlignment
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.OperandRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Division.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.SelectedStoreRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Division.At

/-! # The selected paid operands survive the actual arithmetic record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_bank_partition_blocks divisionInputShape

private def PaidPhaseStores.HasPaidRead {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {outcome : Bits active}
    (stores : PaidPhaseStores ports outcome) (original : Store ctx)
    {shape : CShape} (read : CInputRef ctx shape) : Prop :=
  stores.paid.read read = original.read read

private lemma PaidPhaseStores.paid_read_after_bank {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {outcome : Bits active}
    (stores : PaidPhaseStores ports outcome) (original : Store ctx)
    {shape : CShape} (read : CInputRef ctx shape)
    {returned : Store ctx} (same : PLift (stores.paid = returned))
    (bank : PLift (returned.read read = original.read read)) : stores.HasPaidRead original read :=
  (observed_read_after_alignment (selected_store_read read) same.down original bank.down).down

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low ctx)
  (fit : Nat.add start (seedActiveWidth high low) ≤ total) {S : Register}
  (coordinates : S.Index ≃
    (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
  [historyFinite : Fintype History]
  (state : State (RetainedReadoutCtx ctx total) (Register.prod S Reference)
    (Prod services.HiddenState History))
  (clear : RetainedReadoutClear bank fit state)

private def SparsePaidDivisionReads
    (selection : @WindowDivisionSelection params capacity rowCount high low ctx bank) : Prop :=
  let retained := RetainedReadoutCtx ctx total
  let ports := retainedWindowPorts bank total start fit
  let holds := @PaidPhaseStores.HasPaidRead retained total (seedActiveWidth high low) ports
  let read := @selected_bank_division_ref params capacity rowCount high low total ctx bank
    selection
  ∀ (entry : RetainedReadoutEntry ctx total services History)
    (mask : @SparsePhaseOutcome params capacity rowCount high low ctx bank total services),
    let stores := sparse_paid_phase_stores bank fit coordinates services environment
      spec Reference state clear entry mask
    @holds mask.2 stores entry.1 (divisionInputShape capacity) read

private lemma sparse_paid_division_reads
    (selection : @WindowDivisionSelection params capacity rowCount high low ctx bank) :
    SparsePaidDivisionReads bank fit coordinates services environment spec Reference
      state clear selection := by
  intro entry mask
  let read := @selected_bank_division_ref params capacity rowCount high low total ctx bank
    selection
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let bankRead := bank_division_at_actual_record bank fit digits services environment
    spec Reference state clear selection entry mask
  let same := sparse_paid_phase_matches_bank_store bank fit coordinates services environment
    spec Reference state clear entry mask
  let stores := sparse_paid_phase_stores bank fit coordinates services environment
    spec Reference state clear entry mask
  let retained := RetainedReadoutCtx ctx total
  let ports := retainedWindowPorts bank total start fit
  let keep := @PaidPhaseStores.paid_read_after_bank retained total
    (seedActiveWidth high low) ports mask.2
  exact @keep stores entry.1 (divisionInputShape capacity) read _ same bankRead

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
