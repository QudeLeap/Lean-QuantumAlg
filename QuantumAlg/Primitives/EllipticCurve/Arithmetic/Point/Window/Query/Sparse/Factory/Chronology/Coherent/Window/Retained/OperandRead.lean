/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Division.Separation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.Writes

/-! # The actual retained point record keeps each paid input row through the scoped bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open ClassicalAlgorithms.Modular QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def FrameOffsetProtected {ctx : RuntimeCtx .quantum} {capacity rowCount : Nat}
    (frame : Outer.Frame ctx capacity rowCount)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity)) : Prop :=
  ∀ key : StorageKey, key ∈ frame.workKeys → key ∉ offset.storageKeys

private abbrev retainedStableDivisionInput {ctx : RuntimeCtx .quantum}
    {capacity rowCount : Nat} (frame : Outer.Frame ctx capacity rowCount) (total : Nat)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity)) (row : Fin rowCount) :
    CInputRef (RetainedReadoutCtx ctx total) (divisionInputShape capacity) :=
  MeasurementCells.liftInput 2 (divisionInputs frame offset row) (2 * total + 1)

private def RetainedDivisionRecordRead {params : Arithmetic.Sparse.Parameters}
    {capacity high low rowCount total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (read : CInputRef (RetainedReadoutCtx ctx total) (divisionInputShape capacity)) : Prop :=
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let point := raw_fed_bank_partition_blocks retained ports scratch partition services
    environment spec Reference state clear
  ∀ entry outcome, (point.record entry outcome).1.read read = entry.1.read read

private lemma retained_bank_keeps_original_division_read {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity)) (row : Fin rowCount)
    (offsetFree : FrameOffsetProtected bank.frame offset) :
    RetainedDivisionRecordRead bank fit partition services environment spec Reference
      state clear (retainedStableDivisionInput bank.frame total offset row) := by
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let read := retainedStableDivisionInput bank.frame total offset row
  let preserve := original_bank_keeps_read retained ports scratch partition services environment
    spec Reference state clear (shape := divisionInputShape capacity) read
  let scratchFree := retained_division_scratch_avoids_read bank.frame offset row total
  let workFree := retained_division_read_avoids_work bank total offset row offsetFree
  let table := terminalTableFrame (RetainedReadoutCtx ctx total) capacity high low
  let feedbackFree := feedback_scope_ports_free retained (table.2.transport.liftInput read)
  let point := raw_fed_bank_partition_blocks retained ports scratch partition services
    environment spec Reference state clear
  let old (entry : RetainedReadoutEntry ctx total services History) := entry.1.read read
  let observed (entry : RetainedReadoutEntry ctx total services History) outcome :=
    (point.record entry outcome).1.read read
  exact separated_record_reads old observed preserve scratchFree
    (fun key written => (workFree key written).down) feedbackFree

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
