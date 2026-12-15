/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.ReadoutTrace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReadbackPaidRows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CertProjections

/-! # The retyped native outcome retains every paid row on its actual return -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks raw_fed_bank_partition_blocks
  retype_raw_fed_aligned_kernel

private abbrev RetainedAlignedReadbackStore (ctx : RuntimeCtx .quantum) (total : Nat) :=
  Store (RetainedReadoutCtx ctx total)

private def retagged_readback_store {Store : Type} {actual raw : Store}
    (_ : PLift (actual = raw)) : Store :=
  actual

private structure PaidReadbackReturn {Store Row Value : Type}
    (read : Row → Store → Value) (before raw : Store) where
  readback : Store
  returned : raw = readback
  kept : ∀ row, read row readback = read row before

private abbrev retag_paid_readback_certificate {Store Row Value : Type}
    {read : Row → Store → Value} {before tagged raw : Store}
    (projected : tagged = raw) (readback : PaidReadbackReturn read before raw) :
    ReturnedPaidReads read before :=
  rows_from_measured_readback read before (projected.trans readback.returned) readback.kept

private def retained_aligned_paid_read {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx) (total : Nat)
    {Row : Type} (choose : Row → ChosenDivisionRead bank total) :=
  let outer := RetainedReadoutCtx ctx total
  let selected (row : Row) : CInputRef outer (divisionInputShape capacity) :=
    (choose row).retained
  @evaluate_paid_read_family outer (divisionInputShape capacity) Row selected

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    {last : Circuit (Call.Control.model services) (RetainedReadoutCtx ctx total)
      (RetainedReadoutCtx ctx total) true}
    (same : (rawFedSourceHead (retainWindowBankData bank total)
      (retainedWindowPorts bank total start fit) (retained_readout_scratch ctx total)
      coordinates services environment Reference).code = last)

private def aligned_readback_projections :=
  let outer := RetainedReadoutCtx ctx total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let retained := retainWindowBankData bank total
  @raw_fed_aligned_projections params capacity rowCount high low total before
    later outer retained ports scratch S coordinates services environment spec Reference
    History historyFinite state clear last same

private def chosen_readback_certificate_at {Row : Type}
    (choose : Row → ChosenDivisionRead bank total)
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) :=
  let read := @retained_aligned_paid_read params capacity rowCount high low ctx bank total Row
    choose
  let sameReturn := @phase_readback_return_family params capacity rowCount high low total start
    before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear
  let kept (row : Row) := @actual_window_keeps_chosen_read params capacity rowCount high low
    total start before later ctx bank fit S coordinates services environment spec Reference
    History historyFinite state clear (choose row)
  let pack := @PaidReadbackReturn.mk (RetainedAlignedReadbackStore ctx total) Row _ read entry.1
  @pack _ _ (sameReturn entry mask) (fun row => kept row entry mask)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
