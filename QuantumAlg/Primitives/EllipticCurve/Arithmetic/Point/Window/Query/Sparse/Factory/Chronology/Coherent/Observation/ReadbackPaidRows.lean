/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.RowFamily
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ReadbackReturnFamily
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Following.Choice
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Following.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At

/-! # Paid row reads are transported by the actual readback equation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def rows_from_measured_readback {Store Row Value : Type}
    (read : Row → Store → Value) (before : Store) {measured readback : Store}
    (actual : measured = readback) (preserved : ∀ row, read row readback = read row before) :
    ReturnedPaidReads read before :=
  let law (row : Row) : read row measured = read row before :=
    (congrArg (read row) actual).trans (preserved row)
  @ReturnedPaidReads.mk Store Row Value read before measured law

private abbrev RetainedReadbackPaidRowState {ctx : RuntimeCtx .quantum}
    (total : Nat) (S Reference : Register) (services : ClassicalOracleModel) (History : Type)
    [Fintype History] : Type :=
  State (RetainedReadoutCtx ctx total) (Register.prod S Reference)
    (services.HiddenState × History)

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rows high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rows high low ctx)
  (fit : start + seedActiveWidth high low ≤ total) {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
  [historyFinite : Fintype History]
  (state : @RetainedReadbackPaidRowState ctx total S Reference services History historyFinite)
  (clear : RetainedReadoutClear bank fit state)

private def chosen_rows_from_actual_readback {Row : Type}
    (choose : Row → ChosenDivisionRead bank total) :=
  let outer := RetainedReadoutCtx ctx total
  let selected (row : Row) : CInputRef outer (divisionInputShape capacity) := (choose row).retained
  let read := @evaluate_paid_read_family outer (divisionInputShape capacity) Row selected
  let startStore := retained_paid_entry_store ctx total services History
  let same := @phase_readback_return_family params capacity rows high low total start before
    later ctx bank fit S coordinates services environment spec Reference History historyFinite
    state clear
  let kept := fun row => @actual_window_keeps_chosen_read params capacity rows high low total start
    before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear (choose row)
  fun entry mask =>
    rows_from_measured_readback read (startStore entry) (same entry mask)
      (fun row => kept row entry mask)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
