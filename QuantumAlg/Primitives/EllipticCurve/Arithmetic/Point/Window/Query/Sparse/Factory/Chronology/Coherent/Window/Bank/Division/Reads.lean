/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.OperandRead

/-! # A fixed paid row is a named input of the same recorded physical bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open ClassicalAlgorithms.Modular QuantumFourierTransform.Semiclassical.Window

noncomputable section

private structure WindowDivisionSelection {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx) where
  offset : CInputRef ctx (PointEquality.RawPointShape capacity)
  row : Fin rowCount
  free : FrameOffsetProtected bank.frame offset

private def selected_bank_division_ref {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (selection : WindowDivisionSelection bank) :
    CInputRef (RetainedReadoutCtx ctx total) (divisionInputShape capacity) :=
  retainedStableDivisionInput bank.frame total selection.offset selection.row

section Bank

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low total start : Nat} {ctx : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low ctx)
  (fit : start + seedActiveWidth high low ≤ total) {S Rest : Register}
  (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)

variable {History : Type} [historyFinite : Fintype History]
  (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
    (services.HiddenState × History))
  (clear : RetainedReadoutClear bank fit state)

private def fixed_retained_bank_division_preservation
    (selection : WindowDivisionSelection bank) :=
  let care := @retained_bank_keeps_original_division_read params capacity rowCount high low total
    start ctx bank fit S Rest partition services environment spec Reference History
    historyFinite state clear
  PLift.up (care selection.offset selection.row selection.free)

end Bank

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
