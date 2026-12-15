/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Division.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.ResultReads

/-! # The protected paid operands at each actual measured bank outcome -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def bank_division_at_actual_record
    {params : Arithmetic.Sparse.Parameters}
    {capacity count high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity count high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state) (chosen : WindowDivisionSelection bank)
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) :=
  let offset := @WindowDivisionSelection.offset params capacity count high low ctx bank chosen
  let row := @WindowDivisionSelection.row params capacity count high low ctx bank chosen
  let free := @WindowDivisionSelection.free params capacity count high low ctx bank chosen
  let checked := @retained_bank_keeps_original_division_read params capacity count high low total
    start ctx bank fit S Rest partition services environment spec Reference History historyFinite
    state clear offset row free
  PLift.up (checked entry mask.1)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
