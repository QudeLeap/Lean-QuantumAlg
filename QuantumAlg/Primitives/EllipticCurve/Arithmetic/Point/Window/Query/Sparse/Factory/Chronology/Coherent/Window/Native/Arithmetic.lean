/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Point.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.JoinAction

/-! # The actual arithmetic column is drawn from the same original paid head record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def native_arithmetic_action_in_paid_head
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let table := terminalTableFrame outer capacity high low
  let columns := bankTerminalColumnData bank
  let InputHistory := History × (actualWindowResetCode ports scratch services).Path
  let Paid := (bank.commonPaidTableCode services table.2).Path
  let head := actual_supported_fed_head_operator bank ports scratch partition services environment
    spec Reference state clear
  let Ref := S.prod Reference
  fun (entry : Store outer × (services.HiddenState × History)) =>
    let body := original_arithmetic_column_for_loaded_row (scalarWidth := scalarWidth) columns
      environment Ref (History := InputHistory × Paid) head.output (head.record entry)
    body

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
