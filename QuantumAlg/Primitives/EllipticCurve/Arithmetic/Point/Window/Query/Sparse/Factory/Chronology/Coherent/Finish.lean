/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary.Hadamard.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Suffix.Saved
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Preparation.Bank.Future

/-! # The fixed sparse suffix starting after the original Seed and its single operator -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace QuantumFourierTransform.Semiclassical.Window.Source
open Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private def finishCommonColumn
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (rotated : State ctx Reference (services.HiddenState × (History × Unit))) :
    State ctx Reference
      (services.HiddenState × (History × (column.commonChainCode (services := services)).Path)) :=
  let suffix := column.commonChainAfterHCode (services := services)
  let shape := column.common_chain_seed_h_tail_operational (services := services)
  (suffix.execute environment Reference rotated).mapHistory (fun history => (history.1,
    (history.2.1.1, shape.path.symm (history.2.1.2, ((), history.2.2)))))

private lemma finishCommonColumn_boundary
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register) (operator : UnitaryOperator (ctx.register.prod Reference))
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    finishCommonColumn column environment Reference
      ((Seed.windowSeedState column.physical environment Reference state).applyUnitary
        (fun _ => operator)) =
      column.common_chain_boundary_run environment Reference operator state := rfl

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]

private def finishBankFromChild (child :
    let table := terminalTableFrame outer capacity high low
    let feedback := terminalFeedbackFrame table.1 capacity low
    let column := bankTerminalColumnData bank
    State feedback.1 Reference
      (services.HiddenState × ((History × (bank.commonPaidTableCode services table.2).Path) ×
        (column.commonChainCode (services := services)).Path))) :
    State outer Reference (services.HiddenState × (History × (bank.commonCode services).Path)) :=
  let table := terminalTableFrame outer capacity high low
  let same := bank.common_feedback_terminal_path services table.2
  let terminal := State.mapHistory child
    (fun record => (record.1, (record.2.1, cast same.symm record.2.2)))
  let returned := bank.commonFeedbackRelease services table.2 Reference terminal
  bank.commonTableFinishFromFeedback services Reference returned

private def finishCommonBank (rotated :
    let table := terminalTableFrame outer capacity high low
    let feedback := terminalFeedbackFrame table.1 capacity low
    State feedback.1 Reference
      (services.HiddenState × ((History × (bank.commonPaidTableCode services table.2).Path) ×
        Unit))) :
    State outer Reference (services.HiddenState × (History × (bank.commonCode services).Path)) :=
  let column := bankTerminalColumnData bank
  let child := finishCommonColumn column environment Reference rotated
  finishBankFromChild bank services Reference child

private lemma finishCommonBank_native
    (state : State outer Reference (services.HiddenState × History)) :
    let seeded := paidBankSeededState bank services environment Reference state
    let native := (bankTerminalColumnData bank).commonChainNativeDigitOperator
      (services := services) environment Reference
    finishCommonBank bank services environment Reference
      (seeded.applyUnitary (fun _ => native)) =
      (bank.commonCode services).execute environment Reference state := by
  intro seeded native
  have trace := bank.common_boundary_run_native services environment Reference state
  exact trace

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
