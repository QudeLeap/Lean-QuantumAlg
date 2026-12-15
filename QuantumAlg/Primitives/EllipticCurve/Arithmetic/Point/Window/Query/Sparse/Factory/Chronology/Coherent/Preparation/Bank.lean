/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Natural
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.BankTable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.TerminalReference

/-! # Pure reference preparation across both actual allocations, paid construction and Seed -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (operator : UnitaryOperator Reference)
  (state : State outer Reference (services.HiddenState × History))

private lemma common_terminal_paid_state_reference_action :
    bank.commonTerminalPaidState services environment Reference
        (state.applyUnitary (fun _ => referenceAction operator)) =
      (bank.commonTerminalPaidState services environment Reference state).applyUnitary
        (fun _ => referenceAction operator) := by
  let table := terminalTableFrame outer capacity high low
  let shapes := Outer.tableShapes capacity (2 ^ (high + low + 1))
  let initial := AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference shapes state
  have push := AllocationSource.terminalStateFrom_reference_unitary (Transport.id outer) rfl
    Reference operator shapes state
  have paid := bank.actual_table_reference_natural table.2 services environment
    Reference operator initial
  exact (congrArg ((bank.commonPaidTableCode services table.2).execute environment Reference)
    push).trans paid

private abbrev SeededBankOutput (History : Type) [Fintype History] :=
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  let Paid := (bank.commonPaidTableCode services table.2).Path
  State feedback.1 Reference (services.HiddenState × ((History × Paid) × Unit))

private def seededBankOutput (state : State outer Reference (services.HiddenState × History)) :
    SeededBankOutput bank services Reference History :=
  let built := bank.commonTerminalPaidState services environment Reference state
  let current := feedbackTerminalInput capacity low Reference built
  Seed.windowSeedState (bankTerminalColumnData bank).physical environment Reference current

private lemma seeded_bank_output_eq_paid :
    seededBankOutput bank services environment Reference state =
      paidBankSeededState bank services environment Reference state := rfl

private lemma paid_bank_seed_reference_action :
    let table := terminalTableFrame outer capacity high low
    let feedback := terminalFeedbackFrame table.1 capacity low
    let input := state.applyUnitary (fun _ => referenceAction (ctx := outer) operator)
    let seeded := seededBankOutput bank services environment Reference state
    seededBankOutput bank services environment Reference input =
      seeded.applyUnitary (fun _ => referenceAction (ctx := feedback.1) operator) := by
  intro table feedbackCtx input seeded
  let built := bank.commonTerminalPaidState services environment Reference state
  let pushed := feedbackTerminalInput capacity low Reference built
  let physical := (bankTerminalColumnData bank).physical
  let seed := Seed.windowSeedState physical (services := services) environment Reference
    (History := History × (bank.commonPaidTableCode services table.2).Path)
  have paid := common_terminal_paid_state_reference_action bank services environment
    Reference operator state
  have feedback := AllocationSource.terminalStateFrom_reference_unitary (Transport.id table.1) rfl
    Reference operator (Sampling.Storage.shapes (.shared capacity) (2 ^ low)) built
  have seedLaw := Seed.windowSeedState_reference_natural physical environment Reference
    operator pushed
  exact (congrArg (fun ready => seed (feedbackTerminalInput capacity low Reference ready))
    paid).trans ((congrArg seed feedback).trans seedLaw)


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
