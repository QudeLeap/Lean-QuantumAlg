/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Workspace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Bank

/-! # Pulling a source effect through the same paid table, feedback cells and Seed -/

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

private lemma paid_terminal_builder_pullback :
    PullsBack (bank.commonTerminalPaidState services environment Reference (History := History)) :=
    by
  let table := terminalTableFrame outer capacity high low
  let shapes := Outer.tableShapes capacity (2 ^ (high + low + 1))
  let code := bank.commonPaidTableCode services table.2
  have allocated := terminal_state_pullback (Transport.id outer) rfl Reference
    (History := services.HiddenState × History) shapes
  have paid := pullsBack_circuit code environment Reference (History := History)
  intro effects
  obtain ⟨inner, later⟩ := paid effects
  obtain ⟨pulled, earlier⟩ := allocated inner
  exact ⟨pulled, fun input => (later
    (AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference shapes input)).trans
      (earlier input)⟩

private lemma seeded_bank_output_pullback :
    PullsBack (seededBankOutput bank services environment Reference (History := History)) := by
  let table := terminalTableFrame outer capacity high low
  let Paid := (bank.commonPaidTableCode services table.2).Path
  let physical := (bankTerminalColumnData bank).physical
  let seed := Seed.code (services := services) physical
  have tableBack := paid_terminal_builder_pullback bank services environment Reference
    (History := History)
  have feedbackBack := terminal_state_pullback (Transport.id table.1) rfl Reference
    (History := services.HiddenState × (History × Paid))
    (Sampling.Storage.shapes (.shared capacity) (2 ^ low))
  have seedBack := pullsBack_circuit seed environment Reference (History := History × Paid)
  intro effects
  obtain ⟨beforeSeed, seedLaw⟩ := seedBack effects
  obtain ⟨beforeFeedback, feedbackLaw⟩ := feedbackBack beforeSeed
  obtain ⟨pulled, tableLaw⟩ := tableBack beforeFeedback
  refine ⟨pulled, fun input => ?_⟩
  let paid := bank.commonTerminalPaidState services environment Reference input
  exact (seedLaw (feedbackTerminalInput capacity low Reference paid)).trans
    ((feedbackLaw paid).trans (tableLaw input))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
