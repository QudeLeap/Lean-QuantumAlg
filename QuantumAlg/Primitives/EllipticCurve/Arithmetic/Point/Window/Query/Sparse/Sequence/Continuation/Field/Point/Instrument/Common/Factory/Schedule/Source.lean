/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule

/-! # Genuine Seed/H Source fields after an arbitrary bank's actual paid classical prefix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

namespace Query.Sparse.Source

/-- The same real table and feedback execution supply the existing six-field Source descriptor. -/
private def actualBankSeedHSource
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :=
  let table := Sequence.terminalTableFrame outer capacity highRemaining lowWidth
  let tableCode := (Sequence.bankTableData
    (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table.2).runtimeCircuit (model := Call.Control.model services)
  let initial := AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))) state
  let built := tableCode.execute environment Reference initial
  let feedback := Sequence.terminalFeedbackFrame table.1 capacity lowWidth
  let current := AllocationSource.terminalStateFrom (Transport.id table.1) rfl Reference
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)) built
  let column := Sequence.bankColumnData data table.2 feedback.2
  SeedHExecutionSource.ofData column.physical data.stream
    (highRemaining + lowWidth) data.bounded environment current

/-- The original retained reset returns the true input to the same bank Source constructor. -/
private def actualRetainedWindowSeedHSource
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (totalBits start : Nat) (within : start + (highRemaining + lowWidth + 1) ≤ totalBits)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (MeasurementCells.context outer 2 (2 * totalBits + 1)) Reference
      (services.HiddenState × History)) :=
  let active := retainWindowBankData data totalBits
  let reset := retainedWindowReset data totalBits start within services
  let resetState := reset.execute environment Reference state
  actualBankSeedHSource active services environment Reference resetState

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
