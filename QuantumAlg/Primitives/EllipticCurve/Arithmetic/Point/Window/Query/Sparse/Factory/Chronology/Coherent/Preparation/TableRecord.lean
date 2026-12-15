/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Bank
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime.Record

/-! # The real paid table result retains the surrounding exact quantum matrix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

attribute [local instance] Classical.decEq

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)

private def paidChronologicalTableRecord (spec : ModulusSpec capacity) :=
  let table := terminalTableFrame outer capacity high low
  let data := bankTableData (highRemaining := high) (lowWidth := low) bank.frame bank.row table.2
  data.runtimeRecord (model := Call.Control.model services) spec environment

private def paid_chronological_table_record (spec : ModulusSpec capacity)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :=
  let table := terminalTableFrame outer capacity high low
  let shapes := Outer.tableShapes capacity (2 ^ (high + low + 1))
  let source := AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference shapes state
  let data := bankTableData (highRemaining := high) (lowWidth := low) bank.frame bank.row table.2
  PLift.up (data.runtimeCircuit_execute (model := Call.Control.model services)
    spec environment Reference source)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
