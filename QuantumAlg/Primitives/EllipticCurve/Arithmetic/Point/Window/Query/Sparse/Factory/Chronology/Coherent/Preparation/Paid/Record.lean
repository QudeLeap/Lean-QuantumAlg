/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.TableRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.WorkspaceRecord

/-! # Actual paid table and feedback allocations on a fixed complete pure record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

attribute [local instance] Classical.decEq

private lemma mapped_workspace_pure_record {C D : Type} [Fintype C] [Fintype D]
    {R : Register} {decision : DecidableEq D} {initial : ExecutionState C R}
    {returned : ExecutionState D R} {record : C → D}
    (actual : returned = @ExecutionState.mapClassical C D _ _ R decision initial record)
    {entry : C} {density : DensityOperator R}
    (source : initial = MeasurementCells.retainedSingleton entry density) :
    returned = MeasurementCells.retainedSingleton (record entry) density :=
  actual.trans ((congrArg
    (fun input => @ExecutionState.mapClassical C D _ _ R decision input record) source).trans
    (MeasurementCells.map_retained_singleton entry density record))

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)

private def paid_table_pure_record (spec : ModulusSpec capacity) (Reference : Register)
    {History : Type} [Fintype History]
    (original : Store outer × (services.HiddenState × History))
    (basis : (outer.register.prod Reference).Index) :=
  let table := terminalTableFrame outer capacity high low
  let shapes := Outer.tableShapes capacity (2 ^ (high + low + 1))
  let builder := bank.commonPaidTableCode services table.2
  let originalState := MeasurementCells.retainedSingleton original
    (DensityOperator.ofPure (NormalizedVector.ket basis))
  let paid := (paid_chronological_table_record bank services environment spec
    Reference originalState).down
  let allocate := AllocationSource.terminal_workspace_pure_record (Transport.id outer) rfl
    Reference shapes original basis
  let returned := mapped_workspace_pure_record paid allocate
  let execute : bank.commonTerminalPaidState services environment Reference originalState =
      builder.execute environment Reference
        (AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
          shapes originalState) := rfl
  PLift.up (execute.trans returned)

private def feedback_terminal_pure_record {table : RuntimeCtx .quantum}
    (capacity low : Nat) (Reference : Register) {Record : Type} [Fintype Record]
    (original : Store table × Record) (basis : (table.register.prod Reference).Index) :=
  let shapes := Sampling.Storage.shapes (.shared capacity) (2 ^ low)
  let input := MeasurementCells.retainedSingleton original
    (DensityOperator.ofPure (NormalizedVector.ket basis))
  let pushed := AllocationSource.terminal_workspace_pure_record (Transport.id table) rfl
    Reference shapes original basis
  let execute : feedbackTerminalInput capacity low Reference input =
      AllocationSource.terminalStateFrom (Transport.id table) rfl Reference shapes input := rfl
  PLift.up (execute.trans pushed)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
