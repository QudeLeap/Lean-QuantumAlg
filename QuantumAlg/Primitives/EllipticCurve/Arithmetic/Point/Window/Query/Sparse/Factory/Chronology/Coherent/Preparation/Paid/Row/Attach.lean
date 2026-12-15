/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Row.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Row.Record

/-! # The selected Point receives the same paid row held in its actual head record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma actual_paid_table_bound {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer) :
    Nat.succ (Nat.add high low) ≤ 16 :=
  Nat.succ_le_succ bank.bounded

private def paid_row_builder_at_head {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low scalarWidth baseCount : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (second : Bool) (index : Fin (baseCount + 1)) :=
  let bound := actual_paid_table_bound bank
  let frame := terminalTableFrame outer capacity high low
  let table := bankTableData (highRemaining := high) (lowWidth := low) bank.frame bank.row frame.2
  selected_paid_feedback_row (model := Call.Control.model services)
    witness large bound second index table environment

private def selected_head_record_has_paid_row
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total scalarWidth baseCount : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (second : Bool) (index : Fin (baseCount + 1))
    (offset : CInputRef outer (PointEquality.RawPointShape capacity))
    (scratchFree : scratch.key ∉ (divisionInputs bank.frame offset bank.row).storageKeys)
    (original : Store outer) (hiddenState : services.HiddenState)
    (valid : divisionInputDomain witness (signedRowPoint witness second index)
      (original.read (divisionInputs bank.frame offset bank.row))) :=
  let point := signedRowPoint witness second index
  let build := paid_row_builder_at_head bank services environment witness large second index
  let prepared := resetTableStore (capacity := capacity) (high := high) (low := low)
    ports scratch services original
  let actualInput := (actual_paid_row_input bank ports scratch services witness point offset
    scratchFree original valid).down
  build prepared hiddenState actualInput.2 (headFeedbackShapes capacity low)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
