/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Reset.Record.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.RecordFlow
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder.Blocks

/-! # The paid row reads the original loaded operand tuple through reset and allocation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def resetTableStore {capacity high low total : Nat} {outer : RuntimeCtx .quantum}
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    (services : ClassicalOracleModel) (original : Store outer) :=
  let shapes := headTableShapes capacity high low
  let before := (chronologicalZeroResetRecord ports scratch services original).1
  terminalWorkspaceStore (Transport.id outer) rfl shapes before

private def actual_paid_row_input {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) (services : ClassicalOracleModel)
    (witness : Input.Witness capacity scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (offset : CInputRef outer (PointEquality.RawPointShape capacity))
    (scratchFree : scratch.key ∉ (divisionInputs bank.frame offset bank.row).storageKeys)
    (original : Store outer)
    (valid : divisionInputDomain witness point
      (original.read (divisionInputs bank.frame offset bank.row))) :=
  let shapes := headTableShapes capacity high low
  let frame := terminalFrameFrom (Transport.id outer) rfl shapes
  let before := (chronologicalZeroResetRecord ports scratch services original).1
  let entered := resetTableStore (capacity := capacity) ports scratch services original
  let observed := divisionInputs bank.frame offset bank.row
  let reset := chronological_zero_record_read ports scratch services observed scratchFree
    original
  let allocated := terminal_workspace_push_read (Transport.id outer) rfl observed shapes before
  let equal := allocated.trans ((congrArg (Store.read before)
    (Transport.liftInput_id observed)).trans reset)
  let observedDomain := (congrArg (divisionInputDomain witness point) equal).mpr valid
  PLift.up (allocated_builder_input_domain witness point bank.frame frame.2.transport
    frame.2.cells frame.2.distinct frame.2.separated bank.row offset entered observedDomain)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
