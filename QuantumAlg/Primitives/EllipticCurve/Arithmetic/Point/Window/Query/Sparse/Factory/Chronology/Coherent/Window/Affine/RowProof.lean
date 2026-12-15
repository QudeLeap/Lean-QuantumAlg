/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Point.ColumnAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Bank

/-! # Original affine row certification through the paid terminal frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular Window.Source
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma terminal_column_stream {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer) :
    (bankTerminalColumnData bank).physical.stream = bank.stream :=
  let table := terminalTableFrame outer capacity high low
  let middle : RuntimeCtx .quantum := table.1
  let released := terminalFeedbackFrame middle capacity low
  @bank_column_stream params capacity rows high low outer middle released.1 bank table.2
    released.2

private def certify_measured_row_domain {Initial Ready Row Domain : Prop}
    (checked : Initial → PLift Ready) (paid : Ready → PLift Row)
    (mark : Row → PLift Domain) : Initial → PLift Domain :=
  fun legal => mark (paid (checked legal).down).down

private def certify_affine_paid_row
    {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth rowCount : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity rowCount)
    (data : OriginalAffineColumnInputs params capacity scalarWidth) :=
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let offset := @OriginalAffineColumnInputs.offset params capacity scalarWidth data
  let branch := @OriginalAffineColumnInputs.branch params capacity scalarWidth data
  let position := @OriginalAffineColumnInputs.position params capacity scalarWidth data
  let large := @OriginalAffineColumnInputs.large params capacity scalarWidth data
  let legal := @OriginalAffineColumnInputs.valid params capacity scalarWidth data
  let good := @OriginalAffineColumnInputs.good params capacity scalarWidth data
  let relation := @original_fed_row_from_coordinates params capacity scalarWidth rowCount ctx
    physical table witness offset branch position large legal good
  fun stream width record row basis fields selected =>
    PLift.up (relation stream width record row basis fields selected)

private def certify_paid_terminal_row
    {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth rowCount high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (data : OriginalAffineColumnInputs params capacity scalarWidth) :=
  let ctx := sparseSeededContext outer capacity high low
  let rows := Nat.pow 2 (seedActiveWidth high low)
  let column := bankTerminalColumnData bank
  let physical := @WindowProgramData.physical params capacity high low ctx bank.bounded column
  let table := @WindowProgramData.table params capacity high low ctx bank.bounded column
  let mark := @certify_affine_paid_row params capacity scalarWidth rows ctx physical table data
  let stream := terminal_column_stream bank
  let width := terminal_column_width bank
  fun alignStream alignWidth => mark (stream.trans alignStream) (width.trans alignWidth)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
