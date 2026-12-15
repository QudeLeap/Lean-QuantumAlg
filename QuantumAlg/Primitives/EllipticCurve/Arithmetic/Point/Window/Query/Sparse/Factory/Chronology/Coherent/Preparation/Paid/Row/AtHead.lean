/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Row.Attach

/-! # The table value belongs to the Store returned by the exact quantum/classical head -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma table_value_from_same_record {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {capacity rowCount : Nat} (curve : CurveSpec capacity)
    (table : TableFrame ctx capacity rowCount)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    {current prepared : Store ctx} (record : current = prepared)
    (valid : TableFrame.TableValue curve table point prepared) :
    TableFrame.TableValue curve table point current :=
  (congrArg (TableFrame.TableValue curve table point) record).mpr valid

private def paid_row_same_record {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total scalarWidth baseCount : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (second : Bool) (index : Fin (baseCount + 1))
    (offset : CInputRef outer (PointEquality.RawPointShape capacity))
    (scratchFree : scratch.key ∉ (divisionInputs bank.frame offset bank.row).storageKeys)
    (original : Store outer) (hidden : services.HiddenState) :=
  let column := bankTerminalColumnData bank
  let point := signedRowPoint witness second index
  let expected := prepared_head_record_store bank services environment witness.curve.field
    ports scratch original hidden
  let row := selected_head_record_has_paid_row bank ports scratch services environment
    witness large second index offset scratchFree original hidden
  fun {actual} same valid =>
    PLift.up (table_value_from_same_record witness.curve column.table point
      (current := actual) (prepared := expected) same (row valid).down)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
