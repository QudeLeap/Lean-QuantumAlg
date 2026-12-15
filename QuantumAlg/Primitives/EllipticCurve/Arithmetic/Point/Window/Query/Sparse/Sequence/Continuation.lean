/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Numerical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Named
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Runtime.Values

/-!
# The third query consumes the actual cleared-division Store

All five tables survive the first two paid unlookups, complete measured
division and inverse Enable. The next actual query therefore reads those
same tables in that returned Store. Its own outcome and all earlier reset
and query paths remain distinct; no new preparation is inserted.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

noncomputable section

open Execution EncodedBit
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

/-- The next real query follows the complete two-query, division and Enable-clear program. -/
def divisionThenThirdCode : Circuit (Call.Control.model services) ctx ctx false :=
  (data.source.clearedDivisionCode data.physical).seq
    (data.source.code params data.physical.within 2)

/-- The two actual query records and their real Enable retain each original table column. -/
lemma enabledQueryOriginal_column {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : data.Paths (services := services)) (column : Fin 5) :
    (data.source.enabledQueryOriginal data.physical original paths).1.read
      (.storage (data.table.finishColumns column).toCStorageRef) =
        original.1.read (.storage (data.table.finishColumns column).toCStorageRef) := by
  let observed := CInputRef.storage (data.table.finishColumns column).toCStorageRef
  have first := Sequence.allocatedInputs_record_column data.physical.within
    data.physical.sameWires data.physical.stream bounded data.fits data.table data.feedback
    0 column original.1 paths.1
  have second := Sequence.allocatedInputs_record_column data.physical.within
    data.physical.sameWires data.physical.stream bounded data.fits data.table data.feedback
    1 column (data.source.record params data.physical.within 0 original.1 paths.1).1 paths.2
  have retainedBeforeCall :
      (data.source.enabledQueryOriginal data.physical original paths).1.read observed =
      original.1.read observed :=
    second.trans first
  exact retainedBeforeCall

/-- Every full stored table column survives the actual complete first division record. -/
lemma clearedDivisionRecord_column {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : data.Paths (services := services)) (seed : Raw capacity)
    (outcome : Fin (2 ^ capacity)) (column : Fin 5) :
    (data.source.clearedDivisionRecord data.physical original paths seed outcome).1.read
      (.storage (data.table.finishColumns column).toCStorageRef) =
        original.1.read (.storage (data.table.finishColumns column).toCStorageRef) := by
  let observed := CInputRef.storage (data.table.finishColumns column).toCStorageRef
  have retainedBeforeCall := data.enabledQueryOriginal_column original paths column
  have actual := data.physical.completeRecord_fixedVector_read
    (data.table.finishColumns column) (History := Unit) .division
    ((data.source.enabledQueryOriginal data.physical original paths).1, (original.2.1, ()))
    (Call.Sparse.Division.outcomePath (services := services) data.physical seed outcome)
  change (data.source.actualDivisionRecord data.physical original paths seed outcome).1.read
    observed = original.1.read observed
  exact actual.trans retainedBeforeCall

/-- All original table values hold at the actual returned Store consumed by query three. -/
lemma clearedDivisionRecord_tableValue {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : data.Paths (services := services)) (seed : Raw capacity)
    (outcome : Fin (2 ^ capacity)) (curve : CurveSpec capacity)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (values : TableFrame.TableValue curve data.table point original.1) :
    TableFrame.TableValue curve data.table point
      (data.source.clearedDivisionRecord data.physical original paths seed outcome).1 := by
  intro row column
  have retained := data.clearedDivisionRecord_column original paths seed outcome column
  exact (congrArg (fun value : CShape.Value
    (.fixedVector (2 ^ (highRemaining + lowWidth + 1)) (.unsignedWord capacity)) =>
      value.get row) retained).trans (values row column)

/-- The third actual paid unlookup retains those same tables from its real input Store. -/
lemma thirdQueryRecord_tableValue {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : data.Paths (services := services)) (seed : Raw capacity)
    (outcome : Fin (2 ^ capacity))
    (third : data.source.Outcome (services := services) 2)
    (curve : CurveSpec capacity) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (values : TableFrame.TableValue curve data.table point original.1) :
    TableFrame.TableValue curve data.table point
      (data.source.record params data.physical.within 2
        (data.source.clearedDivisionRecord data.physical original paths seed outcome).1
          third).1 := by
  let query := data.source.parameters 2
  exact data.table.unlookupRecord_tableValue query.frame query.physical query.sameWires
    data.source.output data.source.mask data.source.parity data.source.temporary curve point
    (QueryColumns.column 2) _
    (data.clearedDivisionRecord_tableValue original paths seed outcome curve point values) third

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
