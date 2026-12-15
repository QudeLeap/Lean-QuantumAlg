/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.TableRecord
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Record.Read.Other
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Protection

/-! # The actual paid table record preserves each disjoint caller read -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular

noncomputable section

private def protected_paid_table_record {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {outer table : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (frame : QuantumAllocationFrame outer outer table
      (Outer.tableShapes capacity (2 ^ (high + low + 1))))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) {shape : CShape} (read : CInputRef outer shape)
    (workFree : ∀ key ∈ bank.frame.workKeys, key ∉ read.storageKeys)
    (entry : Store table × services.HiddenState) :=
  let data := bankTableData (highRemaining := high) (lowWidth := low) bank.frame bank.row frame
  let free := Outer.Frame.tableFrame_outputKeys_avoids_original bank.frame frame.transport
    frame.cells frame.distinct frame.separated bank.row read workFree
  PLift.up (data.circuitRecord_read_other (model := Call.Control.model services)
    spec environment (frame.transport.liftInput read) free entry)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
