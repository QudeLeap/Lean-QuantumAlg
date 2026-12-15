/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.AfterH
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common

/-! # The actual arithmetic suffix retains the original post-feed full-record law -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
  (column : WindowProgramData params capacity high low ctx bounded)
  {services : ClassicalOracleModel}

private def afterHPathHistory {History : Type} :=
  let suffix := column.commonChainAfterHCode (services := services)
  let shape := column.common_chain_seed_h_tail_operational (services := services)
  fun history : services.HiddenState × ((History × Unit) × suffix.Path) =>
    (history.1, (history.2.1.1, shape.path.symm (history.2.1.2, ((), history.2.2))))

private def common_column_finish_literal (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (rotated : State ctx Reference (services.HiddenState × (History × Unit))) :=
  let afterH := (column.commonChainAfterHCode (services := services)).execute
    environment Reference rotated
  let literal := (column.completePointCode (services := services)).execute
    environment Reference rotated
  let paths := column.complete_point_after_h_paths services
  let back := WindowProgramData.historyBack (Hidden := services.HiddenState)
    (History := History × Unit) paths
  let same := (column.literal_point_after_h_execute environment Reference rotated).down
  let aligned := pointCommonHistoryReverse (ctx := ctx) (Reference := Reference) back
    (before := literal) (after := afterH) same
  let finish (s : State ctx Reference (services.HiddenState × ((History × Unit) ×
      (column.commonChainAfterHCode (services := services)).Path))) :=
    s.mapHistory (afterHPathHistory column (services := services))
  let grouped := congrArg finish aligned
  let composed := State.mapHistory_comp literal back.symm
    (afterHPathHistory column (services := services))
  PLift.up (grouped.trans composed)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
