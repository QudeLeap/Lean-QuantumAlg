/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Query.Circuit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Inputs

/-! # Actual binary readout count of each physical scoped query -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution EncodedBit EncodedBit.WindowLookup

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (parityRoles : ∀ index, (data.feedback.parity index).role = .workspace)
  (services : ClassicalOracleModel)

/-- All actual query paths measure one complete word on the original physical bank. -/
lemma physicalScopedQuery_measurement_count (occurrence : Fin 6) :
    let query := data.physicalScopedQuery wires parityRoles services occurrence
    ∀ path : query.Path,
      ResourcePool.count
        (model := Call.Control.model services) (.measurement (2 : ℕ+))
        (query.resourcePool path) = capacity := by
  intro query path
  let event : Resource.Event (Call.Control.model services) := .measurement (2 : ℕ+)
  have count := RuntimeTable.FixedInsertion.Word.selected_nongate_count (services := services)
    (data.source.parameters occurrence) data.physical.bank wires parityRoles
    data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask
    (data.source.body params data.physical.within occurrence) event
    (fun _ impossible => nomatch impossible) (fun _ impossible => nomatch impossible) path
  exact count.trans (ite_eq_left rfl)

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
