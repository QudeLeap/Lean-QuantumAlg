/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Instrument
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Inputs

/-! # The actual scoped query at each sparse occurrence -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution EncodedBit EncodedBit.WindowLookup
open RuntimeTable.FixedInsertion

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (parityRoles : ∀ index, (data.feedback.parity index).role = .workspace)
  (services : ClassicalOracleModel)

/-- Each occurrence uses its own array, native body and feedback on the same physical bank. -/
def physicalScopedQuery (occurrence : Fin 6) : Circuit (Call.Control.model services) ctx ctx :=
  let layout := data.source.parameters occurrence
  Word.selected (services := services) layout data.physical.bank wires parityRoles
    data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask
    (data.source.body params data.physical.within occurrence)

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
