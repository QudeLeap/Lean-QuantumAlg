/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Division.Separation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Division.Reads

/-! # The retained inverse writes avoid every selected paid operand -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def retained_division_selection_output_free {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (fit : start + seedActiveWidth high low ≤ total)
    (selection : WindowDivisionSelection bank) :=
  let keep := @retained_division_output_avoids_read params capacity rowCount high low
    total start ctx bank fit
  keep selection.offset selection.row

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
