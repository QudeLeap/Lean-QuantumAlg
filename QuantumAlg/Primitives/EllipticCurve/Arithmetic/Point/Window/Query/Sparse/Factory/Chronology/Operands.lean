/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads

/-! # Physical row, bank and stored operands of a chronological window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Window.Source ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private abbrev sparseIndex {scalarWidth : Nat} (position : ChronologicalPosition scalarWidth) :=
  chronologicalStep (scalarWidth := scalarWidth) position

variable
  (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (position : ChronologicalPosition scalarWidth)

private abbrev leftBank :=
  chronologicalBankProgramData base capacity scalarWidth empty params within odd nontrivial
    (sparseIndex position)

private abbrev currentBank :=
  chronologicalRetainedBank base capacity scalarWidth empty params within odd nontrivial
    (sparseIndex position)

private abbrev currentPorts :=
  chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
    (sparseIndex position)

private abbrev currentScratch := chronologicalScratch base capacity scalarWidth empty

private abbrev originalStoredOffset :=
  Factory.Prepared.offsetRead base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty

private abbrev retainedStoredOffset :=
  MeasurementCells.liftInput 2
    (originalStoredOffset base capacity scalarWidth empty) (2 * (scalarWidth + 4) + 1)

private abbrev chronologicalDivisionDomain {capacity scalarWidth : Nat}
    (position : ChronologicalPosition scalarWidth) (witness : Input.Witness capacity scalarWidth) :=
  let index := chronologicalStep (scalarWidth := scalarWidth) position
  divisionInputDomain witness (signedRowPoint witness (index.stream.val != 0)
    (originalWindowTableIndex index))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
