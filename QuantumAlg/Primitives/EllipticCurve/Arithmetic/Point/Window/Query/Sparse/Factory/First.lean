/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Pop.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape

/-! # The original bank, row and address of the first chronological window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
open ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Sequence

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)

def firstBankProgramData :=
  bankScopeProgramData
    (highRemaining := (Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity)
    (lowWidth := (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
    within odd nontrivial
    (Factory.Prepared.sameWires base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty)
    (Factory.Prepared.bank base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty)
    (Factory.Prepared.sameWires base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty)
    (Factory.Prepared.tableFrame base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty)
    (Window.Source.originalWindowTableRow (Window.Source.originalFirstIndex scalarWidth))
    (Window.Source.originalFirstIndex scalarWidth).stream
    ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity)
    ((Window.Source.originalFirstIndex scalarWidth).queryUnary_fits capacity
      (Call.Phase.Enable.capacity_pos params within))

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
