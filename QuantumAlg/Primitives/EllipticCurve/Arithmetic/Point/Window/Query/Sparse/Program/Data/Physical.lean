/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage

/-! # Original physical data for the sparse window program -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

structure WindowProgramData (params : Arithmetic.Sparse.Parameters)
    (capacity highRemaining lowWidth : Nat) (ctx : RuntimeCtx .quantum)
    (bounded : highRemaining + lowWidth ≤ 15) where
  physical : Call.Sparse.Parameters params capacity ctx
  fits : 2 ^ lowWidth ≤ capacity
  table : TableFrame ctx capacity (2 ^ (highRemaining + lowWidth + 1))
  feedback : Sampling.Storage.Frame ctx capacity capacity (2 ^ lowWidth)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

namespace WindowProgramData
variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)

def source : Inputs capacity ctx :=
  Sequence.allocatedInputs (capacity := capacity) (highRemaining := highRemaining)
    (lowWidth := lowWidth) (ctx := ctx) data.physical.sameWires data.physical.stream
    bounded data.fits data.table data.feedback

end WindowProgramData
end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
