/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Physical
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Frame

/-! # Physical references and arithmetic of the original sparse query -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse

noncomputable section
open Execution EncodedBit.WindowLookup
/-- Only static shapes and the actual existing refs; no action or prepared-state certificate. -/
structure Inputs (capacity : Nat) (ctx : RuntimeCtx .quantum) where
  stream : Fin 2
  highRemaining : Nat
  lowWidth : Nat
  bounded : highRemaining + lowWidth ≤ 15
  fits : 2 ^ lowWidth ≤ capacity
  sameWires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    ctx.quantumLayout.wires
  arrays : ClassicalRoutines.EllipticCurve.WindowTables.Arrays ctx capacity
    (2 ^ (highRemaining + lowWidth + 1))
  output : Fin capacity → CWriteRef ctx (.finite 2)
  mask : CWriteRef ctx (.bits capacity)
  parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit
  temporary : CWriteRef ctx .bit

namespace Inputs

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} (input : Inputs capacity ctx)
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  {services : ClassicalOracleModel}

def parameters (occurrence : Fin 6) :=
  queryParameters input.stream input.highRemaining input.lowWidth input.bounded input.fits
    input.sameWires input.arrays input.output input.mask input.parity input.temporary occurrence

def body (occurrence : Fin 6) :=
  nativeAt params within input.sameWires input.stream
    (input.highRemaining + input.lowWidth) input.bounded occurrence

end Inputs
end
end Point.Window.Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
