/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Stream
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Backend
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Construction
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Physical

/-!
# Sparse query arithmetic on one complete Window bank

The intrinsic adder is placed into the assigned capacity words. The actual
retained E/N controls and whole Window placement instantiate one Backend.
The query constructor uses the selected stored array and the same measured
load/unlookup cycle; it does not assert a static-size bound for that reader.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse

noncomputable section
open Execution EncodedBit.WindowLookup

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) {ctx : RuntimeCtx .quantum}
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ capacity)
    (sameWires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (arrays : ClassicalRoutines.EllipticCurve.WindowTables.Arrays ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (output : Fin capacity → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits capacity))
    (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)

def query {services : ClassicalOracleModel} (occurrence : Fin 6) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx false :=
  QueryConstruction.circuit
    (queryPlacement (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded fits
      sameWires output mask parity temporary) arrays
    (body params within stream (highRemaining + lowWidth) bounded occurrence) occurrence

end
end Point.Window.Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
