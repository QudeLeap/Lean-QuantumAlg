/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Pattern
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Frame.Columns
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Query
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Insertion
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Construction.Parameters

/-!
# One column selection and same-source insertion on a concrete physical bank

The six occurrences select the original five arrays. The complete arithmetic
word executes inside the existing runtime load and same-source measured
unlookup. All physical positions, finite result cells, full masks, parity
cells and the temporary cell come from the actual query placement.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QueryConstruction

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {fieldWidth lowWidth highRemaining : Nat}
  (placement : ClassicalRoutines.EllipticCurve.WindowTables.Outer.QueryPlacement
    encoding ctx fieldWidth lowWidth highRemaining)
  (arrays : ClassicalRoutines.EllipticCurve.WindowTables.Arrays ctx
    fieldWidth (2 ^ (highRemaining + lowWidth + 1)))

/-- The complete body is inserted into the existing single load/unlookup constructor. -/
def circuit (body : UnitaryCircuit AlgorithmGate.model .empty placement.physical.toQuantum)
    (occurrence : Fin 6) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx false :=
  RuntimeTable.Insertion.circuit (parameters placement arrays occurrence)
    (unitaryOfEqualWires _ _ placement.sameWires body)

end

end QueryConstruction

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
