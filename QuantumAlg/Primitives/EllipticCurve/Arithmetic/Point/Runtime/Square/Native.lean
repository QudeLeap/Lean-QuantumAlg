/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Square.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Core.Execution.Context.Layout.Unitary

/-! # Native square code on an already placed bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Runtime.Square

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool} (w : Nat)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)

/-- Placement changes the wire description of the same literal native instructions. -/
def native : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires (program w)

/-- One actual fixed-context instruction. The semantic modulus does not construct its code. -/
def code : Circuit (Call.Control.model services) ctx ctx allowAllocation :=
  .unitary (native w sameWires)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Runtime.Square
