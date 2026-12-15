/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Query.Circuit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Inputs

/-! # The original chain with the six physical scopes -/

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

/-- Run the same six paid queries with all original native children and reflection. -/
def physicalScopedChain
    (reflection : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    Circuit (Call.Control.model services) ctx ctx true :=
  (data.scopedChainChildrenWith (services := services)
    (data.physicalScopedQuery wires parityRoles services)
    (data.physical.native reflection)).circuit

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
