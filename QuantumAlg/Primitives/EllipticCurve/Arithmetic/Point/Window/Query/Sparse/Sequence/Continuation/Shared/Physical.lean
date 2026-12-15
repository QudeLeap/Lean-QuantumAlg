/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Inverse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program.Unseed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Digit

/-! # The physical children of the original six-query chain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

noncomputable section

open Execution

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

/-- Exactly one fixed seed and one original stream/address Hadamard precede all six queries. -/
def sharedChainSeedCode : Circuit (Call.Control.model services) ctx ctx false :=
  (Seed.code (services := services) data.physical).seq
    (.unitary (Sequence.digitH data.source.sameWires data.source.stream
      (data.source.highRemaining + data.source.lowWidth) data.source.bounded))

/-- The six scoped queries and all other original children in their actual allocation mode. -/
def scopedChainChildrenWith (query : Fin 6 → Circuit (Call.Control.model services) ctx ctx true)
    (reflect : Circuit (Call.Control.model services) ctx ctx false) :
    Chain.Program.Children (Call.Control.model services) ctx true :=
  let place (child : Circuit (Call.Control.model services) ctx ctx false) :
      Circuit (Call.Control.model services) ctx ctx true :=
    Circuit.embed (ContextEmbedding.identity ctx) child
  { seed := place data.sharedChainSeedCode
    unseed := place (data.physical.native data.unseedPointProgram)
    query := query
    enable := place (data.physical.native (Enable.program capacity data.physical.stream
      data.physical.width data.physical.widthBound))
    clearEnable := place (data.physical.native (Enable.inverseProgram capacity data.physical.stream
      data.physical.width data.physical.widthBound))
    division := place (data.physical.code .division)
    multiplication := place (data.physical.code .multiplication)
    subtractSquare := place (data.physical.native (SubtractSquare.program data.physical))
    normal := place (data.physical.native (Chain.Normal.program capacity))
    clearNormal := place (data.physical.native (Chain.Normal.inverseProgram capacity))
    reflect := place reflect }

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
