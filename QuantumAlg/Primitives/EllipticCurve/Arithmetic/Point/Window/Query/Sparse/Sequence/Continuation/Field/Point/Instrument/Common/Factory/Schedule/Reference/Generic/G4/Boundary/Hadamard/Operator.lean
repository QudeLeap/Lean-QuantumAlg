/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared

/-! # Actual native Hadamard of the common Chain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution EncodedBit

noncomputable section

/-- The original common Chain digit Hadamard acts on its complete physical register. -/
private def commonChainNativeDigitOperator
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register) :
    UnitaryOperator (ctx.register.prod Reference) :=
  UnitaryOperator.prodTensor
    ((Sequence.digitH data.source.sameWires data.source.stream
      (highRemaining + lowWidth) bounded).matrix environment.quantum)
    (1 : UnitaryOperator Reference)

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
