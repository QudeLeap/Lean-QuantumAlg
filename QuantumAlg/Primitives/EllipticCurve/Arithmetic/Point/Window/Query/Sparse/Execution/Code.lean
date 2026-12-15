/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program

/-! # Shared circuit data for the paid queries and cleared division -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
noncomputable section

namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {services : ClassicalOracleModel}

def twoQueryCode : Circuit (Call.Control.model services) ctx ctx false :=
  (input.code params physical.within 0).seq (input.code params physical.within 1)

def enabledQueryCode : Circuit (Call.Control.model services) ctx ctx false :=
  (input.twoQueryCode physical).seq
    (physical.native (Enable.program capacity physical.stream physical.width physical.widthBound))

def enabledDivisionCode : Circuit (Call.Control.model services) ctx ctx false :=
  (input.enabledQueryCode physical).seq (physical.code .division)

def clearedDivisionCode : Circuit (Call.Control.model services) ctx ctx false :=
  (input.enabledDivisionCode physical).seq
    (physical.native
      (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound))

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
