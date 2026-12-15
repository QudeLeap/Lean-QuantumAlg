/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Division.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Parameters

/-! # Match the arithmetic placement to its runtime query stream -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

namespace DivisionParameters

variable {w : Nat} {ctx : RuntimeCtx .quantum} (query : DivisionParameters w ctx)

/-- The existing division placement at the same original query stream and whole digit width. -/
def divisionParameters (physical : Call.Runtime.Parameters w ctx) : Call.Runtime.Parameters w ctx :=
  { physical with
    stream := query.stream
    width := query.width
    widthBound := query.bounded }

end DivisionParameters

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
