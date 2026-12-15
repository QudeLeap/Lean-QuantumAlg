/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset

/-!
# The original full measurement outcome in the actual multiplication layout

This is the original direct measurement path, using the physical layout's
own word and result cells. The equality preserves its complete paid path;
no outcome, hidden service state or History is removed or postselected.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

/-- The same complete physical outcome is typed in its original Call layout. -/
def multiplicationOutcomePath {services : ClassicalOracleModel}
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity)) :
    ResetOutcome (services := services) physical.frame :=
  physical.frame.results.directOutcomePath (services := services)
    physical.frame.physical physical.frame.sameWires (physical.frame.words .numerator)
    outcome seed

/-- These coordinates are exactly the original full-word path used by the numerical Call. -/
lemma multiplicationOutcomePath_eq {services : ClassicalOracleModel}
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity)) :
    multiplicationOutcomePath (services := services) physical seed outcome =
      physical.results.directOutcomePath (services := services)
        (Data := Window.Raw capacity) (encoding := Window.encoding capacity)
        (QubitLayout.canonical _) physical.sameWires
        (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed := rfl

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
