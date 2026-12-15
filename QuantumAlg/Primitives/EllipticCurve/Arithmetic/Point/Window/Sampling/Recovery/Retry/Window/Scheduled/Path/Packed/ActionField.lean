/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal

/-! # Transport one measured field from the exact action to its packed proof -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

private def transport_packed_action_field {R : Register} {Value : Type}
    (field : MeasuredActionProof R → Value) {packed measured : MeasuredActionProof R}
    (same : packed = measured) {expected : Value} (matched : field measured = expected) :
    PLift (field packed = expected) :=
  @PLift.up _ ((congrArg field same).trans matched)

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
