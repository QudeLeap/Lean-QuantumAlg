/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

/-! # Read an unchanged cell through the identity of the actual records -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

private def observed_read_after_alignment {Store Value : Type} (read : Store → Value)
    {paid recorded : Store} (align : paid = recorded) (original : Store)
    (preserved : read recorded = read original) : PLift (read paid = read original) :=
  PLift.up ((congrArg read align).trans preserved)

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
