/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.Classical.EllipticCurve
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters

/-! # Original coordinate words at the identical sparse and curve modulus

These are pure field-value bounds. The sparse arithmetic parameters and the
curve share the original modulus equality; no program, context, state,
reference, input domain or capacity assumption is introduced or changed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Coordinates

open ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma coordinate_bound {capacity : Nat} (params : Arithmetic.Sparse.Parameters)
    (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (coordinate : ZMod curve.field.modulus) :
    (coordinateWord curve coordinate).val < Arithmetic.Sparse.modulus params :=
  (coordinateWord_val curve coordinate).trans_lt
    ((ZMod.val_lt coordinate).trans_eq sameModulus.symm)

lemma affine_bounds (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (point : AffinePoint curve.curve) :
    (coordinateWord curve point.x).val < Arithmetic.Sparse.modulus params ∧
      (coordinateWord curve point.y).val < Arithmetic.Sparse.modulus params := by
  constructor
  · exact (coordinateWord_val curve point.x).trans_lt
      ((ZMod.val_lt point.x).trans_eq sameModulus.symm)
  · exact (coordinateWord_val curve point.y).trans_lt
      ((ZMod.val_lt point.y).trans_eq sameModulus.symm)

end
end Query.Sparse.Coordinates
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
