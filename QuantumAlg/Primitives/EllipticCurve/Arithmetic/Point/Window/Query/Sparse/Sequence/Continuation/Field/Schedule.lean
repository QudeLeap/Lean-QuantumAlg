/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Product
import all QuantumAlg.Primitives.EllipticCurve.PointAddition.Measured.Field.Schedule

/-!
# The original independent field schedule through the actual field subcalculations

The independent prime-field schedule remains the specification. Its
third sum, square subtraction and normal-controlled product are the
same pure computations used to interpret the existing finite words.
The remaining exceptional addition, reflection and two additions keep
the original order and the same original affine point.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section

/-- The chronological third-query sum agrees with the original field addition order. -/
lemma thirdFieldX_original_order (modulus : Nat)
    (input numerator column : ZMod modulus) (selected : Bool) :
    thirdFieldX modulus input numerator column selected =
      let shifted := input + if selected then column else 0
      if selected then shifted - numerator ^ 2 else shifted := by
  cases selected <;> simp only [thirdFieldX, Bool.false_eq_true, ↓reduceIte, add_zero, add_comm]

/-- The final exceptional addition, enabled reflection and two sums of the original field schedule.
-/
def pointFieldTail {p : Nat} (curve : PrimeFieldShortWeierstrass p) [Fact p.Prime]
    (point : AffinePoint curve) (selected : Bool) (input product : ZMod p) : ZMod p × ZMod p :=
  let exceptional := product + if selected &&
      !MeasuredPointAddition.normalControl selected input then
        -MeasuredPointAddition.exceptionalSlope curve point else 0
  let reflected := if selected then -1 - input else input
  (reflected + if selected then point.x + 1 else 0,
    exceptional + if selected then -point.y else 0)

/-- The existing independent specification factors through the same pure field subcalculations. -/
lemma original_fieldSchedule_eq_field_steps {p : Nat} (curve : PrimeFieldShortWeierstrass p)
    [Fact p.Prime] (point : AffinePoint curve) (selected : Bool) (x y : ZMod p) :
    let firstX := x + if selected then -point.x else 0
    let firstY := y + if selected then -point.y else 0
    let quotient := if selected then firstY / firstX else firstY
    MeasuredPointAddition.fieldSchedule curve point selected x y =
      pointFieldTail curve point selected
        (thirdFieldX p firstX quotient (3 * point.x) selected)
        (selectedFieldProduct p selected
          (thirdFieldX p firstX quotient (3 * point.x) selected) quotient) := by
  intro firstX firstY quotient
  simp only [thirdFieldX_original_order, pointFieldTail, selectedFieldProduct,
    MeasuredPointAddition.fieldSchedule, firstX, firstY, quotient]

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
