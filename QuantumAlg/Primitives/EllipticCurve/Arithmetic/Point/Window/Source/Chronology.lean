module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source

/-! # Original backend-neutral window chronology mathematics

These are the same accepted mathematical declarations and computational values.
They preserve every original branch, index, scalar bound and signed row.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Source

lemma groupPoint_inv_toMathlib {width : Nat} (curve : CurveSpec width)
    (point : curve.curve.GroupPoint) : (point⁻¹).toMathlib = -point.toMathlib := by
  have same := (groupPointEquiv curve.curve).mulEquiv.map_inv point
  change (point⁻¹).toMathlib = -point.toMathlib at same
  exact same

lemma groupPoint_window_digit_toMathlib {width : Nat} (curve : CurveSpec width)
    (point : curve.curve.GroupPoint) (logical digit : Nat) :
    (point ^ ((2 ^ 16) ^ logical * digit)).toMathlib =
      digit • ((2 ^ (16 * logical)) • point.toMathlib) := by
  rw [groupPoint_pow_toMathlib, ← pow_mul, mul_nsmul]

lemma original_window_addend_toMathlib {width totalBits : Nat} (curve : CurveSpec width)
    (first second : AffinePoint curve.curve) (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits))
    (index : Sampling.WindowIndex totalBits) :
    (ExceptionalOffsetAveraging.Window.addend (2 ^ 16) (Sampling.windowCount totalBits)
      first.toGroupPoint second.toGroupPoint⁻¹ (branch.1.val, branch.2.val) index.row).toMathlib =
      ExceptionalOffsetAveraging.Window.address (2 ^ 16) (Sampling.windowCount totalBits)
        (branch.1.val, branch.2.val) index.row •
          ((2 ^ (16 * index.logical.val)) •
            (if index.stream.val = 0 then first.toMathlib else -second.toMathlib)) := by
  by_cases firstStream : index.stream.val = 0
  · simp only [Sampling.WindowIndex.row, firstStream, ↓reduceIte,
      ExceptionalOffsetAveraging.Window.addend, ExceptionalOffsetAveraging.Window.address,
      Fin.val_castAdd, index.logical.isLt, ↓reduceIte]
    exact groupPoint_window_digit_toMathlib curve first.toGroupPoint index.logical.val
      (Nat.FixedWidth.Radix.digit (2 ^ 16) branch.1.val index.logical.val)
  · simp only [Sampling.WindowIndex.row, firstStream, ↓reduceIte,
      ExceptionalOffsetAveraging.Window.addend, ExceptionalOffsetAveraging.Window.address,
      Fin.val_natAdd]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have actual := groupPoint_window_digit_toMathlib curve second.toGroupPoint⁻¹
      index.logical.val (Nat.FixedWidth.Radix.digit (2 ^ 16) branch.2.val index.logical.val)
    rw [groupPoint_inv_toMathlib] at actual
    exact actual

end Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
