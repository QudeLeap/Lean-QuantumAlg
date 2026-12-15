/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels

/-!
# The original affine difference supplies the next canonical input internally

Both coordinate words are the original prime-field differences. Their
canonical bounds follow from the same original modulus identity. The
accepted numerical label, including both actual enable toggles, supplies
the next complete canonical input without a new caller certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve

/-- These are the same two complete prime-field differences used by the original first Call. -/
def affineDifferenceInput (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve)
    (control work : Bool) (address : Address) : CanonicalInput params capacity :=
  { input := coordinateWord curve (first.x - selectedPoint.x)
    numerator := coordinateWord curve (first.y - selectedPoint.y)
    control := control
    work := work
    address := address
    inputBound := by
      rw [sameModulus]
      exact ZMod.val_lt (first.x - selectedPoint.x)
    numeratorBound := by
      rw [sameModulus]
      exact ZMod.val_lt (first.y - selectedPoint.y) }

/-- The complete finite difference is exactly the original physical difference seed. -/
lemma affineDifferenceInput_label
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve)
    (control work : Bool) (address : Address) :
    let data := affineDifferenceInput params curve sameModulus first selectedPoint
      control work address
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        data.input data.numerator (data.control, (false, data.work)) data.address =
      Query.Sparse.differenceSeed physical curve first selectedPoint
        (control, (false, work)) address := rfl

/-- The real cleared label on the original affine difference gives the internally built output. -/
lemma first_division_difference_output_label
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve)
    (control work : Bool) (address : Address) :
    let data := affineDifferenceInput params curve sameModulus first selectedPoint
      control work address
    let output := firstDivisionOutputInput params physical.within physical.inversionWithin
      physical.stream physical.width physical.widthBound data
    Query.Sparse.clearedNumericalDifference physical curve first selectedPoint
        (control, (false, work)) address =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        output.input output.numerator (output.control, (false, output.work)) output.address := by
  intro data output
  exact first_division_cleared_seeded_label physical data.input data.numerator
    (data.control, (false, data.work)) data.address

/-- The disabled full numerical label uses the same canonical data and retains every flag. -/
lemma first_division_input_output_label
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (data : CanonicalInput params capacity) :
    let output := firstDivisionOutputInput params physical.within physical.inversionWithin
      physical.stream physical.width physical.widthBound data
    Query.Sparse.inactiveClearedNumericalLabel physical data.input data.numerator
        (data.control, (false, data.work)) data.address =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        output.input output.numerator (output.control, (false, output.work)) output.address := by
  intro output
  exact first_division_cleared_seeded_label physical data.input data.numerator
    (data.control, (false, data.work)) data.address

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
