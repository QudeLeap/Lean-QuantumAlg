/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Difference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Words

/-!
# The original affine first quotient supplies the next canonical finite input

Both full coordinate differences and the original digit-selected quotient
are computed internally. Their canonical bounds are those already proved
from the same modulus and original numerator bound. No circuit, execution
state, path, record, Reference or child-execution premise is input.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution ClassicalAlgorithms.EllipticCurve

/-- The same affine differences and actual selected quotient form the next finite input. -/
def affineFirstDivisionInput (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve)
    (control work : Bool) (address : Address) : CanonicalInput params capacity :=
  firstDivisionOutputInput params within seedWithin stream width bounded
    (affineDifferenceInput params curve sameModulus first selectedPoint control work address)

/-- The original independent complete label is exactly this internally constructed input. -/
lemma affineFirstDivisionInput_label (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve)
    (control work : Bool) (address : Address) :
    let data := affineFirstDivisionInput params within seedWithin stream width bounded curve
      sameModulus first selectedPoint control work address
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (affineDifferenceXWord curve first selectedPoint)
        (affineFirstDivisionWord params within seedWithin stream width bounded curve
          first selectedPoint (firstDivisionControls control work) address)
        (firstDivisionControls control work) address =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        data.input data.numerator (firstDivisionControls data.control data.work) data.address := rfl

/-- The same original curve identity transports its prime modulus internally. -/
lemma first_modulus_prime_of_curve (modulus : Nat) {capacity : Nat} (curve : CurveSpec capacity)
    (sameModulus : modulus = curve.field.modulus) : modulus.Prime := by
  rw [sameModulus]
  exact curve.curve.prime


end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
