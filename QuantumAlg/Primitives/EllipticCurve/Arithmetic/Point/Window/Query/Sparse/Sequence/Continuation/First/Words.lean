/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Value

/-!
# Independent finite coordinate differences and the original first quotient

These computations use only the two affine points and the original finite
digit data. They take no execution state, circuit, path or Reference. The
actual first prefix later supplies these same full words internally.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution ClassicalAlgorithms.EllipticCurve

/-- The original first-call controls retain C and W and use the original zero N. -/
def firstDivisionControls (control work : Bool) : Frame.Controls :=
  (control, (false, work))

/-- This finite controls computation is exactly the original complete C/N/W tuple. -/
lemma firstDivisionControls_eq (control work : Bool) :
    firstDivisionControls control work = (control, (false, work)) := rfl

/-- The canonical full word of the original X coordinate difference. -/
def affineDifferenceXWord {capacity : Nat} (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) : Fin (Nat.pow 2 capacity) :=
  coordinateWord curve (first.x - selectedPoint.x)

/-- The canonical full word of the original Y coordinate difference. -/
def affineDifferenceYWord {capacity : Nat} (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) : Fin (Nat.pow 2 capacity) :=
  coordinateWord curve (first.y - selectedPoint.y)

/-- This is the independent quotient of the same two differences, selected by the original digit. -/
def affineFirstDivisionWord (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) (flags : Frame.Controls) (address : Address) :
    Fin (Nat.pow 2 capacity) :=
  firstDivisionWord params within seedWithin stream width bounded
    (affineDifferenceXWord curve first selectedPoint)
    (affineDifferenceYWord curve first selectedPoint) flags address

/-- The actual finite X computation is the original complete coordinate word. -/
lemma affineDifferenceXWord_eq {capacity : Nat} (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) :
    affineDifferenceXWord curve first selectedPoint =
      coordinateWord curve (first.x - selectedPoint.x) := rfl

/-- The actual finite Y computation is the original complete coordinate word. -/
lemma affineDifferenceYWord_eq {capacity : Nat} (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) :
    affineDifferenceYWord curve first selectedPoint =
      coordinateWord curve (first.y - selectedPoint.y) := rfl

/-- The complete finite quotient is exactly the original first-word formula. -/
lemma affineFirstDivisionWord_eq (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) (flags : Frame.Controls) (address : Address) :
    affineFirstDivisionWord params within seedWithin stream width bounded curve
        first selectedPoint flags address =
      firstDivisionWord params within seedWithin stream width bounded
        (coordinateWord curve (first.x - selectedPoint.x))
        (coordinateWord curve (first.y - selectedPoint.y)) flags address := rfl

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
