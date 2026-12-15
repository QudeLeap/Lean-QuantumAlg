/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Field
import all QuantumAlg.Primitives.EllipticCurve.PointAddition.Measured.Field.Columns.Transport

/-!
# The actual first finite words on the same curve at the bank modulus

The existing complete curve and its same two affine points move together
through the original modulus equality. Both coordinate differences and
their actual complete quotient then use this single original field.
The quotient remains total, including zero denominators; no new point
exclusion or execution premise is introduced.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution ClassicalAlgorithms.EllipticCurve

/-- The original finite difference words are the same transported affine coordinate differences. -/
lemma first_difference_words_at_modulus {capacity : Nat} (curve : CurveSpec capacity)
    (target : Nat) (sameModulus : curve.field.modulus = target)
    (first selected : AffinePoint curve.curve) :
    let movedFirst := MeasuredPointAddition.affineAtModulus curve sameModulus first
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus selected
    (((affineDifferenceXWord curve first selected).val : ZMod target),
      ((affineDifferenceYWord curve first selected).val : ZMod target)) =
      (movedFirst.x - movedSelected.x, movedFirst.y - movedSelected.y) := by
  subst target
  intro movedFirst movedSelected
  exact Prod.ext (first_coordinate_word_zmod curve (first.x - selected.x))
    (first_coordinate_word_zmod curve (first.y - selected.y))

/-- The actual full quotient uses those same two differences in the original bank field. -/
lemma first_affine_quotient_at_actual_modulus (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selected : AffinePoint curve.curve) :
    let movedFirst := MeasuredPointAddition.affineAtModulus curve sameModulus.symm first
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selected
    ((Call.Sparse.Division.quotient params within
      (affineDifferenceXWord curve first selected)
      (affineDifferenceYWord curve first selected)).val :
        ZMod (Arithmetic.Sparse.modulus params)) =
      (movedFirst.y - movedSelected.y) * (movedFirst.x - movedSelected.x)⁻¹ := by
  intro movedFirst movedSelected
  have actual := first_quotient_word_zmod params within
    (affineDifferenceXWord curve first selected) (affineDifferenceYWord curve first selected)
  have differences := first_difference_words_at_modulus curve
    (Arithmetic.Sparse.modulus params) sameModulus.symm first selected
  have x := congrArg
    (fun pair : ZMod (Arithmetic.Sparse.modulus params) ×
        ZMod (Arithmetic.Sparse.modulus params) => pair.1) differences
  have y := congrArg
    (fun pair : ZMod (Arithmetic.Sparse.modulus params) ×
        ZMod (Arithmetic.Sparse.modulus params) => pair.2) differences
  exact actual.trans (congrArg₂
    (fun y x : ZMod (Arithmetic.Sparse.modulus params) => y * x⁻¹) y x)

/-- The original complete digit selects that total quotient in this same transported field. -/
lemma first_affine_selected_word_at_actual_modulus (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15) (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selected : AffinePoint curve.curve) (flags : Frame.Controls) (address : Address) :
    let movedFirst := MeasuredPointAddition.affineAtModulus curve sameModulus.symm first
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selected
    ((affineFirstDivisionWord params within seedWithin stream width bounded curve
      first selected flags address).val : ZMod (Arithmetic.Sparse.modulus params)) =
      if Control.digitEnabled capacity stream width bounded
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
          (affineDifferenceXWord curve first selected)
          (affineDifferenceYWord curve first selected) flags address) then
        (movedFirst.y - movedSelected.y) * (movedFirst.x - movedSelected.x)⁻¹
      else movedFirst.y - movedSelected.y := by
  intro movedFirst movedSelected
  unfold affineFirstDivisionWord firstDivisionWord
  split_ifs
  · exact first_affine_quotient_at_actual_modulus params within curve sameModulus first selected
  · have differences := first_difference_words_at_modulus curve
      (Arithmetic.Sparse.modulus params) sameModulus.symm first selected
    exact congrArg
      (fun pair : ZMod (Arithmetic.Sparse.modulus params) ×
          ZMod (Arithmetic.Sparse.modulus params) => pair.2) differences

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
