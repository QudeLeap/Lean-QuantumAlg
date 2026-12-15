/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Words
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Finish.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Domain
import all QuantumAlg.Primitives.EllipticCurve.PointAddition.Measured.Field.Schedule
import all QuantumAlg.Util.Classical.EllipticCurve

/-!
# Exact modular values of the original finite word calculations

The complete quotient, modular addition and fitted coordinate words have
their original total modular interpretations. The original admissible good
event supplies the existing generic-add domain internally. These facts
keep the field specification independent of the quantum execution.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution ClassicalAlgorithms.EllipticCurve

/-- The actual complete finite quotient casts to its original total modular calculation. -/
lemma first_quotient_word_zmod (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (input numerator : Fin (Nat.pow 2 capacity)) :
    ((Call.Sparse.Division.quotient params within input numerator).val :
        ZMod (Arithmetic.Sparse.modulus params)) =
      (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
        (input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹ := by
  let : NeZero (Arithmetic.Sparse.modulus params) :=
    ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
  change (((numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
    (input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val :
      ZMod (Arithmetic.Sparse.modulus params)) = _
  exact ZMod.natCast_zmod_val _

/-- A fitted coordinate word casts back to the same original field coordinate. -/
lemma first_coordinate_word_zmod {capacity : Nat} (curve : CurveSpec capacity)
    (coordinate : ZMod curve.field.modulus) :
    ((coordinateWord curve coordinate).val : ZMod curve.field.modulus) = coordinate := by
  let : NeZero curve.field.modulus := ⟨curve.curve.prime.ne_zero⟩
  rw [coordinateWord_val]
  exact ZMod.natCast_zmod_val coordinate

/-- The actual finite modular sum is addition in the same original modulus. -/
lemma first_modular_sum_word_zmod (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (left right : Fin (Nat.pow 2 capacity)) :
    ((Finish.modularSumWord params within left right).val :
        ZMod (Arithmetic.Sparse.modulus params)) =
      (left.val : ZMod (Arithmetic.Sparse.modulus params)) +
        (right.val : ZMod (Arithmetic.Sparse.modulus params)) := by
  rw [Finish.modularSumWord_value]
  simp only [ZMod.natCast_mod, Nat.cast_add]

/-- The original good event itself supplies the existing affine generic-add domain. -/
lemma original_good_point_field_domain {capacity : Nat} (curve : CurveSpec capacity)
    {Branch : Type} (count : Nat) (selection : Branch → Fin count → Bool)
    (addend : Fin count → curve.curve.GroupPoint) (offset : curve.curve.GroupPoint)
    (branch : Branch)
    (good : ExceptionalOffsetAveraging.Admissible count selection addend offset branch)
    (step : Fin count) (active : selection branch step = true)
    (first selectedPoint : AffinePoint curve.curve)
    (prefixValue : first.toGroupPoint = offset *
      ExceptionalOffsetAveraging.prefixMultiplier count selection addend branch step.val)
    (rowValue : selectedPoint.toGroupPoint = addend step) :
    GenericAddDomain first selectedPoint := by
  have positive := (original_good_coordinate_domain curve count selection addend offset branch
    good step active first selectedPoint prefixValue rowValue).1
  change first.x ≠ selectedPoint.x
  intro same
  have zero : first.x - selectedPoint.x = 0 := sub_eq_zero.mpr same
  have value := congrArg (fun value : ZMod curve.field.modulus => value.val) zero
  exact (Nat.ne_of_gt positive) (by simpa only [ZMod.val_zero] using value)

/-- The actual saved-product word casts to multiplication in the same original modulus. -/
lemma point_product_word_zmod (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (input numerator : Fin (Nat.pow 2 capacity)) :
    ((Call.Sparse.Multiplication.product params within input numerator).val :
        ZMod (Arithmetic.Sparse.modulus params)) =
      (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
        (input.val : ZMod (Arithmetic.Sparse.modulus params)) := by
  change (((numerator.val * input.val) % Arithmetic.Sparse.modulus params : Nat) :
    ZMod (Arithmetic.Sparse.modulus params)) = _
  rw [ZMod.natCast_mod, Nat.cast_mul]

private lemma cast_add_modulus_to_self (modulus input : Nat) :
    ((input + modulus : Nat) : ZMod modulus) = (input : ZMod modulus) :=
  calc
    _ = (input : ZMod modulus) + (modulus : ZMod modulus) := Nat.cast_add input modulus
    _ = (input : ZMod modulus) + 0 :=
      congrArg (fun value : ZMod modulus => (input : ZMod modulus) + value)
        (ZMod.natCast_self modulus)
    _ = _ := add_zero _

private lemma cast_reduced_square (modulus numerator : Nat) :
    (((numerator * numerator) % modulus : Nat) : ZMod modulus) =
      (numerator : ZMod modulus) ^ 2 :=
  calc
    _ = ((numerator * numerator : Nat) : ZMod modulus) :=
      ZMod.natCast_mod (numerator * numerator) modulus
    _ = (numerator : ZMod modulus) * (numerator : ZMod modulus) :=
      Nat.cast_mul numerator numerator
    _ = _ := (pow_two (numerator : ZMod modulus)).symm

private lemma cast_reduced_subtraction (modulus total residue : Nat) (bound : residue ≤ total) :
    (((total - residue) % modulus : Nat) : ZMod modulus) =
      (total : ZMod modulus) - (residue : ZMod modulus) :=
  (ZMod.natCast_mod (total - residue) modulus).trans (Nat.cast_sub bound)

private lemma square_difference_mod_zmod (modulus input numerator : Nat)
    (positive : 0 < modulus) :
    (((input + modulus - (numerator * numerator) % modulus) % modulus : Nat) : ZMod modulus) =
      (input : ZMod modulus) - (numerator : ZMod modulus) ^ 2 := by
  let residue := (numerator * numerator) % modulus
  have bound : residue ≤ input + modulus :=
    (Nat.mod_lt (numerator * numerator) positive).le.trans (Nat.le_add_left modulus input)
  have reduced := cast_reduced_subtraction modulus (input + modulus) residue bound
  have identified := congrArg₂ (fun left right : ZMod modulus => left - right)
    (cast_add_modulus_to_self modulus input) (cast_reduced_square modulus numerator)
  exact reduced.trans identified

/-- The actual selected square word is the same total field difference on both digit sectors. -/
lemma point_square_result_word_zmod
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (Nat.pow 2 capacity)) (selected : Bool) :
    ((SubtractSquare.resultWord physical input numerator selected).val :
        ZMod (Arithmetic.Sparse.modulus params)) =
      if selected then
        (input.val : ZMod (Arithmetic.Sparse.modulus params)) -
          (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) ^ 2
      else (input.val : ZMod (Arithmetic.Sparse.modulus params)) := by
  cases selected with
  | false => rfl
  | true =>
      exact square_difference_mod_zmod (Arithmetic.Sparse.modulus params)
        input.val numerator.val (Arithmetic.Sparse.modulus_positive params)

/-- The original canonical reflection value is minus one minus the unchanged input field value. -/
lemma point_reflection_value_zmod (modulus input : Nat) (bounded : input < modulus) :
    ((modulus - 1 - input : Nat) : ZMod modulus) = -1 - (input : ZMod modulus) := by
  have fits : 1 + input ≤ modulus := by omega
  rw [Nat.sub_sub, Nat.cast_sub fits, Nat.cast_add, Nat.cast_one, ZMod.natCast_self]
  ring


/-- The same total finite quotient respects the supplied equality of its actual modulus. -/
lemma first_quotient_word_zmod_of_modulus (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (modulus : Nat) (sameModulus : Arithmetic.Sparse.modulus params = modulus)
    (input numerator : Fin (Nat.pow 2 capacity)) :
    ((Call.Sparse.Division.quotient params within input numerator).val : ZMod modulus) =
      (numerator.val : ZMod modulus) * (input.val : ZMod modulus)⁻¹ := by
  subst modulus
  exact first_quotient_word_zmod params within input numerator

/-- The two actual affine difference words give their total quotient in the original field. -/
lemma first_affine_difference_quotient_zmod (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve) :
    ((Call.Sparse.Division.quotient params within
        (affineDifferenceXWord curve first selectedPoint)
        (affineDifferenceYWord curve first selectedPoint)).val : ZMod curve.field.modulus) =
      (first.y - selectedPoint.y) * (first.x - selectedPoint.x)⁻¹ := by
  have actual := first_quotient_word_zmod_of_modulus params within
    curve.field.modulus sameModulus
    (affineDifferenceXWord curve first selectedPoint)
    (affineDifferenceYWord curve first selectedPoint)
  have x := first_coordinate_word_zmod curve (first.x - selectedPoint.x)
  have y := first_coordinate_word_zmod curve (first.y - selectedPoint.y)
  exact actual.trans (congrArg₂ (fun y x : ZMod curve.field.modulus => y * x⁻¹) y x)

/-- The original digit selects the same total quotient of the two original field differences. -/
lemma first_affine_quotient_word_zmod (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve) (flags : Frame.Controls) (address : Address) :
    ((affineFirstDivisionWord params within seedWithin stream width bounded curve
        first selectedPoint flags address).val : ZMod curve.field.modulus) =
      if Control.digitEnabled capacity stream width bounded
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
            (affineDifferenceXWord curve first selectedPoint)
            (affineDifferenceYWord curve first selectedPoint) flags address) then
        (first.y - selectedPoint.y) * (first.x - selectedPoint.x)⁻¹
      else first.y - selectedPoint.y := by
  unfold affineFirstDivisionWord firstDivisionWord
  split_ifs
  · exact first_affine_difference_quotient_zmod params within curve sameModulus
      first selectedPoint
  · exact first_coordinate_word_zmod curve (first.y - selectedPoint.y)


/-- A canonical complete word is zero exactly when its value in the same field is zero. -/
lemma point_word_cast_zero_iff (modulus : Nat) {capacity : Nat}
    (input : Fin (2 ^ capacity)) (canonical : input.val < modulus) :
    (input.val : ZMod modulus) = 0 ↔ input = 0 := by
  constructor
  · intro zero
    apply Fin.ext
    change input.val = 0
    exact (ZMod.val_natCast_of_lt canonical).symm.trans
      ((congrArg (fun value : ZMod modulus => value.val) zero).trans ZMod.val_zero)
  · intro zero
    subst input
    exact Nat.cast_zero

/-- The actual finite nonzero selector is the independent field schedule's normal control. -/
lemma point_word_normal_control (modulus : Nat) {capacity : Nat}
    (input : Fin (2 ^ capacity)) (canonical : input.val < modulus) (selected : Bool) :
    (selected && !decide (input = 0)) =
      MeasuredPointAddition.normalControl selected (input.val : ZMod modulus) := by
  simp only [MeasuredPointAddition.normalControl, ne_eq,
    point_word_cast_zero_iff modulus input canonical, decide_not]

/-- The selected original modular sum and unchanged word have their total field meanings. -/
lemma point_selected_sum_word_zmod (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (left right : Fin (Nat.pow 2 capacity)) (selected : Bool) :
    ((if selected then Finish.modularSumWord params within left right else right).val :
        ZMod (Arithmetic.Sparse.modulus params)) =
      if selected then
        (left.val : ZMod (Arithmetic.Sparse.modulus params)) +
          (right.val : ZMod (Arithmetic.Sparse.modulus params))
      else (right.val : ZMod (Arithmetic.Sparse.modulus params)) := by
  cases selected with
  | false => rfl
  | true => exact first_modular_sum_word_zmod params within left right

/-- The selected original saved-product word retains the same total field product. -/
lemma point_selected_product_word_zmod (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (input numerator : Fin (Nat.pow 2 capacity)) (selected : Bool) :
    ((if selected then Call.Sparse.Multiplication.product params within input numerator
      else numerator).val : ZMod (Arithmetic.Sparse.modulus params)) =
      if selected then
        (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
          (input.val : ZMod (Arithmetic.Sparse.modulus params))
      else (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) := by
  cases selected with
  | false => rfl
  | true => exact point_product_word_zmod params within input numerator



end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
