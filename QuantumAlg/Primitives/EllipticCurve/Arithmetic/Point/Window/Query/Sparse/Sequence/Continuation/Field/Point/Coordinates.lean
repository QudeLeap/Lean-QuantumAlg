/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Coordinates.Bounds
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Canonical
meta import QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Second.ProofTerm
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Affine.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Initial

/-! # Affine input words, selected digits and finite coordinate labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

namespace Query.Sparse.Inputs

/-- The original independent affine-addition coordinate words, with no execution input. -/
def pointAdditionWords {capacity : Nat} (curve : CurveSpec capacity)
    (first selected : AffinePoint curve.curve) :
    Fin (Nat.pow 2 capacity) × Fin (Nat.pow 2 capacity) :=
  letI : Fact curve.field.modulus.Prime := ⟨curve.curve.prime⟩
  (coordinateWord curve
    (QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddX curve.curve first selected),
    coordinateWord curve
      (QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddY curve.curve first selected))

private lemma finite_word_eq_of_field {modulus capacity : Nat}
    {left right : Fin (Nat.pow 2 capacity)}
    (leftBound : Nat.lt left.val modulus) (rightBound : Nat.lt right.val modulus)
    (same : (left.val : ZMod modulus) = (right.val : ZMod modulus)) : left = right := by
  apply Fin.ext
  have values := congrArg (ZMod.val : ZMod modulus → Nat) same
  simpa only [ZMod.val_natCast_of_lt leftBound, ZMod.val_natCast_of_lt rightBound] using values

private lemma point_addition_words_bounds (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selected : AffinePoint curve.curve) :
    Nat.lt (pointAdditionWords curve first selected).1.val (Arithmetic.Sparse.modulus params) ∧
      Nat.lt (pointAdditionWords curve first selected).2.val
        (Arithmetic.Sparse.modulus params) := by
  let : Fact curve.field.modulus.Prime := ⟨curve.curve.prime⟩
  exact ⟨Query.Sparse.Coordinates.coordinate_bound params curve sameModulus
      (QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddX curve.curve first selected),
    Query.Sparse.Coordinates.coordinate_bound params curve sameModulus
      (QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddY curve.curve first selected)⟩

private lemma point_addition_words_field {capacity : Nat} (curve : CurveSpec capacity)
    (target : Nat) (sameModulus : curve.field.modulus = target)
    (first selected : AffinePoint curve.curve) :
    let movedCurve := MeasuredPointAddition.curveAtModulus curve sameModulus
    let movedFirst := MeasuredPointAddition.affineAtModulus curve sameModulus first
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus selected
    letI : Fact target.Prime := ⟨movedCurve.prime⟩
    fieldWordCoordinates target capacity
      (pointAdditionWords curve first selected).1 (pointAdditionWords curve first selected).2 =
      (QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddX
          movedCurve movedFirst movedSelected,
        QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddY
          movedCurve movedFirst movedSelected) := by
  subst target
  let : Fact curve.field.modulus.Prime := ⟨curve.curve.prime⟩
  exact Prod.ext
    (first_coordinate_word_zmod curve
      (QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddX curve.curve first selected))
    (first_coordinate_word_zmod curve
      (QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddY curve.curve first selected))

private lemma affine_domain_at_modulus {capacity : Nat} (curve : CurveSpec capacity)
    (target : Nat) (sameModulus : curve.field.modulus = target)
    (first selected : AffinePoint curve.curve) (domain : GenericAddDomain first selected) :
    GenericAddDomain (MeasuredPointAddition.affineAtModulus curve sameModulus first)
      (MeasuredPointAddition.affineAtModulus curve sameModulus selected) := by
  subst target
  exact domain

private lemma affine_domain_of_positive {p : Nat} (curve : PrimeFieldShortWeierstrass p)
    (first selected : AffinePoint curve)
    (positive : Nat.lt 0 (first.x - selected.x).val) : GenericAddDomain first selected := by
  intro same
  have zero : (first.x - selected.x).val = 0 := by
    rw [same, sub_self]
    exact ZMod.val_zero
  exact (Nat.ne_of_gt positive) zero

private lemma seeded_row_index_same (modulus capacity : Nat)
    (within : Nat.le modulus.size capacity)
    (firstX firstY secondX secondY : Fin (Nat.pow 2 capacity))
    (flags : Frame.Controls) (address : Address) (stream : Fin 2) (width : Nat)
    (bounded : Nat.le width 15) :
    fieldSelectedRowIndex capacity stream width bounded
        (seededQueryRaw modulus capacity within firstX firstY flags address) =
      fieldSelectedRowIndex capacity stream width bounded
        (seededQueryRaw modulus capacity within secondX secondY flags address) := by
  have coordinates := actual_seeded_selector_coordinates_same modulus capacity within
    firstX firstY secondX secondY flags address stream width 0
    (by simpa only [Nat.add_zero, Nat.le_eq] using bounded)
  have same : selectorCoordinates (selector capacity stream width bounded)
        (seededQueryRaw modulus capacity within firstX firstY flags address) =
      selectorCoordinates (selector capacity stream width bounded)
        (seededQueryRaw modulus capacity within secondX secondY flags address) := by
    simpa only [Nat.add_zero, selectorCoordinates, seededQueryRaw] using coordinates
  exact congrArg (fun values : Bool × Fin (Nat.pow 2 width) =>
    (RuntimeTable.index values.1 values.2).val) same

private lemma pair_first_eq {α β : Type} {left right : α × β}
    (same : left = right) : left.1 = right.1 := congrArg (fun pair : α × β => pair.1) same

private lemma pair_second_eq {α β : Type} {left right : α × β}
    (same : left = right) : left.2 = right.2 := congrArg (fun pair : α × β => pair.2) same

private lemma affine_first_input_row (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (stream : Fin 2) (firstWidth : Nat) (firstBound : Nat.le firstWidth 15)
    (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selected : AffinePoint curve.curve) (control work : Bool) (address : Address)
    (queryWidth : Nat) (queryBound : Nat.le queryWidth 15) :
    let data := affineFirstDivisionInput params within seedWithin stream firstWidth firstBound
      curve sameModulus first selected control work address
    fieldSelectedRowIndex capacity stream queryWidth queryBound
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
          data.input data.numerator (firstDivisionControls control work) address) =
      fieldSelectedRowIndex capacity stream queryWidth queryBound
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
          (coordinateWord curve first.x) (coordinateWord curve first.y)
          (firstDivisionControls control work) address) := by
  intro data
  exact seeded_row_index_same (Arithmetic.Sparse.modulus params) capacity seedWithin
    data.input data.numerator (coordinateWord curve first.x) (coordinateWord curve first.y)
    (firstDivisionControls control work) address stream queryWidth queryBound

private lemma original_seeded_field_digit_true (modulus capacity : Nat)
    (within : Nat.le modulus.size capacity)
    (firstX firstY secondX secondY : Fin (Nat.pow 2 capacity))
    (flags : Frame.Controls) (address : Address) (stream : Fin 2) (width : Nat)
    (bounded : Nat.le width 15)
    (active : Control.digitEnabled capacity stream width bounded
      (seededQueryRaw modulus capacity within secondX secondY flags address) = true) :
    Control.digitEnabled capacity stream width bounded
      (seededQueryRaw modulus capacity within firstX firstY flags address) = true := by
  have same := actual_seeded_digit_same modulus capacity within firstX firstY secondX secondY
    flags address stream width bounded
  exact same.trans active

/-- The four unchanged coordinate words supplied to the same selected digit. -/
private def original_affine_digit_words {capacity : Nat} (curve : CurveSpec capacity)
    (first selected : AffinePoint curve.curve) :
    (Fin (Nat.pow 2 capacity) × Fin (Nat.pow 2 capacity)) ×
      (Fin (Nat.pow 2 capacity) × Fin (Nat.pow 2 capacity)) :=
  ((affineDifferenceXWord curve first selected, affineDifferenceYWord curve first selected),
    (coordinateWord curve first.x, coordinateWord curve first.y))

/-- The same active digit before and after the original affine differences. -/
private lemma original_affine_seeded_digit_true (modulus : Nat) {capacity : Nat}
    (seedWithin : Nat.le modulus.size capacity) (curve : CurveSpec capacity)
    (first selected : AffinePoint curve.curve) (flags : Frame.Controls)
    (address : Address) (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15)
    (active : Control.digitEnabled capacity stream width bounded
      (seededQueryRaw modulus capacity seedWithin
        (coordinateWord curve first.x) (coordinateWord curve first.y) flags address) = true) :
    Control.digitEnabled capacity stream width bounded
      (seededQueryRaw modulus capacity seedWithin
        (affineDifferenceXWord curve first selected) (affineDifferenceYWord curve first selected)
        flags address) = true := by
  let words := originalSecondCall[original_affine_digit_words][capacity, curve, first, selected]
  let differenceX := words.1.1
  let differenceY := words.1.2
  let firstX := words.2.1
  let firstY := words.2.2
  exact originalSecondCall[original_seeded_field_digit_true][modulus, capacity, seedWithin,
    differenceX, differenceY, firstX, firstY, flags, address, stream, width, bounded, active]

section ActiveAffineWordFields

variable (params : Arithmetic.Sparse.Parameters)
  {capacity : Nat}
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
  (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15)
  (curve : CurveSpec capacity)
  (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
  (first selected : AffinePoint curve.curve) (control work : Bool) (address : Address)
  (active : Control.digitEnabled capacity stream width bounded
  (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
    (coordinateWord curve first.x) (coordinateWord curve first.y)
    (firstDivisionControls control work) address) = true)
  (selectedDigit : Control.digitEnabled capacity stream width bounded
  (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
    (affineDifferenceXWord curve first selected) (affineDifferenceYWord curve first selected)
    (firstDivisionControls control work) address) = true)

private lemma first_active_affine_input_at_modulus :
    let movedFirst := MeasuredPointAddition.affineAtModulus curve sameModulus.symm first
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selected
    ((affineDifferenceXWord curve first selected).val : ZMod (Arithmetic.Sparse.modulus params)) =
      movedFirst.x - movedSelected.x := by
  let modulus := Arithmetic.Sparse.modulus params
  let movedModulus := sameModulus.symm
  have differences := originalSecondCall[first_difference_words_at_modulus][capacity, curve,
    modulus, movedModulus, first, selected]
  exact pair_first_eq differences

include selectedDigit in
private lemma first_active_affine_numerator_at_modulus :
    let movedFirst := MeasuredPointAddition.affineAtModulus curve sameModulus.symm first
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selected
    ((affineFirstDivisionWord params within seedWithin stream width bounded curve first selected
      (firstDivisionControls control work) address).val : ZMod (Arithmetic.Sparse.modulus params)) =
      (movedFirst.y - movedSelected.y) * (movedFirst.x - movedSelected.x)⁻¹ := by
  let flags := firstDivisionControls control work
  have quotient := originalSecondCall[first_affine_selected_word_at_actual_modulus][params,
    capacity, within, seedWithin, stream, width, bounded, curve, sameModulus, first, selected,
    flags, address]
  exact quotient.trans (ite_eq_left selectedDigit)

include selectedDigit in
private lemma active_affine_word_fields_of_digit :
    let data := affineFirstDivisionInput params within seedWithin stream width bounded curve
      sameModulus first selected control work address
    let movedFirst := MeasuredPointAddition.affineAtModulus curve sameModulus.symm first
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selected
    fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity data.input data.numerator =
      (movedFirst.x - movedSelected.x,
        (movedFirst.y - movedSelected.y) * (movedFirst.x - movedSelected.x)⁻¹) := by
  intro data movedFirst movedSelected
  have inputField := originalSecondCall[first_active_affine_input_at_modulus][params, capacity,
    curve, sameModulus, first, selected]
  have numeratorField := originalSecondCall[first_active_affine_numerator_at_modulus][params,
    capacity, within, seedWithin, stream, width, bounded, curve, sameModulus, first, selected,
    control, work, address, selectedDigit]
  exact Prod.ext inputField numeratorField

include active in
private lemma active_affine_word_fields :
    let data := affineFirstDivisionInput params within seedWithin stream width bounded curve
      sameModulus first selected control work address
    let movedFirst := MeasuredPointAddition.affineAtModulus curve sameModulus.symm first
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selected
    fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity data.input data.numerator =
      (movedFirst.x - movedSelected.x,
        (movedFirst.y - movedSelected.y) * (movedFirst.x - movedSelected.x)⁻¹) := by
  let flags := firstDivisionControls control work
  let modulus := Arithmetic.Sparse.modulus params
  have selectedDigit := originalSecondCall[original_affine_seeded_digit_true][modulus, capacity,
    seedWithin, curve, first, selected, flags, address, stream, width, bounded, active]
  exact originalSecondCall[active_affine_word_fields_of_digit][params, capacity, within, seedWithin,
    stream, width, bounded, curve, sameModulus, first, selected, control, work, address,
    selectedDigit]

end ActiveAffineWordFields

/-- The finite seed whose C/W/address are exactly the original numerical input fields. -/
private def pointInputRaw {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (data : CanonicalInput params capacity) (input numerator : Fin (Nat.pow 2 capacity)) :
    Raw capacity :=
  seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
    input numerator (firstDivisionControls data.control data.work) data.address

private lemma point_input_row_representation
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} (curve : CurveSpec capacity)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (selected : AffinePoint curve.curve)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15)
    (data : CanonicalInput params capacity) (firstX firstY : Fin (Nat.pow 2 capacity))
    (represented : selected.toMathlib = fieldSelectedRowIndex capacity stream width bounded
      (pointInputRaw seedWithin data firstX firstY) • point) :
    selected.toMathlib = fieldSelectedRowIndex capacity stream width bounded
      (pointInputRaw seedWithin data data.input data.numerator) • point := by
  have same := seeded_row_index_same (Arithmetic.Sparse.modulus params) capacity seedWithin
    data.input data.numerator firstX firstY (firstDivisionControls data.control data.work)
    data.address stream width bounded
  exact represented.trans (congrArg (fun index : Nat => index • point) same).symm

private lemma point_input_digit_same
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15)
    (data : CanonicalInput params capacity) (firstX firstY : Fin (Nat.pow 2 capacity)) :
    Control.digitEnabled capacity stream width bounded
        (pointInputRaw seedWithin data data.input data.numerator) =
      Control.digitEnabled capacity stream width bounded
        (pointInputRaw seedWithin data firstX firstY) := by
  exact actual_seeded_digit_same (Arithmetic.Sparse.modulus params) capacity seedWithin
    data.input data.numerator firstX firstY (firstDivisionControls data.control data.work)
    data.address stream width bounded

/-- The original lookup row's actual multiple of the same stored group point. -/
private def fieldRowPoint {capacity : Nat} (curve : CurveSpec capacity)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (index : Nat) :
    ClassicalAlgorithms.EllipticCurve.Point curve :=
  SMul.smul (M := Nat) (α := ClassicalAlgorithms.EllipticCurve.Point curve) index point

private lemma finite_blank_congr {capacity : Nat}
    {firstX firstY secondX secondY : Fin (Nat.pow 2 capacity)}
    {firstFlags secondFlags : Frame.Controls} {firstAddress secondAddress : Address}
    (x : firstX = secondX) (y : firstY = secondY)
    (flags : firstFlags = secondFlags) (address : firstAddress = secondAddress) :
    Seed.blank (capacity := capacity) firstX firstY firstFlags (firstAddress, 0) =
      Seed.blank (capacity := capacity) secondX secondY secondFlags (secondAddress, 0) := by
  subst firstX
  subst firstY
  subst firstFlags
  subst firstAddress
  rfl

private lemma blank_eq_of_point_fields (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selected : AffinePoint curve.curve) (output : Finish.WordInputs params capacity)
    (control work : Bool) (address : Address)
    (fields : fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
        output.input output.numerator =
      fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
        (pointAdditionWords curve first selected).1 (pointAdditionWords curve first selected).2)
    (flags : output.flags = firstDivisionControls control work)
    (sameAddress : output.address = address) :
    Seed.blank output.input output.numerator output.flags (output.address, 0) =
      Seed.blank (pointAdditionWords curve first selected).1
        (pointAdditionWords curve first selected).2 (firstDivisionControls control work)
        (address, 0) := by
  have bounds := point_addition_words_bounds params curve sameModulus first selected
  have x := finite_word_eq_of_field output.inputBound bounds.1
    (congrArg (fun values : ZMod (Arithmetic.Sparse.modulus params) ×
      ZMod (Arithmetic.Sparse.modulus params) => values.1) fields)
  have y := finite_word_eq_of_field output.numeratorBound bounds.2
    (congrArg (fun values : ZMod (Arithmetic.Sparse.modulus params) ×
      ZMod (Arithmetic.Sparse.modulus params) => values.2) fields)
  exact finite_blank_congr x y flags sameAddress

private lemma disabled_first_output_input (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15)
    (data : CanonicalInput params capacity)
    (inactive : Control.digitEnabled capacity stream width bounded
      (pointInputRaw seedWithin data data.input data.numerator) = false) :
    firstDivisionOutputInput params within seedWithin stream width bounded data = data := by
  cases data with
  | mk input numerator control work address inputBound numeratorBound =>
      dsimp only [pointInputRaw, firstDivisionControls] at inactive
      simp only [firstDivisionOutputInput, firstDivisionWord, inactive,
        Bool.false_eq_true, ↓reduceIte]

private lemma point_input_raw_congr
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    {first second : CanonicalInput params capacity} (same : first = second) :
    pointInputRaw seedWithin first first.input first.numerator =
      pointInputRaw seedWithin second second.input second.numerator := by
  exact congrArg (fun values : CanonicalInput params capacity =>
    pointInputRaw seedWithin values values.input values.numerator) same

private lemma disabled_first_prefix_label
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (width : Nat) (bounded : Nat.le width 15) (sameWidth : physical.width = width)
    (data : CanonicalInput params capacity)
    (inactive : Control.digitEnabled capacity physical.stream width bounded
      (pointInputRaw physical.inversionWithin data data.input data.numerator) = false) :
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        data.input
        (firstDivisionWord params physical.within physical.inversionWithin
          physical.stream physical.width physical.widthBound
          data.input data.numerator (firstDivisionControls data.control data.work) data.address)
        (firstDivisionControls data.control data.work) data.address =
      Seed.seeded physical data.input data.numerator (firstDivisionControls data.control data.work)
        (data.address, 0) := by
  have off : Control.digitEnabled capacity physical.stream physical.width physical.widthBound
      (pointInputRaw physical.inversionWithin data data.input data.numerator) = false := by
    simpa only [sameWidth] using inactive
  have same := disabled_first_output_input params physical.within physical.inversionWithin
    physical.stream physical.width physical.widthBound data off
  have preserved := point_input_raw_congr physical.inversionWithin same
  exact preserved

end Query.Sparse.Inputs

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
