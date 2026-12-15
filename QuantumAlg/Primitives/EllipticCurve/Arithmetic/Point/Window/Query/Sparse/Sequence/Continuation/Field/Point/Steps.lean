/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Coordinates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Tail
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Flags

/-! # The selected point calculation and retained label on the original tail -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

namespace Query.Sparse.Inputs

/-- The chronological original field subcalculations as one actual numerical value. -/
private def pointFieldSteps {p : Nat} (curve : PrimeFieldShortWeierstrass p)
    (point : AffinePoint curve) (selected : Bool) (input numerator : ZMod p) : ZMod p × ZMod p :=
  letI : Fact p.Prime := ⟨curve.prime⟩
  let third := thirdFieldX p input numerator (3 * point.x) selected
  pointFieldTail curve point selected third (selectedFieldProduct p selected third numerator)

private lemma field_steps_digit_congr {p : Nat} (curve : PrimeFieldShortWeierstrass p)
    (point : AffinePoint curve) (input numerator : ZMod p)
    {first second : Bool} (same : first = second) :
    pointFieldSteps curve point first input numerator =
      pointFieldSteps curve point second input numerator := by
  exact congrArg (fun enabled : Bool => pointFieldSteps curve point enabled input numerator) same

/-- Original finite input digit and word casts feeding the chronological field calculations. -/
private def pointInputFieldSteps {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    (curve : PrimeFieldShortWeierstrass (Arithmetic.Sparse.modulus params))
    (point : AffinePoint curve)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15)
    (data : CanonicalInput params capacity) (firstX firstY : Fin (Nat.pow 2 capacity)) :
    ZMod (Arithmetic.Sparse.modulus params) × ZMod (Arithmetic.Sparse.modulus params) :=
  let initial := pointInputRaw seedWithin data firstX firstY
  let fields := fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
    data.input data.numerator
  pointFieldSteps curve point (Control.digitEnabled capacity stream width bounded initial)
    fields.1 fields.2

private lemma point_input_field_steps_digit
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    (curve : PrimeFieldShortWeierstrass (Arithmetic.Sparse.modulus params))
    (point : AffinePoint curve)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15)
    (data : CanonicalInput params capacity) (firstX firstY : Fin (Nat.pow 2 capacity))
    {selected : Bool}
    (digit : Control.digitEnabled capacity stream width bounded
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin firstX firstY
        (firstDivisionControls data.control data.work) data.address) = selected) :
    pointInputFieldSteps curve point seedWithin stream width bounded data firstX firstY =
      pointFieldSteps curve point selected
        (fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
          data.input data.numerator).1
        (fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
          data.input data.numerator).2 := by
  exact field_steps_digit_congr curve point
    (fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
      data.input data.numerator).1
    (fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
      data.input data.numerator).2 digit

private lemma field_steps_true_decomposition {p : Nat}
    (curve : PrimeFieldShortWeierstrass p) [Fact p.Prime] (point : AffinePoint curve)
    (x y : ZMod p) :
    pointFieldSteps curve point true (x - point.x) ((y - point.y) * (x - point.x)⁻¹) =
      MeasuredPointAddition.fieldSchedule curve point true x y := by
  simpa only [pointFieldSteps, ↓reduceIte, div_eq_mul_inv, sub_eq_add_neg] using
    (original_fieldSchedule_eq_field_steps (p := p) curve point true x y).symm

private lemma actual_tail_field_steps {p : Nat} (curve : PrimeFieldShortWeierstrass p)
    [Fact p.Prime] (point : AffinePoint curve)
    {input numerator current column : ZMod p} {selected : Bool} {output : ZMod p × ZMod p}
    (tail : output = pointFieldTail curve point selected current
      (selectedFieldProduct p selected current numerator))
    (square : current = thirdFieldX p input numerator column selected)
    (columnValue : column = 3 * point.x) :
    output = pointFieldSteps curve point selected input numerator := by
  subst column
  subst current
  exact tail

private lemma affine_fields_field_steps {p : Nat} (curve : PrimeFieldShortWeierstrass p)
    [Fact p.Prime] (first selected : AffinePoint curve) (domain : GenericAddDomain first selected)
    {input numerator : ZMod p}
    (words : (input, numerator) = (first.x - selected.x,
      (first.y - selected.y) * (first.x - selected.x)⁻¹)) :
    pointFieldSteps curve selected true input numerator =
      (QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddX curve first selected,
        QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.genericAddY curve first selected) := by
  have x := pair_first_eq words
  have y := pair_second_eq words
  dsimp only at x y
  subst input
  subst numerator
  exact (field_steps_true_decomposition (p := p) curve selected first.x first.y).trans
    (MeasuredPointAddition.fieldSchedule_true curve first selected domain)

private lemma affine_first_field_steps (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (stream : Fin 2) (firstWidth : Nat) (firstBound : Nat.le firstWidth 15)
    (queryWidth : Nat) (queryBound : Nat.le queryWidth 15) (widths : firstWidth = queryWidth)
    (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selected : AffinePoint curve.curve) (domain : GenericAddDomain first selected)
    (control work : Bool) (address : Address)
    (active : Control.digitEnabled capacity stream queryWidth queryBound
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (coordinateWord curve first.x) (coordinateWord curve first.y)
        (firstDivisionControls control work) address) = true) :
    let data := affineFirstDivisionInput params within seedWithin stream firstWidth firstBound curve
      sameModulus first selected control work address
    let _initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (coordinateWord curve first.x) (coordinateWord curve first.y)
      (firstDivisionControls control work) address
    let movedCurve := MeasuredPointAddition.curveAtModulus curve sameModulus.symm
    let _movedFirst := MeasuredPointAddition.affineAtModulus curve sameModulus.symm first
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selected
    letI : Fact (Arithmetic.Sparse.modulus params).Prime := ⟨movedCurve.prime⟩
    pointInputFieldSteps movedCurve movedSelected seedWithin stream queryWidth queryBound
        data (coordinateWord curve first.x) (coordinateWord curve first.y) =
      fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
        (pointAdditionWords curve first selected).1
        (pointAdditionWords curve first selected).2 := by
  intro data initial movedCurve movedFirst movedSelected
  let : Fact (Arithmetic.Sparse.modulus params).Prime := ⟨movedCurve.prime⟩
  have originalActive : Control.digitEnabled capacity stream firstWidth firstBound initial = true :=
    by simpa only [widths] using active
  have words := active_affine_word_fields params within seedWithin stream firstWidth firstBound
    curve sameModulus first selected control work address originalActive
  have mathematical := affine_fields_field_steps movedCurve movedFirst movedSelected
    (affine_domain_at_modulus curve (Arithmetic.Sparse.modulus params) sameModulus.symm
      first selected domain) words
  have target := point_addition_words_field curve (Arithmetic.Sparse.modulus params)
    sameModulus.symm first selected
  have enabled := point_input_field_steps_digit movedCurve movedSelected seedWithin
    stream queryWidth queryBound data (coordinateWord curve first.x)
    (coordinateWord curve first.y) active
  exact enabled.trans (mathematical.trans target.symm)

private lemma point_input_steps_of_actual_fields
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    (curve : PrimeFieldShortWeierstrass (Arithmetic.Sparse.modulus params))
    (point : AffinePoint curve)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15)
    (data : CanonicalInput params capacity) (firstX firstY : Fin (Nat.pow 2 capacity))
    {output : ZMod (Arithmetic.Sparse.modulus params) × ZMod (Arithmetic.Sparse.modulus params)}
    {current column : ZMod (Arithmetic.Sparse.modulus params)} {selected : Bool} :
    letI : Fact (Arithmetic.Sparse.modulus params).Prime := ⟨curve.prime⟩
    output = pointFieldTail curve point selected current
        (selectedFieldProduct (Arithmetic.Sparse.modulus params) selected current
          (fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
            data.input data.numerator).2) →
    current = thirdFieldX (Arithmetic.Sparse.modulus params)
        (fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
          data.input data.numerator).1
        (fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
          data.input data.numerator).2 column selected →
    column = 3 * point.x →
    selected = Control.digitEnabled capacity stream width bounded
      (pointInputRaw seedWithin data firstX firstY) →
    output = pointInputFieldSteps curve point seedWithin stream width bounded
      data firstX firstY := by
  let : Fact (Arithmetic.Sparse.modulus params).Prime := ⟨curve.prime⟩
  intro tail square columnValue digit
  have steps := actual_tail_field_steps curve point tail square columnValue
  have same := point_input_field_steps_digit curve point seedWithin stream width bounded
    data firstX firstY digit.symm
  exact steps.trans same.symm

private lemma first_returned_tail_flags_address
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (firstSeed : Raw capacity) (firstOutcome : Fin (Nat.pow 2 capacity))
    (third : source.Outcome (services := services) 2)
    (secondSeed : Raw capacity) (secondOutcome : Fin (Nat.pow 2 capacity))
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4) (data : CanonicalInput params capacity)
    (storage3 : RuntimeTable.CycleStorage (source.parameters 3) original.1
      (Arithmetic.Sparse.modulus params)) :
    let output := firstReturnedTailOutput (services := services) physical source original paths
      firstSeed firstOutcome third secondSeed secondOutcome exceptional fourth data storage3
    output.flags = firstDivisionControls data.control data.work ∧
      output.address = data.address := by
  intro output
  let first := source.clearedDivisionRecord physical original paths firstSeed firstOutcome
  let path := Call.Sparse.Multiplication.multiplicationOutcomePath
    (services := services) physical secondSeed secondOutcome
  have firstStorage := first_cleared_division_cycle_storage (services := services)
    physical source original paths firstSeed firstOutcome 3 storage3
  have storage := third_complete_returned_cycle_storage (services := services)
    physical source first third path 3 firstStorage
  have cleared := multiplication_exceptional_reflection_normal_zero physical source first.1 data
    (RuntimeTable.storedWordTable (source.parameters 3)
      (thirdCompleteReturned (services := services) physical source first third path).1)
    storage.canonical
  exact ⟨Prod.ext rfl (Prod.ext cleared rfl), rfl⟩

end Query.Sparse.Inputs

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
