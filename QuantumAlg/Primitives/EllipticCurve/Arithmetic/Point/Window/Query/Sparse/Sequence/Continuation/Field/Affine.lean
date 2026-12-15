/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Affine.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Tail
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Storage
import Mathlib.Tactic.Ring

/-!
# The actual complete tail and the original represented affine field calculation

Every exceptional and final column is read in the actual complete second
Call return. The original complete TableValue supplies that same affine
row internally. The genuine normal selector and numerical product then
identify the original independent field tail, without any child action
or returned-store certificate supplied by the final caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve

private lemma point_tail_pair_eq_original {p : Nat}
    (curve : PrimeFieldShortWeierstrass p) [Fact p.Prime] (point : AffinePoint curve)
    (selected : Bool) (input numerator : ZMod p) :
    pointTailFieldPair p input numerator (-MeasuredPointAddition.exceptionalSlope curve point)
        (point.x + 1) (-point.y) selected
        (MeasuredPointAddition.normalControl selected input) =
      pointFieldTail curve point selected input numerator := by
  dsimp only [pointTailFieldPair, fourthFieldPair, pointFieldTail]
  split_ifs <;> apply Prod.ext <;> ring

private lemma interpret_complete_tail_field {p : Nat}
    (curve : PrimeFieldShortWeierstrass p) [Fact p.Prime] (point : AffinePoint curve)
    {input actualY product column3 column4 column5 : ZMod p}
    {actual selected normal : Bool} {output : ZMod p × ZMod p}
    (actualOutput : output =
      pointTailFieldPair p input actualY column3 column4 column5 actual normal)
    (sameDigit : actual = selected)
    (normalValue : normal = MeasuredPointAddition.normalControl selected input)
    (productValue : actualY = product)
    (thirdColumn : column3 = -MeasuredPointAddition.exceptionalSlope curve point)
    (fourthColumn : column4 = point.x + 1) (fifthColumn : column5 = -point.y) :
    output = pointFieldTail curve point selected input product := by
  subst actual
  subst normal
  subst actualY
  subst column3
  subst column4
  subst column5
  exact actualOutput.trans (point_tail_pair_eq_original curve point selected input product)

private def representedTailFieldPair {p : Nat} (curve : PrimeFieldShortWeierstrass p)
    [Fact p.Prime] (point : AffinePoint curve) (selected : Bool)
    (words : ZMod p × ZMod p) : ZMod p × ZMod p :=
  pointFieldTail curve point selected words.1 (selectedFieldProduct p selected words.1 words.2)

section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {History : Type}
  (physical : Call.Sparse.Parameters params capacity ctx)
  (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
  (sameWidth : physical.width = Nat.add highRemaining lowWidth)
  (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
  (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
    (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
  (feedback : Sampling.Storage.Frame ctx capacity capacity (Nat.pow 2 lowWidth))
  (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
    curve.field.modulus) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
  (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
    curve table point original.1)
  (data : CanonicalInput params capacity) (selectedPoint : AffinePoint curve.curve)

private def AllocatedThirdCompleteTailField : Prop :=
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin data.input data.numerator
      (firstDivisionControls data.control data.work) data.address
    let selected := Control.digitEnabled capacity physical.stream
      (Nat.add highRemaining lowWidth) bounded initial
    let transported := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selectedPoint
    let transportedCurve := MeasuredPointAddition.curveAtModulus curve sameModulus.symm
    ∀ third : source.Outcome (services := services) 2,
    ∀ path : Call.ResetOutcome (services := services) physical.frame,
    ∀ exceptional : source.Outcome (services := services) 3,
    ∀ fourth : source.Outcome (services := services) 4,
    selectedPoint.toMathlib =
      fieldSelectedRowIndex capacity physical.stream (Nat.add highRemaining lowWidth)
        bounded initial • point →
    let storage3 := allocated_query_storage params physical.sameWires physical.stream
      highRemaining lowWidth bounded fits table feedback curve sameModulus point
      original.1 values 3
    let output := thirdCompleteTailOutput (services := services) physical source original third path
      exceptional fourth data storage3
    let numbers := thirdMultiplicationNumbers physical source original.1 data
    let fieldWords := fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
        numbers.x data.numerator
    letI : Fact (Arithmetic.Sparse.modulus params).Prime := ⟨transportedCurve.prime⟩
    fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
        output.input output.numerator =
      representedTailFieldPair transportedCurve transported selected fieldWords

include sameWidth in
/-- The actual complete second-Call tail is the same original represented affine field tail. -/
lemma allocated_third_complete_tail_field :
    AllocatedThirdCompleteTailField physical bounded fits table feedback curve sameModulus point
      original values data selectedPoint := by
  unfold AllocatedThirdCompleteTailField
  intro source initial selected transported transportedCurve third path exceptional fourth
    represented storage3 output numbers fieldWords
  let returned := thirdCompleteReturned (services := services) physical source original third path
  let : Fact (Arithmetic.Sparse.modulus params).Prime := ⟨transportedCurve.prime⟩
  have storage := third_complete_returned_cycle_storage (services := services)
    physical source original third path 3 storage3
  have actual := point_tail_output_field (services := services) physical source returned.1
    exceptional fourth (thirdMultiplicationOutput physical source original.1 data) storage
    rfl sameWidth
  have digit := multiplication_output_selected_digit_eq physical source original.1 data
  have normal := third_multiplication_normal_field physical source original.1 data rfl sameWidth
  have product := third_multiplication_y_field physical source original.1 data rfl sameWidth
  have column3 := allocated_third_returned_selected_affine_column_field (services := services)
    physical bounded fits table feedback curve sameModulus point original values data selectedPoint
    third path 3 represented
  have column4 := allocated_third_returned_selected_affine_column_field (services := services)
    physical bounded fits table feedback curve sameModulus point original values data selectedPoint
    third path 4 represented
  have column5 := allocated_third_returned_selected_affine_column_field (services := services)
    physical bounded fits table feedback curve sameModulus point original values data selectedPoint
    third path 5 represented
  have interpreted := interpret_complete_tail_field transportedCurve transported actual digit normal
    product column3 column4 column5
  exact interpreted

end

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
