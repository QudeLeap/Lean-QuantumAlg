/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Returned
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Selection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Flags

/-!
# The original represented affine row in the actual second-Call return

The numerical multiplication output changes its two words and N while
preserving the original C/W/address selector. The actual returned Store
retains the same original complete TableValue. Together these identify
each subsequent selected word with the same represented affine point,
without a returned-table or execution certificate from the caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve

private lemma multiplication_output_selected_word_eq
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    (store : Store ctx) (data : CanonicalInput params capacity)
    (table : Bool → Fin (Nat.pow 2 (Nat.add source.highRemaining source.lowWidth)) →
      Fin (Nat.pow 2 capacity)) :
    let output := thirdMultiplicationOutput physical source store data
    Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded table
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin
          output.input output.numerator output.flags output.address) =
      Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded table
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          data.input data.numerator (firstDivisionControls data.control data.work)
          data.address) := by
  intro output
  exact seeded_selected_word_control_work_eq (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin source.stream source.highRemaining source.lowWidth source.bounded
    table output.input output.numerator data.input data.numerator output.flags
    (firstDivisionControls data.control data.work) data.address rfl rfl

/-- The same actual multiplication output retains the digit read by the original input. -/
lemma multiplication_output_selected_digit_eq
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    (store : Store ctx) (data : CanonicalInput params capacity) :
    let output := thirdMultiplicationOutput physical source store data
    Control.digitEnabled capacity source.stream (Nat.add source.highRemaining source.lowWidth)
        source.bounded (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin
          output.input output.numerator output.flags output.address) =
      Control.digitEnabled capacity source.stream (Nat.add source.highRemaining source.lowWidth)
        source.bounded (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
          physical.inversionWithin data.input data.numerator
          (firstDivisionControls data.control data.work) data.address) := by
  intro output
  exact seeded_digit_from_control_work (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin source.stream (Nat.add source.highRemaining source.lowWidth)
    source.bounded output.input output.numerator data.input data.numerator output.flags
    (firstDivisionControls data.control data.work) data.address rfl rfl

private def returnedSelectedWordField
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (source : Inputs capacity ctx) (store : Store ctx) (occurrence : Fin 6)
    (output : Finish.WordInputs params capacity) : ZMod (Arithmetic.Sparse.modulus params) :=
  let words := RuntimeTable.storedWordTable (source.parameters occurrence) store
  let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
    output.seedWithin output.input output.numerator output.flags output.address
  let selected := Query.selectedWord source.stream source.highRemaining
    source.lowWidth source.bounded
    words initial
  (selected.val : ZMod (Arithmetic.Sparse.modulus params))

section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {History : Type}
  (physical : Call.Sparse.Parameters params capacity ctx)
  (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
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

private def AllocatedThirdReturnedSelectedAffineColumnField : Prop :=
  let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
    bounded fits table feedback
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin data.input data.numerator
    (firstDivisionControls data.control data.work) data.address
  let output := thirdMultiplicationOutput physical source original.1 data
  let transported := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selectedPoint
  let transportedCurve := MeasuredPointAddition.curveAtModulus curve sameModulus.symm
  ∀ third : source.Outcome (services := services) 2,
  ∀ path : Call.ResetOutcome (services := services) physical.frame,
  ∀ occurrence : Fin 6,
  selectedPoint.toMathlib =
    (RuntimeTable.index (selectorCoordinates
      (selector capacity physical.stream (Nat.add highRemaining lowWidth) bounded) initial).1
      (selectorCoordinates
        (selector capacity physical.stream (Nat.add highRemaining lowWidth) bounded)
        initial).2).val • point →
    let returned := thirdCompleteReturned (services := services) physical source original third path
    letI : Fact (Arithmetic.Sparse.modulus params).Prime := ⟨transportedCurve.prime⟩
    returnedSelectedWordField source returned.1 occurrence output =
      pointFieldColumns transportedCurve transported (QueryColumns.column occurrence)

include values in
/-- Every subsequent selected word comes from the same original represented affine row. -/
lemma allocated_third_returned_selected_affine_column_field :
    AllocatedThirdReturnedSelectedAffineColumnField physical bounded fits table feedback curve
      sameModulus point original data selectedPoint := by
  unfold AllocatedThirdReturnedSelectedAffineColumnField
  intro source initial output transported transportedCurve third path occurrence represented
    returned
  have actualValues := allocated_third_complete_returned_table_value (services := services)
    physical bounded fits table feedback curve point original values third path
  have field := allocated_selected_affine_column_field physical.sameWires physical.stream
    bounded fits table feedback curve (Arithmetic.Sparse.modulus params) sameModulus.symm point
    returned.1 actualValues selectedPoint occurrence initial represented
  have word := multiplication_output_selected_word_eq physical source original.1 data
    (RuntimeTable.storedWordTable (source.parameters occurrence) returned.1)
  have casted := word_field_eq (modulus := Arithmetic.Sparse.modulus params) word
  have actual := Eq.trans casted field
  exact actual

end

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
