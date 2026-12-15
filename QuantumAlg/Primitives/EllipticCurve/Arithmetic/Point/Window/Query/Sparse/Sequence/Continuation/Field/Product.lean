/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Words
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Seed

/-!
# Field interpretation of the actual third query, square and measured product

The original selected word is added before subtracting the square. The
same original digit and the resulting nonzero X select the second Call.
Every finite left side is the existing complete numerical producer;
the field calculations state the same chronological arithmetic without
an operator, state, execution premise or replacement lookup table.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The original third selected field sum followed by the same selected square subtraction. -/
def thirdFieldX (modulus : Nat) (input numerator column : ZMod modulus) (selected : Bool) :
    ZMod modulus :=
  let shifted := if selected then column + input else input
  if selected then shifted - numerator ^ 2 else shifted

/-- The independent field product selected by the original digit and resulting nonzero X. -/
def selectedFieldProduct (modulus : Nat) (selected : Bool) (input numerator : ZMod modulus) :
    ZMod modulus :=
  if MeasuredPointAddition.normalControl selected input then numerator * input else numerator

private lemma third_field_query_square (modulus : Nat)
    {input column shifted : ZMod modulus} (numerator : ZMod modulus) (selected : Bool)
    (query : shifted = if selected then column + input else input) :
    (if selected then shifted - numerator ^ 2 else shifted) =
      thirdFieldX modulus input numerator column selected := by
  exact congrArg
    (fun value : ZMod modulus => if selected then value - numerator ^ 2 else value) query

private lemma aligned_square_result_word_field
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (beforeX afterX numerator : Fin (Nat.pow 2 capacity)) (flags : Frame.Controls)
    (address : Address) (stream : Fin 2) (width : Nat) (bounded : Nat.le width 15)
    (sameStream : physical.stream = stream) (sameWidth : physical.width = width) :
    let before := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin beforeX numerator flags address
    let after := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin afterX numerator flags address
    let original := Control.digitEnabled capacity stream width bounded before
    let current := Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound after
    ((SubtractSquare.resultWord physical afterX numerator current).val :
      ZMod (Arithmetic.Sparse.modulus params)) =
      if original then
        (afterX.val : ZMod (Arithmetic.Sparse.modulus params)) -
          (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) ^ 2
      else (afterX.val : ZMod (Arithmetic.Sparse.modulus params)) := by
  intro before after original current
  have digit := actual_seeded_digit_same (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin afterX numerator beforeX numerator flags address physical.stream
    physical.width physical.widthBound
  have same : current = original := by
    simpa only [sameStream, sameWidth, current, original, before, after, seededQueryRaw] using digit
  have actual := point_square_result_word_zmod physical afterX numerator current
  exact actual.trans (congrArg
    (fun enabled : Bool => if enabled then
      (afterX.val : ZMod (Arithmetic.Sparse.modulus params)) -
        (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) ^ 2
      else (afterX.val : ZMod (Arithmetic.Sparse.modulus params))) same)

private lemma third_square_x_field {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (source : Inputs capacity ctx) (store : Store ctx)
    (input numerator : Fin (Nat.pow 2 capacity)) (flags : Frame.Controls) (address : Address)
    (sameStream : physical.stream = source.stream)
    (sameWidth : physical.width = Nat.add source.highRemaining source.lowWidth) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin input numerator
      flags
      address
    let selected := Control.digitEnabled capacity source.stream
      (Nat.add source.highRemaining source.lowWidth) source.bounded initial
    let table := RuntimeTable.storedWordTable (source.parameters 2) store
    let column := Query.selectedWord source.stream source.highRemaining source.lowWidth
      source.bounded table initial
    ((thirdSquareResultWord physical source store input numerator flags address).val :
      ZMod (Arithmetic.Sparse.modulus params)) =
      thirdFieldX (Arithmetic.Sparse.modulus params) (input.val : ZMod _)
        (numerator.val : ZMod _) (column.val : ZMod _) selected := by
  intro initial selected table column
  let shifted := thirdResultWord params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded table physical.inversionWithin input numerator
    flags address
  have query := third_result_word_field params physical.within source.stream
    source.highRemaining source.lowWidth source.bounded table physical.inversionWithin
    input numerator flags address
  have square := aligned_square_result_word_field physical input shifted numerator
    flags address source.stream
    (Nat.add source.highRemaining source.lowWidth) source.bounded sameStream sameWidth
  have transported := third_field_query_square (Arithmetic.Sparse.modulus params)
    (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) selected query
  exact square.trans transported

/-- The genuine third-query and square output has the same ordered field interpretation. -/
lemma third_multiplication_x_field {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (source : Inputs capacity ctx) (store : Store ctx) (data : CanonicalInput params capacity)
    (sameStream : physical.stream = source.stream)
    (sameWidth : physical.width = Nat.add source.highRemaining source.lowWidth) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin data.input data.numerator
      (firstDivisionControls data.control data.work)
      data.address
    let selected := Control.digitEnabled capacity source.stream
      (Nat.add source.highRemaining source.lowWidth) source.bounded initial
    let table := RuntimeTable.storedWordTable (source.parameters 2) store
    let column := Query.selectedWord source.stream source.highRemaining source.lowWidth
      source.bounded table initial
    ((thirdMultiplicationNumbers physical source store data).x.val :
      ZMod (Arithmetic.Sparse.modulus params)) =
      thirdFieldX (Arithmetic.Sparse.modulus params) (data.input.val : ZMod _)
        (data.numerator.val : ZMod _) (column.val : ZMod _) selected := by
  intro initial selected table column
  have first := congrArg (fun word : Fin (Nat.pow 2 capacity) =>
    (word.val : ZMod (Arithmetic.Sparse.modulus params)))
    (thirdMultiplicationNumbers_x_eq physical source store data)
  exact first.trans (third_square_x_field physical source store data.input data.numerator
    (firstDivisionControls data.control data.work) data.address sameStream sameWidth)

/-- The actual second-Call selector is precisely the original field normal predicate. -/
lemma third_multiplication_normal_field {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (source : Inputs capacity ctx) (store : Store ctx) (data : CanonicalInput params capacity)
    (sameStream : physical.stream = source.stream)
    (sameWidth : physical.width = Nat.add source.highRemaining source.lowWidth) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin data.input data.numerator
      (firstDivisionControls data.control data.work)
      data.address
    let selected := Control.digitEnabled capacity source.stream
      (Nat.add source.highRemaining source.lowWidth) source.bounded initial
    let numbers := thirdMultiplicationNumbers physical source store data
    numbers.normal = MeasuredPointAddition.normalControl selected
      (numbers.x.val : ZMod (Arithmetic.Sparse.modulus params)) := by
  intro initial selected numbers
  let current := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin numbers.x data.numerator (firstDivisionControls data.control data.work)
    data.address
  have digit := actual_seeded_digit_same (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin numbers.x data.numerator data.input data.numerator
    (firstDivisionControls data.control data.work) data.address physical.stream physical.width
    physical.widthBound
  have same : Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound current = selected := by
    simpa only [sameStream, sameWidth, current, selected, initial,
      seededQueryRaw] using digit
  have actual := point_word_normal_control (Arithmetic.Sparse.modulus params) numbers.x
    (thirdMultiplicationNumbers_x_lt physical source store data)
    (Control.digitEnabled capacity physical.stream physical.width physical.widthBound current)
  exact actual.trans (congrArg
    (fun enabled : Bool => MeasuredPointAddition.normalControl enabled
      (numbers.x.val : ZMod (Arithmetic.Sparse.modulus params))) same)

/-- The same actual second-Call finite Y is the selected field product, on both digit sectors. -/
lemma third_multiplication_y_field {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (source : Inputs capacity ctx) (store : Store ctx) (data : CanonicalInput params capacity)
    (sameStream : physical.stream = source.stream)
    (sameWidth : physical.width = Nat.add source.highRemaining source.lowWidth) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin data.input data.numerator
      (firstDivisionControls data.control data.work)
      data.address
    let selected := Control.digitEnabled capacity source.stream
      (Nat.add source.highRemaining source.lowWidth) source.bounded initial
    let numbers := thirdMultiplicationNumbers physical source store data
    (numbers.y.val : ZMod (Arithmetic.Sparse.modulus params)) =
      selectedFieldProduct (Arithmetic.Sparse.modulus params) selected
        (numbers.x.val : ZMod _) (data.numerator.val : ZMod _) := by
  intro initial selected numbers
  have actual := point_selected_product_word_zmod params physical.within
    numbers.x data.numerator numbers.normal
  have normal := third_multiplication_normal_field physical source store data sameStream sameWidth
  exact actual.trans (congrArg
    (fun enabled : Bool => if enabled then
      (data.numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
        (numbers.x.val : ZMod (Arithmetic.Sparse.modulus params))
      else (data.numerator.val : ZMod (Arithmetic.Sparse.modulus params))) normal)

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
