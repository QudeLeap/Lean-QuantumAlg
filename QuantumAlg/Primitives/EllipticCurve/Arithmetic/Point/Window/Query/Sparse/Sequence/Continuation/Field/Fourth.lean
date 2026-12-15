/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Selection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Exceptional.Modular

/-!
# The actual exceptional and reflection output in the original field

The genuine fourth group consumes the existing exceptional input and
returns its original complete word record. Its field coordinates are
the selected exceptional column addition and the same selected minus-one
reflection. The original N remains arbitrary at this interface; it is
not replaced by a caller-supplied normal-execution certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The two field coordinates of the original exceptional addition and enabled reflection. -/
def fourthFieldPair (modulus : Nat) (input numerator column : ZMod modulus)
    (selected normal : Bool) : ZMod modulus × ZMod modulus :=
  ((if selected then -1 - input else input),
    (if selected && !normal then column + numerator else numerator))

private lemma exceptional_output_y_field (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table : Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
      Fin (Nat.pow 2 capacity))
    (canonical : ∀ top row, Nat.lt (table top row).val (Arithmetic.Sparse.modulus params))
    (data : Finish.WordInputs params capacity) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    ((exceptionalOutputWord params within stream highRemaining lowWidth bounded fits table
      data).val : ZMod (Arithmetic.Sparse.modulus params)) =
      selectedFieldSum params
        (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.numerator
        (Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial &&
          !data.flags.2.1) := by
  intro initial
  have word := exceptionalOutputWord_eq_modularWord params within stream highRemaining lowWidth
    bounded fits table canonical data
  have casted := congrArg
    (fun value : Fin (Nat.pow 2 capacity) =>
      (value.val : ZMod (Arithmetic.Sparse.modulus params))) word
  exact casted.trans (exceptional_modular_word_field params within stream
    highRemaining lowWidth bounded fits table data)

private lemma reflection_field_digit_congr {modulus : Nat}
    {input output : ZMod modulus} {actual expected : Bool}
    (reflected : output = if actual then -1 - input else input)
    (same : actual = expected) :
    output = if expected then -1 - input else input := by
  rw [← same]
  exact reflected

private lemma reflected_exceptional_x_field
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table : Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
      Fin (Nat.pow 2 capacity))
    (canonical : ∀ top row, Nat.lt (table top row).val (Arithmetic.Sparse.modulus params))
    (data : Finish.WordInputs params capacity)
    (sameStream : physical.stream = stream)
    (sameWidth : physical.width = Nat.add highRemaining lowWidth) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let exceptional := exceptionalOutputInput params physical.within stream highRemaining
      lowWidth bounded fits table canonical data
    ((reflectionStepWord physical exceptional).val : ZMod (Arithmetic.Sparse.modulus params)) =
      if Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial then
        -1 - (data.input.val : ZMod (Arithmetic.Sparse.modulus params))
      else (data.input.val : ZMod (Arithmetic.Sparse.modulus params)) := by
  intro initial exceptional
  let after := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
    data.input exceptional.numerator data.flags data.address
  have reflected := reflection_step_word_field physical exceptional
  have digit := actual_seeded_digit_same (Arithmetic.Sparse.modulus params) capacity
    data.seedWithin data.input exceptional.numerator data.input data.numerator data.flags
    data.address physical.stream physical.width physical.widthBound
  have same : Control.digitEnabled capacity physical.stream physical.width physical.widthBound
      after = Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth)
        bounded initial := by
    simpa only [sameStream, sameWidth, after, initial, seededQueryRaw] using digit
  exact reflection_field_digit_congr reflected same

/-- The actual complete fourth group has the original two finite field coordinates. -/
lemma fourth_group_output_field {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (source : Inputs capacity ctx) (store : Store ctx) (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) store
      (Arithmetic.Sparse.modulus params))
    (sameStream : physical.stream = source.stream)
    (sameWidth : physical.width = Nat.add source.highRemaining source.lowWidth) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let selected := Control.digitEnabled capacity source.stream
      (Nat.add source.highRemaining source.lowWidth) source.bounded initial
    let table := RuntimeTable.storedWordTable (source.parameters 3) store
    let column := Query.selectedWord source.stream source.highRemaining source.lowWidth
      source.bounded table initial
    let output := fourthGroupOutput physical source store data storage
    ((output.input.val : ZMod (Arithmetic.Sparse.modulus params)),
      (output.numerator.val : ZMod (Arithmetic.Sparse.modulus params))) =
      fourthFieldPair (Arithmetic.Sparse.modulus params) (data.input.val : ZMod _)
        (data.numerator.val : ZMod _) (column.val : ZMod _) selected data.flags.2.1 := by
  intro initial selected table column output
  have x := reflected_exceptional_x_field physical source.stream source.highRemaining
    source.lowWidth source.bounded source.fits table storage.canonical data sameStream sameWidth
  have y := exceptional_output_y_field params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits table storage.canonical data
  exact Prod.ext x y

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
