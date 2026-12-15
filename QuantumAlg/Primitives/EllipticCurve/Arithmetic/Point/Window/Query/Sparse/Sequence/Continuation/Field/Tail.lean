/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Fourth
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Finish
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Selection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Flags
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Tail.Column

/-!
# The actual exceptional, reflection and final-query field output

The final two queries read their same protected original columns after the
real exceptional-query Store and the four native instructions. Their digit
still reads only the original C/W/address. All read preservation is proved
internally from those actual records, including arbitrary original N.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The original field computations following the actual multiplication return. -/
def pointTailFieldPair (modulus : Nat) (input numerator column3 column4 column5 : ZMod modulus)
    (selected normal : Bool) : ZMod modulus × ZMod modulus :=
  let fourth := fourthFieldPair modulus input numerator column3 selected normal
  ((if selected then column4 + fourth.1 else fourth.1),
    (if selected then column5 + fourth.2 else fourth.2))

private lemma compose_fourth_finish_fields {modulus : Nat}
    {input numerator column3 column4 column5 afterX afterY current4 current5 : ZMod modulus}
    {normal selected current : Bool} {output : ZMod modulus × ZMod modulus}
    (finished : output = ((if current then current4 + afterX else afterX),
      (if current then current5 + afterY else afterY)))
    (fourth : (afterX, afterY) = fourthFieldPair modulus input numerator column3 selected normal)
    (sameDigit : current = selected) (same4 : current4 = column4) (same5 : current5 = column5) :
    output =
      pointTailFieldPair modulus input numerator column3 column4 column5 selected normal := by
  cases sameDigit
  cases same4
  cases same5
  exact finished.trans (congrArg
    (fun pair : ZMod modulus × ZMod modulus =>
      ((if selected then column4 + pair.1 else pair.1),
        (if selected then column5 + pair.2 else pair.2))) fourth)

private lemma fourth_group_selected_digit
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    (store : Store ctx) (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) store
      (Arithmetic.Sparse.modulus params)) :
    let after := fourthGroupOutput physical source store data storage
    Control.digitEnabled capacity source.stream (Nat.add source.highRemaining source.lowWidth)
        source.bounded (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
          after.seedWithin after.input after.numerator after.flags after.address) =
      Control.digitEnabled capacity source.stream (Nat.add source.highRemaining source.lowWidth)
        source.bounded (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
          data.seedWithin data.input data.numerator data.flags data.address) := by
  intro after
  exact seeded_digit_from_control_work (Arithmetic.Sparse.modulus params) capacity
    data.seedWithin source.stream (Nat.add source.highRemaining source.lowWidth) source.bounded
    after.input after.numerator data.input data.numerator after.flags data.flags
    data.address rfl rfl

private lemma fourth_group_selected_word
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    (store : Store ctx) (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) store
      (Arithmetic.Sparse.modulus params))
    (table : Bool → Fin (Nat.pow 2 (Nat.add source.highRemaining source.lowWidth)) →
      Fin (Nat.pow 2 capacity)) :
    let after := fourthGroupOutput physical source store data storage
    Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded table
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
          after.seedWithin after.input after.numerator after.flags after.address) =
      Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded table
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
          data.seedWithin data.input data.numerator data.flags data.address) := by
  intro after
  exact seeded_selected_word_control_work_eq (Arithmetic.Sparse.modulus params) capacity
    data.seedWithin source.stream source.highRemaining source.lowWidth source.bounded table
    after.input after.numerator data.input data.numerator after.flags data.flags
    data.address rfl rfl

private lemma point_tail_selected_word
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel} (store : Store ctx)
    (third : source.Outcome (services := services) 3) (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) store
      (Arithmetic.Sparse.modulus params)) (next : Fin 6) :
    let returned := (controlledReflectionRecord (services := services) physical
      (source.queryReturnedStore params physical.within (services := services) 3 store third)).1
    let after := fourthGroupOutput physical source store data storage
    Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
        (RuntimeTable.storedWordTable (source.parameters next) returned)
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
          after.seedWithin after.input after.numerator after.flags after.address) =
      Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
        (RuntimeTable.storedWordTable (source.parameters next) store)
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
          data.seedWithin data.input data.numerator data.flags data.address) := by
  intro returned after
  have native := controlledReflectionRecord_store (services := services) physical
    (source.queryReturnedStore params physical.within (services := services) 3 store third)
  have read := congrArg
    (fun state : Store ctx => state.read (source.parameters next).source) native
  have retained := sparse_query_returned_source_read (services := services)
    physical source 3 next store third
  have table := congrArg
    (RuntimeTable.tableValue (wordWidth := capacity)
      (width := Nat.add source.highRemaining source.lowWidth)) (read.trans retained)
  have current := selected_word_table_read (capacity := capacity)
    (highRemaining := source.highRemaining) (lowWidth := source.lowWidth)
    source.stream source.bounded
    (RuntimeTable.storedWordTable (source.parameters next) returned)
    (RuntimeTable.storedWordTable (source.parameters next) store) table
    (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      after.seedWithin after.input after.numerator after.flags after.address)
  exact current.trans (fourth_group_selected_word physical source store data storage
    (RuntimeTable.storedWordTable (source.parameters next) store))

/-- The actual complete tail retains the same selected columns in its two original field values. -/
lemma point_tail_output_field {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (source : Inputs capacity ctx) {services : ClassicalOracleModel} (store : Store ctx)
    (third : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4) (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) store
      (Arithmetic.Sparse.modulus params))
    (sameStream : physical.stream = source.stream)
    (sameWidth : physical.width = Nat.add source.highRemaining source.lowWidth) :
    let output := pointTailOutput (services := services) physical source store third fourth
      data storage
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let selected := Control.digitEnabled capacity source.stream
      (Nat.add source.highRemaining source.lowWidth) source.bounded initial
    let column := fun occurrence : Fin 6 => Query.selectedWord source.stream
      source.highRemaining source.lowWidth source.bounded
      (RuntimeTable.storedWordTable (source.parameters occurrence) store) initial
    ((output.input.val : ZMod (Arithmetic.Sparse.modulus params)),
      (output.numerator.val : ZMod (Arithmetic.Sparse.modulus params))) =
      pointTailFieldPair (Arithmetic.Sparse.modulus params) (data.input.val : ZMod _)
        (data.numerator.val : ZMod _) ((column 3).val : ZMod _)
        ((column 4).val : ZMod _) ((column 5).val : ZMod _) selected data.flags.2.1 := by
  intro output initial selected column
  let returned := (controlledReflectionRecord (services := services) physical
    (source.queryReturnedStore params physical.within (services := services) 3 store third)).1
  let after := fourthGroupOutput physical source store data storage
  have finished := finish_pair_output_field (services := services)
    physical source returned fourth after
  have middle := fourth_group_output_field physical source store data storage sameStream sameWidth
  have digit := fourth_group_selected_digit physical source store data storage
  have read4 := point_tail_selected_word (services := services)
    physical source store third data storage 4
  have read5 := point_tail_selected_word (services := services)
    physical source store third data storage 5
  exact compose_fourth_finish_fields finished middle digit
    (word_field_eq read4) (word_field_eq read5)

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
