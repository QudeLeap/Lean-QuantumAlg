/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Selection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.Pair

/-!
# The actual last two finite queries read the same original field columns

The last Y query reads the actual Store returned by the X query. Its
protected source and the unchanged original C/W/address identify the
same selected column as before that query. No record equality or read
preservation is supplied by the caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The two final finite-word additions interpreted in the same original prime field. -/
def finishFieldUpdates (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (columnX columnY input numerator : Fin (Nat.pow 2 capacity)) (selected : Bool) :
    ZMod (Arithmetic.Sparse.modulus params) × ZMod (Arithmetic.Sparse.modulus params) :=
  (selectedFieldSum params columnX input selected,
    selectedFieldSum params columnY numerator selected)

private lemma selected_word_table_read {capacity highRemaining lowWidth : Nat}
    (stream : Fin 2) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (first second : Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
      Fin (Nat.pow 2 capacity)) (same : first = second) (initial : Raw capacity) :
    Query.selectedWord (fieldWidth := capacity) (capacity := capacity)
        stream highRemaining lowWidth bounded first initial =
      Query.selectedWord (fieldWidth := capacity) (capacity := capacity)
        stream highRemaining lowWidth bounded second initial := by
  cases same
  rfl

private lemma finish_x_word_selected_reads (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table4 table5 : Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
      Fin (Nat.pow 2 capacity)) (data : Finish.WordInputs params capacity) :
    let middle := finishXInput params within stream highRemaining lowWidth bounded fits table4 data
    let original := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let updated := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      middle.input middle.numerator data.flags data.address
    Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded updated =
        Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded original ∧
      Query.selectedWord stream highRemaining lowWidth bounded table5 updated =
        Query.selectedWord stream highRemaining lowWidth bounded table5 original := by
  intro middle original updated
  have enabled := actual_seeded_digit_same (Arithmetic.Sparse.modulus params) capacity
    data.seedWithin middle.input middle.numerator data.input data.numerator data.flags
    data.address stream (Nat.add highRemaining lowWidth) bounded
  have word := seeded_selected_word_control_work_eq
    (Arithmetic.Sparse.modulus params) capacity data.seedWithin stream
    highRemaining lowWidth bounded table5 middle.input middle.numerator data.input data.numerator
    data.flags data.flags data.address rfl rfl
  exact ⟨enabled, word⟩

private def finishLastFieldWord
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel} (store : Store ctx)
    (fourth : source.Outcome (services := services) 4) (data : Finish.WordInputs params capacity) :
    Fin (Nat.pow 2 capacity) :=
  let table4 := RuntimeTable.storedWordTable (source.parameters 4) store
  let middle := finishXInput params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits table4 data
  let returned := source.queryReturnedStore params physical.within
    (services := services) 4 store fourth
  finishYWord params physical.within source.stream source.highRemaining source.lowWidth
    source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 5) returned) middle

private def finishOriginalSelectedY
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (source : Inputs capacity ctx) (store : Store ctx) (data : Finish.WordInputs params capacity) :
    ZMod (Arithmetic.Sparse.modulus params) :=
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
    data.input data.numerator data.flags data.address
  let selected := Control.digitEnabled capacity source.stream
    (Nat.add source.highRemaining source.lowWidth) source.bounded initial
  let word := Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
    (RuntimeTable.storedWordTable (source.parameters 5) store) initial
  selectedFieldSum params word data.numerator selected

private lemma finish_last_output_field
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel} (store : Store ctx)
    (fourth : source.Outcome (services := services) 4) (data : Finish.WordInputs params capacity) :
    ((finishLastFieldWord physical source store fourth data).val :
      ZMod (Arithmetic.Sparse.modulus params)) = finishOriginalSelectedY source store data := by
  let table4 := RuntimeTable.storedWordTable (source.parameters 4) store
  let middle := finishXInput params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits table4 data
  let returned := source.queryReturnedStore params physical.within
    (services := services) 4 store fourth
  let table5 := RuntimeTable.storedWordTable (source.parameters 5) store
  let middleSeed := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
    middle.input middle.numerator data.flags data.address
  have y := finish_y_word_field params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 5) returned) middle
  have preserved := sparse_query_returned_source_read (services := services)
    physical source 4 5 store fourth
  have sameTable := congrArg
    (RuntimeTable.tableValue (wordWidth := capacity)
      (width := Nat.add source.highRemaining source.lowWidth)) preserved
  have currentWord := selected_word_table_read
    (capacity := capacity) (highRemaining := source.highRemaining)
    (lowWidth := source.lowWidth) source.stream source.bounded
    (RuntimeTable.storedWordTable (source.parameters 5) returned) table5 sameTable middleSeed
  have reads := finish_x_word_selected_reads params physical.within source.stream
    source.highRemaining source.lowWidth source.bounded source.fits table4 table5 data
  have last := congrArg₂
    (fun (active : Bool) (word : Fin (Nat.pow 2 capacity)) =>
      selectedFieldSum params word data.numerator active)
    reads.1 (currentWord.trans reads.2)
  have composed := Eq.trans y last
  exact composed

/-- Both real final word updates interpret their same original selected field columns. -/
lemma finish_pair_output_field {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (source : Inputs capacity ctx) {services : ClassicalOracleModel} (store : Store ctx)
    (fourth : source.Outcome (services := services) 4) (data : Finish.WordInputs params capacity) :
    let output := finishPairOutput (services := services) physical source store fourth data
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let selected := Control.digitEnabled capacity source.stream
      (Nat.add source.highRemaining source.lowWidth) source.bounded initial
    let table4 := RuntimeTable.storedWordTable (source.parameters 4) store
    let table5 := RuntimeTable.storedWordTable (source.parameters 5) store
    ((output.input.val : ZMod (Arithmetic.Sparse.modulus params)),
      (output.numerator.val : ZMod (Arithmetic.Sparse.modulus params))) =
      finishFieldUpdates params
        (Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
          table4 initial)
        (Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
          table5 initial) data.input data.numerator selected := by
  intro output initial selected table4 table5
  have x := finish_x_word_field params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits table4 data
  have y := finish_last_output_field (services := services) physical source store fourth data
  exact Prod.ext x y
end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
