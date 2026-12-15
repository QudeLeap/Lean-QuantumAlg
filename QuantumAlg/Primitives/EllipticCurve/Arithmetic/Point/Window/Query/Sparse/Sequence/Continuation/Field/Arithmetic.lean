/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Field
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Exceptional.Modular
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.Value

/-!
# Field values of the actual remaining finite point calculations

Every left side is an existing finite producer used by the actual
chronological point column. The right sides interpret the same selected
sum, nonzero-controlled product, exceptional arm and reflection in the
original modulus. No quantum action or caller execution certificate is
assumed. The finite canonical bound is used only for the normal zero test.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The actual third-query word is the same selected field sum, including the inactive sector. -/
lemma third_result_word_field (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (table : Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
        Fin (Nat.pow 2 capacity))
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags address
    ((thirdResultWord params within stream highRemaining lowWidth bounded table seedWithin
      input numerator flags address).val : ZMod (Arithmetic.Sparse.modulus params)) =
      if Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial then
        ((Query.selectedWord stream highRemaining lowWidth bounded table initial).val :
          ZMod (Arithmetic.Sparse.modulus params)) + (input.val : ZMod _)
      else (input.val : ZMod _) := by
  intro initial
  exact point_selected_sum_word_zmod params within
    (Query.selectedWord stream highRemaining lowWidth bounded table initial) input
    (Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial)

/-- The actual finite measured product uses precisely the independent field normal selector. -/
lemma finite_multiplication_y_field (params : (Arithmetic.Sparse.Parameters)) {capacity : (Nat)}
    (within : (Nat.le (Arithmetic.Sparse.width params) capacity))
    (seedWithin : (Nat.le (Arithmetic.Sparse.modulus params).size capacity))
    (stream : (Fin 2)) (width : (Nat)) (bounded : (Nat.le width 15))
    (input numerator : (Fin (2 ^ capacity))) (control work : (Bool)) (address : (Address))
    (inputBound : (Nat.lt input.val (Arithmetic.Sparse.modulus params))) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator (control, (false, work)) address
    ((finiteMultiplicationNumbers params within seedWithin stream width bounded
      input numerator control work address).y.val : ZMod (Arithmetic.Sparse.modulus params)) =
      if MeasuredPointAddition.normalControl
        (Control.digitEnabled capacity stream width bounded initial)
        (input.val : ZMod (Arithmetic.Sparse.modulus params)) then
          (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) * (input.val : ZMod _)
      else (numerator.val : ZMod _) := by
  intro initial
  let selected := Control.digitEnabled capacity stream width bounded initial && !decide (input = 0)
  have actual := point_selected_product_word_zmod params within input numerator selected
  have normal := point_word_normal_control (Arithmetic.Sparse.modulus params) input inputBound
    (Control.digitEnabled capacity stream width bounded initial)
  exact actual.trans (congrArg (fun enabled : Bool => if enabled then
    (numerator.val : ZMod (Arithmetic.Sparse.modulus params)) * (input.val : ZMod _)
    else (numerator.val : ZMod _)) normal)

/-- The actual complete reflected word is minus one minus X on the same original digit. -/
lemma reflection_step_word_field {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (data : Finish.WordInputs params capacity) :
    ((reflectionStepWord physical data).val : ZMod (Arithmetic.Sparse.modulus params)) =
      if Control.digitEnabled capacity physical.stream physical.width physical.widthBound
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) then
            -1 - (data.input.val : ZMod (Arithmetic.Sparse.modulus params))
      else (data.input.val : ZMod (Arithmetic.Sparse.modulus params)) := by
  rw [reflectionStepWord_value]
  split_ifs
  · exact point_reflection_value_zmod _ _ data.inputBound
  · rfl

/-- The actual exceptional finite word adds the original column only on E and not N. -/
lemma exceptional_modular_word_field (params : (Arithmetic.Sparse.Parameters))
    {capacity : (Nat)}
    (within : (Nat.le (Arithmetic.Sparse.width params) capacity))
    (stream : (Fin 2))
    (highRemaining lowWidth : (Nat)) (bounded : (Nat.le (Nat.add highRemaining lowWidth) 15))
    (fits : (Nat.le (Nat.pow 2 lowWidth) capacity))
    (table : (Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
        Fin (Nat.pow 2 capacity)))
    (data : (Finish.WordInputs params capacity)) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    ((exceptionalModularWord params within stream highRemaining lowWidth bounded fits table
      data).val : ZMod (Arithmetic.Sparse.modulus params)) =
      if (Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial &&
        !data.flags.2.1) then
          ((Query.selectedWord stream highRemaining lowWidth bounded table initial).val :
            ZMod (Arithmetic.Sparse.modulus params)) + (data.numerator.val : ZMod _)
      else (data.numerator.val : ZMod _) := by
  intro initial
  exact point_selected_sum_word_zmod params within
    (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.numerator
    (Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial &&
      !data.flags.2.1)

/-- The actual penultimate query's complete finite X word is the same selected field sum. -/
lemma finish_x_word_field (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table : Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
        Fin (Nat.pow 2 capacity))
    (data : Finish.WordInputs params capacity) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    ((finishXWord params within stream highRemaining lowWidth bounded fits table data).val :
      ZMod (Arithmetic.Sparse.modulus params)) =
      if Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial then
        ((Query.selectedWord stream highRemaining lowWidth bounded table initial).val :
          ZMod (Arithmetic.Sparse.modulus params)) + (data.input.val : ZMod _)
      else (data.input.val : ZMod _) := by
  intro initial
  exact point_selected_sum_word_zmod params within
    (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.input
    (Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial)

/-- The actual final query's complete finite Y word is the same selected field sum. -/
lemma finish_y_word_field (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table : Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
        Fin (Nat.pow 2 capacity))
    (data : Finish.WordInputs params capacity) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    ((finishYWord params within stream highRemaining lowWidth bounded fits table data).val :
      ZMod (Arithmetic.Sparse.modulus params)) =
      if Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial then
        ((Query.selectedWord stream highRemaining lowWidth bounded table initial).val :
          ZMod (Arithmetic.Sparse.modulus params)) + (data.numerator.val : ZMod _)
      else (data.numerator.val : ZMod _) := by
  intro initial
  exact point_selected_sum_word_zmod params within
    (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.numerator
    (Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded initial)

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
