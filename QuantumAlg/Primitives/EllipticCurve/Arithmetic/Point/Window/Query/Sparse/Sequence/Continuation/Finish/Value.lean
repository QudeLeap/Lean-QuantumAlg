/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Finish.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

/-!
# Independent finite outputs for the original last two paid queries

The fourth query adds its selected original column to X; the fifth adds
its selected original column to Y. Both use the original whole digit and
preserve every other numerical input field. Their next input records are
constructed internally with the original modulus bounds.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

private lemma finish_modular_sum_lt (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (left right : Fin (2 ^ capacity)) :
    (Finish.modularSumWord params within left right).val < Arithmetic.Sparse.modulus params :=
  (Finish.modularSumWord_value params within left right).trans_lt
    (Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params))

/-- Independent original column-four modular update of the full X word. -/
def finishXWord (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (_fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) : Fin (2 ^ capacity) :=
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
    data.input data.numerator data.flags data.address
  if Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial then
    Finish.modularSumWord params within
      (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.input
  else data.input

/-- Independent original column-one modular update of the full Y word. -/
def finishYWord (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (_fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) : Fin (2 ^ capacity) :=
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
    data.input data.numerator data.flags data.address
  if Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial then
    Finish.modularSumWord params within
      (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.numerator
  else data.numerator

/-- The active modular X and unchanged inactive X retain their original field domain. -/
lemma finishXWord_lt (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) :
    (finishXWord params within stream highRemaining lowWidth bounded fits table data).val <
      Arithmetic.Sparse.modulus params := by
  unfold finishXWord
  dsimp only
  split_ifs
  · exact finish_modular_sum_lt params within _ _
  · exact data.inputBound

/-- The active modular Y and unchanged inactive Y retain their original field domain. -/
lemma finishYWord_lt (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) :
    (finishYWord params within stream highRemaining lowWidth bounded fits table data).val <
      Arithmetic.Sparse.modulus params := by
  unfold finishYWord
  dsimp only
  split_ifs
  · exact finish_modular_sum_lt params within _ _
  · exact data.numeratorBound

/-- The actual finite q4 calculation internally constructs q5's original input record. -/
def finishXInput (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) : Finish.WordInputs params capacity :=
  { input := finishXWord params within stream highRemaining lowWidth bounded fits table data
    numerator := data.numerator
    flags := data.flags
    address := data.address
    seedWithin := data.seedWithin
    inputBound := finishXWord_lt params within stream highRemaining lowWidth bounded fits table data
    numeratorBound := data.numeratorBound }

/-- The actual finite q5 calculation internally constructs the original output record. -/
def finishYInput (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) : Finish.WordInputs params capacity :=
  { input := data.input
    numerator := finishYWord params within stream highRemaining lowWidth bounded fits table data
    flags := data.flags
    address := data.address
    seedWithin := data.seedWithin
    inputBound := data.inputBound
    numeratorBound := finishYWord_lt params within stream highRemaining lowWidth bounded fits table
      data }

private lemma seeded_input_ite (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator value : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (selected : Bool) :
    (if selected then seededQueryRaw modulus capacity within value numerator flags address
      else seededQueryRaw modulus capacity within input numerator flags address) =
      seededQueryRaw modulus capacity within (if selected then value else input) numerator
        flags address := by
  cases selected <;> rfl

private lemma seeded_numerator_ite (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator value : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (selected : Bool) :
    (if selected then seededQueryRaw modulus capacity within input value flags address
      else seededQueryRaw modulus capacity within input numerator flags address) =
      seededQueryRaw modulus capacity within input (if selected then value else numerator)
        flags address := by
  cases selected <;> rfl

/-- The original q4 branch label is exactly its internally constructed finite output record. -/
lemma finishXInput_label (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let output := finishXInput params within stream highRemaining lowWidth bounded fits table data
    (if Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial then
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        (Finish.modularSumWord params within
          (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.input)
        data.numerator data.flags data.address else initial) =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
        output.numerator output.flags output.address := by
  intro initial output
  exact seeded_input_ite (Arithmetic.Sparse.modulus params) capacity data.seedWithin data.input
    data.numerator _ data.flags data.address
    (Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial)

/-- The original q5 branch label is exactly its internally constructed finite output record. -/
lemma finishYInput_label (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let output := finishYInput params within stream highRemaining lowWidth bounded fits table data
    (if Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial then
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin data.input
        (Finish.modularSumWord params within
          (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.numerator)
        data.flags data.address else initial) =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
        output.numerator output.flags output.address := by
  intro initial output
  exact seeded_numerator_ite (Arithmetic.Sparse.modulus params) capacity data.seedWithin data.input
    data.numerator _ data.flags data.address
    (Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial)

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
