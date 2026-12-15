/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Exceptional.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Exceptional.Target

/-!
# The same independent exceptional query returns a canonical finite numerator

This is a finite calculation over the original numerical words, digit,
table and flags. The active branch is the original modular sum and the
inactive branch is the unchanged numerator. No execution state or operator
certificate is an input to this data producer.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

attribute [local irreducible] exceptionalOutputWord targetNumericData

private lemma select_value_lt (enabled : Bool) {on off modulus : Nat}
    (active : on < modulus) (inactive : off < modulus) :
    (if enabled then on else off) < modulus := by
  cases enabled
  · exact inactive
  · exact active

/-- The actual finite exceptional target remains in the original modulus domain. -/
lemma exceptionalOutputWord_lt (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
    (data : Finish.WordInputs params capacity) :
    (exceptionalOutputWord params within stream highRemaining lowWidth bounded fits table
      data).val <
      Arithmetic.Sparse.modulus params := by
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
    data.input data.numerator data.flags data.address
  have numeric := seeded_exceptional_y_numeric params within stream highRemaining lowWidth
    bounded fits table canonical data.seedWithin data.input data.numerator data.flags data.address
    data.inputBound data.numeratorBound
  have read :
      (exceptionalOutputWord params within stream highRemaining lowWidth bounded fits table
        data).val =
      (targetNumericData params within stream highRemaining lowWidth bounded fits table 3
        initial).1 := by
    unfold exceptionalOutputWord
    exact (targetNumericData_left params within stream highRemaining lowWidth bounded fits table
      3 initial).symm
  have actual := read.trans numeric
  have activeBound := (targetNumericData_right params within stream highRemaining lowWidth bounded
    fits table 3 initial).trans_lt (Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params))
  exact actual.trans_lt (select_value_lt _ activeBound data.numeratorBound)

/-- The same real finite query output internally supplies its next seven-field input. -/
def exceptionalOutputInput (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
    (data : Finish.WordInputs params capacity) : Finish.WordInputs params capacity :=
  { input := data.input
    numerator := exceptionalOutputWord params within stream highRemaining lowWidth bounded fits
      table data
    flags := data.flags
    address := data.address
    seedWithin := data.seedWithin
    inputBound := data.inputBound
    numeratorBound := exceptionalOutputWord_lt params within stream highRemaining lowWidth bounded
      fits table canonical data }

/-- The next finite record retains the exact complete query output label. -/
lemma exceptionalOutputInput_label (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
    (data : Finish.WordInputs params capacity) :
    let output := exceptionalOutputInput params within stream highRemaining lowWidth bounded fits
      table canonical data
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
        output.numerator output.flags output.address =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin data.input
        (exceptionalOutputWord params within stream highRemaining lowWidth bounded fits table data)
        data.flags data.address := rfl

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
