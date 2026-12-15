/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Exceptional.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Exceptional.Target
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Finish.Arithmetic

/-!
# The independent original finite exceptional modular computation

The actual finite target is compared with the same original digit-selected
modular formula, represented as genuine finite numerical data. Every
original numerical input and canonical table condition remains present.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

attribute [local irreducible] exceptionalOutputWord targetNumericData

/-- Independent original finite exceptional result, with every original input bit retained. -/
def exceptionalModularWord (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (_fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) : Fin (2 ^ capacity) :=
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
    data.input data.numerator data.flags data.address
  if (Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial &&
      !data.flags.2.1) then
    Finish.modularSumWord params within
      (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.numerator
  else data.numerator

/-- The independent finite result has the unchanged original selected modular formula. -/
lemma exceptionalModularWord_formula (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) :
    exceptionalModularWord params within stream highRemaining lowWidth bounded fits table data =
      let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        data.input data.numerator data.flags data.address
      if (Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial &&
          !data.flags.2.1) then
        Finish.modularSumWord params within
          (Query.selectedWord stream highRemaining lowWidth bounded table initial) data.numerator
      else data.numerator := rfl

private lemma modular_branch_of_value_injection {Word : Type} (value : Word → Nat)
    (injective : Function.Injective value)
    (modulus : Nat) (actual selected target before result : Word)
    (numbers : Nat × Nat) (enabled : Bool)
    (observed : numbers.1 = value actual)
    (branch : numbers.1 = if enabled then numbers.2 else value before)
    (sum : numbers.2 = (value selected + value target) % modulus)
    (targetRead : target = before)
    (resultValue : value result = (value selected + value before) % modulus) :
    actual = if enabled then result else before := by
  subst target
  apply injective
  cases enabled with
  | false =>
      simp only [Bool.false_eq_true, ite_false] at branch ⊢
      exact Eq.trans observed.symm branch
  | true =>
      simp only [ite_true] at branch ⊢
      have read := Eq.trans observed.symm branch
      have predicted := Eq.trans sum resultValue.symm
      exact Eq.trans read predicted

private lemma finite_modular_branch_of_observations {capacity : Nat}
    (modulus : Nat) (actual selected target before result : Fin (2 ^ capacity))
    (numbers : Nat × Nat) (enabled : Bool)
    (observed : numbers.1 = actual.val)
    (branch : numbers.1 = if enabled then numbers.2 else before.val)
    (sum : numbers.2 = (selected.val + target.val) % modulus)
    (targetRead : target = before)
    (resultValue : result.val = (selected.val + before.val) % modulus) :
    actual = if enabled then result else before :=
  @modular_branch_of_value_injection (Fin (2 ^ capacity)) Fin.val (fun _ _ equal => Fin.ext equal)
    modulus actual selected target before result numbers enabled observed branch sum targetRead
    resultValue

/-- Exact query readouts transport the same numerical branch on any finite binary label. -/
private lemma exceptional_raw_word_of_numeric
    (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (initial : Raw capacity) (before : Fin (2 ^ capacity)) (enabled : Bool)
    (numeric :
      (targetNumericData params within stream highRemaining lowWidth bounded fits table 3
        initial).1 =
        if enabled then
          (targetNumericData params within stream highRemaining lowWidth bounded fits table 3
            initial).2
        else before.val)
    (targetRead : (QueryColumns.assignment (3 : Fin 6)).target.value initial.1 = before) :
    (QueryColumns.assignment (3 : Fin 6)).target.value
        (queryStages params within stream highRemaining lowWidth bounded fits table 3
          initial).2.1.1 =
      if enabled then Finish.modularSumWord params within
        (Query.selectedWord stream highRemaining lowWidth bounded table initial) before
      else before := by
  have left := targetNumericData_left params within stream highRemaining lowWidth bounded fits
    table (3 : Fin 6) initial
  have right := targetNumericData_right params within stream highRemaining lowWidth bounded fits
    table (3 : Fin 6) initial
  have actual := finite_modular_branch_of_observations (capacity := capacity)
    (Arithmetic.Sparse.modulus params)
    ((QueryColumns.assignment (3 : Fin 6)).target.value
      (queryStages params within stream highRemaining lowWidth bounded fits table 3 initial).2.1.1)
    (Query.selectedWord stream highRemaining lowWidth bounded table initial)
    ((QueryColumns.assignment (3 : Fin 6)).target.value initial.1) before
    (Finish.modularSumWord params within
      (Query.selectedWord stream highRemaining lowWidth bounded table initial) before)
    (targetNumericData params within stream highRemaining lowWidth bounded fits table 3 initial)
    enabled left numeric right targetRead
    (Finish.modularSumWord_value params within
      (Query.selectedWord stream highRemaining lowWidth bounded table initial) before)
  exact actual

section

attribute [local irreducible] Arithmetic.Sparse.modulus

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (stream : Fin 2) (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15)
  (fits : 2 ^ lowWidth ≤ capacity)
  (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
  (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
  (data : Finish.WordInputs params capacity)

include canonical in
/-- The actual finite native target equals that independent finite computation. -/
lemma exceptionalOutputWord_eq_modularWord :
    exceptionalOutputWord params within stream highRemaining lowWidth bounded fits table data =
      exceptionalModularWord params within stream highRemaining lowWidth bounded fits
        table data := by
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
    data.input data.numerator data.flags data.address
  let seedWithin := data.seedWithin
  let input := data.input
  let numerator := data.numerator
  let flags := data.flags
  let address := data.address
  let inputBound := data.inputBound
  let numeratorBound := data.numeratorBound
  have numeric := @seeded_exceptional_y_numeric params capacity within stream highRemaining lowWidth
    bounded fits table canonical seedWithin input numerator flags address inputBound numeratorBound
  have target := seeded_exceptional_target_get (Arithmetic.Sparse.modulus params) capacity
    seedWithin input numerator flags address (3 : Fin 6) rfl
  let enabled : Bool := Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded
    initial && !flags.2.1
  have actual := @exceptional_raw_word_of_numeric params capacity within stream
    highRemaining lowWidth
    bounded fits table initial numerator enabled numeric target
  unfold exceptionalOutputWord exceptionalModularWord
  exact actual

end

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
