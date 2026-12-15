/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.ForwardResources

/-! # Literal arithmetic for the original shared EEA forward bound -/

namespace QuantumAlg.MAU.Inversion.SharedEEA

/-- Expand a single native word offset at the supplied width. -/
macro "sharedEEAOffsetBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    width * (39 * Nat.clog 2 width + 1))

/-- The two offsets and intervening comparison flag use the prepared frame width. -/
macro "sharedEEAComparisonBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    (sharedEEAOffsetBudget% (1 + width)) + (sharedEEAOffsetBudget% width) + 1)

/-- Count the four addressed offset-and-bit-flip passes and the two fixed gates. -/
macro "sharedEEABiFlipBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    4 * ((sharedEEAOffsetBudget% width) + width) + 2)

/-- Initialization includes both arithmetic blocks and the leading-one length writer. -/
macro "sharedEEAInitialBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    let framed := width + 3
    (sharedEEAComparisonBudget% framed) + 1 + (sharedEEABiFlipBudget% framed) +
      width * (width.size * (12 * width + 2)))

/-- Count the native increment gates with truncated predecessor widths. -/
macro "sharedEEAIncrementBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    4 * width + 20 * (width - 1) + 4 * (width - 2))

/-- Count the framed shift operations and the three length-field increments. -/
macro "sharedEEAShiftBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    9 * (width + 2) + 3 * (sharedEEAIncrementBudget% (2 + width.size)) + 10)

/-- Count the addressed remainder instructions and their optional sign digit. -/
macro "sharedEEAInstructionBudget% " argument:term:max "," sign:term:max : term =>
  `(let width : Nat := $argument
    let source := 4 * width.size + 2 + $sign
    2 ^ (source - 1) * (20 * source + 28 * (width + 3) + 10))

/-- Count signed-quotient lookup, increment, and sign repair. -/
macro "sharedEEASignQuotientBudget% " argument:term:max : term =>
  `(let length : Nat := $argument
    2 ^ (length + (length + 1)) * (32 * length + 21) +
      (sharedEEAIncrementBudget% length) + 2 * length + 4)

/-- Count a finite selector predicate, including its empty-tail case. -/
macro "sharedEEAPredicateBudget% " argument:term:max : term =>
  `(let tail : Nat := $argument
    2 * (tail + 2) + (if tail = 0 then 1 else 4 * tail))

/-- Count one refresh predicate on the length and framed data registers. -/
macro "sharedEEARefreshPredicateBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    10 * (width.size + (width + 3) + 1) + 1)

/-- Count the bounded refresh pass over all length and framed-word indices. -/
macro "sharedEEARefreshBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    let length := width.size
    let framed := width + 3
    4 * (2 ^ length * (framed * (length * (sharedEEARefreshPredicateBudget% width)))))

/-- Count the three predicates of one boundary selector. -/
macro "sharedEEABoundaryPredicateBudget% " argument:term:max : term =>
  `(let length : Nat := $argument
    let pair := sharedEEAPredicateBudget% (2 * length - 2)
    pair + (10 * (3 * length) + 1) + (10 * (3 * length + 2) + 1))

/-- Count the two boundary tests, framed swap work, and one refresh. -/
macro "sharedEEABoundaryBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    2 * (sharedEEABoundaryPredicateBudget% (width.size)) +
      3 * (width + 3) + (sharedEEARefreshBudget% width) + 1)

/-- Count both remainder shifts and the two signed instruction cases. -/
macro "sharedEEARemainderBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    2 * (sharedEEAShiftBudget% width) +
      (sharedEEAInstructionBudget% width, 0) +
      (sharedEEAInstructionBudget% width, 1) + 3)

/-- Count the remainder, quotient, and signed updates of one microstep. -/
macro "sharedEEAArithmeticMicrostepBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    (sharedEEARemainderBudget% width) +
      (sharedEEASignQuotientBudget% (width.size)) +
      (sharedEEAInstructionBudget% width, 1) +
      (sharedEEAInstructionBudget% width, 0) + 1)

/-- Count both control predicates at the supplied length width. -/
macro "sharedEEAControlBudget% " argument:term:max : term =>
  `(let length : Nat := $argument
    (sharedEEAPredicateBudget% (length - 2)) +
      (sharedEEAPredicateBudget% (2 * length - 2)))

/-- Count zero-shift handling, including both control and boundary tests. -/
macro "sharedEEAZeroShiftBudget% " argument:term:max : term =>
  `(let length : Nat := $argument
    2 * ((sharedEEAControlBudget% length) + (10 * (length + 2 + length) + 1)) + 2)

/-- Expand the original shared EEA microstep with both complete selectors and boundary passes. -/
macro "sharedEEAMicrostepBudget% " argument:term:max : term =>
  `(let width : Nat := $argument
    (sharedEEAArithmeticMicrostepBudget% width) +
      (2 * (sharedEEAControlBudget% (width.size)) + 3) +
      (sharedEEAZeroShiftBudget% (width.size)) + (sharedEEABoundaryBudget% width))

/-- The original corrected forward budget expands to width arithmetic before elaboration. -/
macro "sharedEEACorrectedBound% " argument:term:max : term =>
  `(let width : Nat := $argument
    let decoder := 3 * (width + 2) * (2 ^ (width.size + 2) - 1)
    (sharedEEAInitialBudget% width) + 4 * (2 * width - 1) * (sharedEEAMicrostepBudget% width) +
      decoder + (sharedEEABiFlipBudget% (width + 3)) + 2)

/-- The in-place forward budget includes its original fixed load and final output-port gates. -/
macro "sharedEEAInPlaceBound% " argument:term:max : term =>
  `(let width : Nat := $argument
    width + 3 + (sharedEEACorrectedBound% width) + 3 * ((width + 3) / 2) + width + 3)

lemma literal_correctedBound (width : Nat) :
    sharedEEACorrectedBound% width = ForwardResources.correctedBound width := rfl

lemma literal_inPlaceBound (width : Nat) :
    sharedEEAInPlaceBound% width = ForwardResources.inPlaceBound width := rfl

end QuantumAlg.MAU.Inversion.SharedEEA
