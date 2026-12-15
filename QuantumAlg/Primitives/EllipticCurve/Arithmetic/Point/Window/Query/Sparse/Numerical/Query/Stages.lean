/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Arithmetic

/-! # Loaded words and modular target values of a seeded sparse query -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

/-- The three complete Raw states of the original load, ordinary body and target write. -/
private def queryStages (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (wordTable : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (occurrence : Fin 6) (initial : Raw capacity) : Raw capacity × Raw capacity × Raw capacity :=
  let loaded : Raw capacity := Query.loadedState (Nat.le_refl capacity) stream .work1
    highRemaining lowWidth bounded fits wordTable initial
  let after : Raw capacity := Query.Sparse.bodyStep params within stream
    (highRemaining + lowWidth) bounded occurrence loaded
  (loaded, after, resultSetConstant (resultWord (Nat.le_refl capacity)
    (QueryColumns.assignment occurrence).target)
    ((QueryColumns.assignment occurrence).target.value after.1) initial)

/-- The complete original seeded window, including its retained address and extra positions. -/
private def seededQueryRaw (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    Raw capacity :=
  (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags, (address, 0))

/-- The actual selector's original root and complete address, as ordinary data. -/
private def selectorCoordinates {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
    (lookup : SelectorFrame encoding width) (initial : Data) : Bool × Fin (2 ^ width) :=
  ((lookup.stack ⟨0, Nat.succ_pos width⟩).get initial,
    lookup.addressLabelAt width 0 (Nat.zero_add width) 0
      (le_of_eq (Nat.zero_add (2 ^ width))) initial)

/-- Read the exact original stored column with its complete declared unsigned-word shape. -/
private def runtimeWordTable {capacity width : Nat} {ctx : RuntimeCtx .quantum}
    (source : CInputRef ctx (.fixedVector (2 ^ (width + 1)) (.unsignedWord capacity)))
    (store : Store ctx) : Bool → Fin (2 ^ width) → Fin (2 ^ capacity) :=
  RuntimeTable.tableValue (wordWidth := capacity) (width := width) (store.read source)

section

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (occurrence : Fin 6) (initial : Raw capacity)

/-- The actual target readout and the same selected-word modular calculation, as data. -/
private def targetNumericData : Nat × Nat :=
  let stages := queryStages params within stream highRemaining lowWidth bounded fits table
    occurrence initial
  (((QueryColumns.assignment occurrence).target.value stages.2.1.1).val,
    ((Query.selectedWord stream highRemaining lowWidth bounded table initial).val +
      ((QueryColumns.assignment occurrence).target.value initial.1).val) %
        Arithmetic.Sparse.modulus params)

/-- First projection is the complete actual after-body target value. -/
private lemma targetNumericData_left :
    (targetNumericData params within stream highRemaining lowWidth bounded fits table occurrence
      initial).1 =
      ((QueryColumns.assignment occurrence).target.value
        (queryStages params within stream highRemaining lowWidth bounded fits table occurrence
          initial).2.1.1).val := rfl

/-- Second projection is the selected original word plus the original target, modulo p. -/
private lemma targetNumericData_right :
    (targetNumericData params within stream highRemaining lowWidth bounded fits table occurrence
      initial).2 =
      ((Query.selectedWord stream highRemaining lowWidth bounded table initial).val +
        ((QueryColumns.assignment occurrence).target.value initial.1).val) %
          Arithmetic.Sparse.modulus params := rfl

end

/-- Exact Nat observations transport a modular sum without re-inferring a finite carrier. -/
private lemma modular_sum_of_reads {actual left right selected initial modulus : Nat}
    (numeric : actual = (left + right) % modulus) (source : left = selected)
    (target : right = initial) : actual = (selected + initial) % modulus :=
  numeric.trans (congrArg₂ (fun left right : Nat => (left + right) % modulus) source target)

/-- Pure active-query arithmetic on the real full Raw stages, without curve or runtime context. -/
private lemma seeded_query_target_numeric (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      seedWithin input numerator flags address
    let stages : Raw capacity × Raw capacity × Raw capacity :=
      queryStages params within stream highRemaining lowWidth bounded fits table occurrence initial
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
    ((QueryColumns.assignment occurrence).target.value stages.2.1.1).val =
      ((Query.selectedWord stream highRemaining lowWidth bounded table initial).val +
        ((QueryColumns.assignment occurrence).target.value initial.1).val) %
          Arithmetic.Sparse.modulus params := by
  intro initial stages selected
  let loaded : Raw capacity := stages.1
  have source := prepared_loaded_source_value capacity stream highRemaining lowWidth bounded fits
    table initial (Query.seeded_source_zero (Nat.le_refl capacity)
      (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address)
  have target := prepared_loaded_target_value capacity stream highRemaining lowWidth bounded fits
    table initial (QueryColumns.assignment occurrence).target
      (QueryColumns.assignment_target_ne occurrence)
  have sourceBound := (congrArg Fin.val source).trans_lt (canonical _ _)
  have targetBound := seeded_assignment_bound (Arithmetic.Sparse.modulus params) capacity
    seedWithin input numerator flags inputBound numeratorBound occurrence
  have loadedActive := (Query.seeded_enabledLoaded_enable (Nat.le_refl capacity) stream
    highRemaining lowWidth bounded fits table (Arithmetic.Sparse.modulus params) seedWithin
      input numerator flags address).trans selected
  have actual := actual_active_raw_sum params within stream (highRemaining + lowWidth) bounded
    occurrence ordinary loaded (prepared_seeded_loaded_flags capacity stream highRemaining
      lowWidth bounded fits table (Arithmetic.Sparse.modulus params) seedWithin
        input numerator flags address) loadedActive sourceBound
      ((congrArg Fin.val target).trans_lt targetBound)
  exact modular_sum_of_reads actual (congrArg Fin.val source) (congrArg Fin.val target)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
