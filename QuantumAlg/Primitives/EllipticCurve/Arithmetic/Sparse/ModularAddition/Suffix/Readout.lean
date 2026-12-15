/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix
import all QuantumAlg.Util.Nat.FixedWidth
import all QuantumAlg.Util.Nat.FixedWidth.Modular.Suffix

/-!
# Exact suffix readout on the physical two-word frame
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

/-- The high subword of an actual unsigned operand. -/
def highWord (params : Parameters) (length : Nat) (fits : length ≤ (width params)) (value : Fin (2
    ^ (width params))) :
    Fin (2 ^ length) :=
  ⟨value.val / 2 ^ ((width params) - length), by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    have widths : length + ((width params) - length) = (width params) := by omega
    rw [← Nat.pow_add, widths]
    exact value.isLt⟩

private def highIndex (params : Parameters) (length : Nat) (fits : length ≤ (width params)) (index
    : Fin length) :
    Fin (width params) :=
  ⟨(width params) - length + index.val, by have bounded := index.isLt; omega⟩

private lemma target_wire (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (index : Fin length) :
    ((suffixSubsystem params) length fits).wires
        (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.rightBit length index)).wire =
      ((targetBit params) ((highIndex params) length fits index)).wire := by
  apply Fin.ext
  change (if length + (length - 1 - index.val) < length then _
    else if length + (length - 1 - index.val) < length + length then _ else _) = _
  have bounded := index.isLt
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  change (width params) + (length + (length - 1 - index.val) - length) =
    (width params) + ((width params) - 1 - ((width params) - length + index.val))
  omega

private lemma control_wire (params : Parameters) (length : Nat) (fits : length ≤ (width params)) :
    ((suffixSubsystem params) length fits).wires (MAU.Addition.TTK.overflowBit length).wire =
      (reductionBit params).wire := by
  apply Fin.ext
  change (if length + length < length then _
    else if length + length < length + length then _ else _) = (width params) + (width params)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Grouping reads the actual high target word, including all input values. -/
lemma suffix_grouped_target (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (state : (Registers params)) :
    ((((suffixSubsystem params) length fits).full (source_onto length) (encoding_onto
      params)).grouping
      state).1.1.2 = (highWord params) length fits state.1.2 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have read := ((suffixSubsystem params) length fits).full_source_read (source_onto length)
    (encoding_onto params)
    (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.rightBit length index))
    ((targetBit params) ((highIndex params) length fits index)) ((target_wire params) length fits
      index) state
  simpa only [MAU.Addition.TTK.ttkWithOverflowBit_get,
    MAU.Addition.TTK.ttkRightBit_get, targetBit, highIndex, highWord,
    Nat.testBit_div_two_pow, Nat.add_comm] using read

/-- The selected control is the original physical reduction flag. -/
lemma suffix_grouped_control (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (state : (Registers params)) :
    ((((suffixSubsystem params) length fits).full (source_onto length) (encoding_onto
      params)).grouping
      state).1.2 = state.2 := by
  exact ((suffixSubsystem params) length fits).full_source_read (source_onto length)
    (encoding_onto params)
    (MAU.Addition.TTK.overflowBit length) (reductionBit params) ((control_wire params) length
      fits) state

/-- The actual controlled increment retains its original reduction flag. -/
lemma suffixIncrement_control (params : Parameters) (length : Nat) (fits : length ≤ (width
    params)) (state : (Registers params)) :
    ((suffixIncrementStep params) length fits state).2 = state.2 := by
  have after := ((suffixSubsystem params) length fits).full_step_source_read (source_onto length)
    (encoding_onto params) (MAU.Addition.TTK.overflowBit length) (reductionBit params)
    ((control_wire params) length fits) MAU.Addition.HRS.controlledBorrowedIncrementOutput state
  have before := (suffix_grouped_control params) length fits state
  change ((suffixIncrementStep params) length fits state).2 =
    (MAU.Addition.HRS.controlledBorrowedIncrementOutput _).2 at after
  have restored : ∀ original : MAU.Addition.TTK.OverflowRegisters length,
      (MAU.Addition.HRS.controlledBorrowedIncrementOutput original).2 = original.2 := by
    intro original
    dsimp only [MAU.Addition.HRS.controlledBorrowedIncrementOutput]
    split <;> rfl
  exact after.trans ((restored _).trans before)

/-- High-word readout of the actual native action, with the original control retained. -/
lemma suffixIncrement_high (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (state : (Registers params)) :
    (highWord params) length fits ((suffixIncrementStep params) length fits state).1.2 =
      if state.2 then Nat.FixedWidth.wordIncrement length ((highWord params) length fits state.1.2)
      else (highWord params) length fits state.1.2 := by
  let grouped := (((suffixSubsystem params) length fits).full (source_onto length)
    (encoding_onto params)).grouping state
  have after := (suffix_grouped_target params) length fits ((suffixIncrementStep params) length
    fits state)
  have action :
      ((((suffixSubsystem params) length fits).full (source_onto length) (encoding_onto
        params)).grouping
        ((suffixIncrementStep params) length fits state)).1 =
          MAU.Addition.HRS.controlledBorrowedIncrementOutput grouped.1 := by
    simp only [suffixIncrementStep, FullPlacement.step, Equiv.apply_symm_apply, grouped]
  rw [← after, action]
  have control := (suffix_grouped_control params) length fits state
  have target := (suffix_grouped_target params) length fits state
  change grouped.1.2 = state.2 at control
  change grouped.1.1.2 = (highWord params) length fits state.1.2 at target
  dsimp only [MAU.Addition.HRS.controlledBorrowedIncrementOutput]
  rw [control]
  cases selected : state.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      MAU.Addition.HRS.borrowedIncrementOutput, target, Nat.FixedWidth.wordIncrement]

private lemma low_target_outside (params : Parameters) (length : Nat) (fits : length ≤ (width
    params)) (index : Fin (width params))
    (low : index.val < (width params) - length) :
    ((targetBit params) index).wire ∉ Set.range ((suffixSubsystem params) length fits).wires := by
  rintro ⟨source, same⟩
  have location := congrArg Fin.val same
  have bounded := source.isLt
  change source.val < length + length + 1 at bounded
  change (if source.val < length then source.val
    else if source.val < length + length then (width params) + (source.val - length)
    else (width params) + (width params)) =
      (width params) + ((width params) - 1 - index.val) at location
  have within := index.isLt
  split_ifs at location <;> omega

/-- All original low bits remain unchanged, including when the quantum control is true. -/
lemma suffixIncrement_low (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (state : (Registers params)) :
    ((suffixIncrementStep params) length fits state).1.2.val % 2 ^ ((width params) - length) =
      state.1.2.val % 2 ^ ((width params) - length) := by
  apply Nat.eq_of_testBit_eq
  intro index
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases low : index < (width params) - length
  · let selected : Fin (width params) := ⟨index, by omega⟩
    have read := ((suffixSubsystem params) length fits).full_step_other_read (source_onto length)
      (encoding_onto params) ((targetBit params) selected) ((low_target_outside params) length
        fits selected low)
      MAU.Addition.HRS.controlledBorrowedIncrementOutput state
    simpa only [low, decide_true, Bool.true_and, suffixIncrementStep, targetBit,
      MAU.Addition.TTK.ttkWithOverflowBit_get, MAU.Addition.TTK.ttkRightBit_get,
      selected] using read
  · simp only [low, decide_false, Bool.false_and]

/-- A true original control adds the actual suffix place value modulo the full word. -/
lemma suffixIncrement_target_of_control (params : Parameters) (length : Nat) (fits : length ≤
    (width params))
    (state : (Registers params)) (selected : state.2 = true) :
    ((suffixIncrementStep params) length fits state).1.2.val =
      (state.1.2.val + 2 ^ ((width params) - length)) % 2 ^ (width params) := by
  have high := congrArg Fin.val ((suffixIncrement_high params) length fits state)
  rw [ite_eq_left selected, Nat.FixedWidth.wordIncrement_val] at high
  have result := Nat.FixedWidth.ModularSuffix.increment_of_low_high
    (Nat.two_pow_pos ((width params) - length)) ((suffixIncrement_low params) length fits state)
      high
  have widths : (width params) - length + length = (width params) := by omega
  rw [← Nat.pow_add, widths] at result
  exact result

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
