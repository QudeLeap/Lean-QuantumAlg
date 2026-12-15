/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Suffix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix.Readout

/-! # Original target-low-bit control and complete parameterized target readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

/-- The existing low target bit, with no allocated control wire. -/
def targetLow (params : Parameters) : EncodedBit (encoding params) :=
  targetBit params ⟨0, by have enough := atLeastTwo params; omega⟩

private lemma target_wire (params : Parameters) (length : Nat) (fits : length < width params)
    (index : Fin length) :
    (evenSuffixSubsystem params length fits).wires
        (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.rightBit length index)).wire =
      (targetBit params
        (ModularAddition.highIndex params length (Nat.le_of_lt fits) index)).wire := by
  apply Fin.ext
  change (if length + (length - 1 - index.val) < length then _
    else if length + (length - 1 - index.val) < length + length then _ else _) = _
  have bounded := index.isLt
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  change width params + (length + (length - 1 - index.val) - length) =
    width params + (width params - 1 - (width params - length + index.val))
  omega

private lemma control_wire (params : Parameters) (length : Nat) (fits : length < width params) :
    (evenSuffixSubsystem params length fits).wires (MAU.Addition.TTK.overflowBit length).wire =
      (targetLow params).wire := by
  apply Fin.ext
  change (if length + length < length then _
    else if length + length < length + length then _ else _) =
      width params + (width params - 1 - 0)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

lemma evenSuffix_grouped_target (params : Parameters) (length : Nat)
    (fits : length < width params) (state : Registers params) :
    (((evenSuffixSubsystem params length fits).full (ModularAddition.source_onto length)
      (encoding_onto params)).grouping state).1.1.2 =
        highWord params length (Nat.le_of_lt fits) state.1.2 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have read := (evenSuffixSubsystem params length fits).full_source_read
    (ModularAddition.source_onto length) (encoding_onto params)
    (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.rightBit length index))
    (targetBit params (ModularAddition.highIndex params length (Nat.le_of_lt fits) index))
    (target_wire params length fits index) state
  simpa only [MAU.Addition.TTK.ttkWithOverflowBit_get,
    MAU.Addition.TTK.ttkRightBit_get, targetBit, ModularAddition.highIndex, highWord,
    Nat.testBit_div_two_pow, Nat.add_comm] using read

lemma evenSuffix_grouped_control (params : Parameters) (length : Nat)
    (fits : length < width params) (state : Registers params) :
    (((evenSuffixSubsystem params length fits).full (ModularAddition.source_onto length)
      (encoding_onto params)).grouping state).1.2 = (targetLow params).get state :=
  (evenSuffixSubsystem params length fits).full_source_read (ModularAddition.source_onto length)
    (encoding_onto params) (MAU.Addition.TTK.overflowBit length) (targetLow params)
    (control_wire params length fits) state

/-- The original target control is restored for every incoming label. -/
lemma evenSuffix_control (params : Parameters) (length : Nat) (fits : length < width params)
    (state : Registers params) :
    (targetLow params).get (evenSuffixStep params length fits state) =
      (targetLow params).get state := by
  have after := (evenSuffixSubsystem params length fits).full_step_source_read
    (ModularAddition.source_onto length) (encoding_onto params)
    (MAU.Addition.TTK.overflowBit length) (targetLow params) (control_wire params length fits)
    MAU.Addition.HRS.controlledBorrowedIncrementOutput state
  have before := evenSuffix_grouped_control params length fits state
  change (targetLow params).get (evenSuffixStep params length fits state) =
    (MAU.Addition.HRS.controlledBorrowedIncrementOutput _).2 at after
  have restored : ∀ original : MAU.Addition.TTK.OverflowRegisters length,
      (MAU.Addition.HRS.controlledBorrowedIncrementOutput original).2 = original.2 := by
    intro original
    dsimp only [MAU.Addition.HRS.controlledBorrowedIncrementOutput]
    split <;> rfl
  exact after.trans ((restored _).trans before)

lemma evenSuffix_high (params : Parameters) (length : Nat) (fits : length < width params)
    (state : Registers params) :
    highWord params length (Nat.le_of_lt fits) (evenSuffixStep params length fits state).1.2 =
      if (targetLow params).get state then
        Nat.FixedWidth.wordIncrement length
          (highWord params length (Nat.le_of_lt fits) state.1.2)
      else highWord params length (Nat.le_of_lt fits) state.1.2 := by
  let grouped := ((evenSuffixSubsystem params length fits).full
    (ModularAddition.source_onto length) (encoding_onto params)).grouping state
  have after := evenSuffix_grouped_target params length fits
    (evenSuffixStep params length fits state)
  have action :
      (((evenSuffixSubsystem params length fits).full (ModularAddition.source_onto length)
        (encoding_onto params)).grouping (evenSuffixStep params length fits state)).1 =
          MAU.Addition.HRS.controlledBorrowedIncrementOutput grouped.1 := by
    simp only [evenSuffixStep, FullPlacement.step, Equiv.apply_symm_apply, grouped]
  rw [← after, action]
  have control := evenSuffix_grouped_control params length fits state
  have target := evenSuffix_grouped_target params length fits state
  change grouped.1.2 = (targetLow params).get state at control
  change grouped.1.1.2 = highWord params length (Nat.le_of_lt fits) state.1.2 at target
  dsimp only [MAU.Addition.HRS.controlledBorrowedIncrementOutput]
  rw [control]
  cases selected : (targetLow params).get state <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      MAU.Addition.HRS.borrowedIncrementOutput, target, Nat.FixedWidth.wordIncrement]

private lemma low_target_outside (params : Parameters) (length : Nat)
    (fits : length < width params) (index : Fin (width params))
    (low : index.val < width params - length) (nonzero : index.val ≠ 0) :
    (targetBit params index).wire ∉ Set.range (evenSuffixSubsystem params length fits).wires := by
  rintro ⟨source, same⟩
  have location := congrArg Fin.val same
  have bounded := source.isLt
  change source.val < length + length + 1 at bounded
  change (if source.val < length then source.val
    else if source.val < length + length then width params + (source.val - length)
    else width params + width params - 1) =
      width params + (width params - 1 - index.val) at location
  have within := index.isLt
  split_ifs at location <;> omega

/-- Low target bits are retained, including the selected control itself. -/
lemma evenSuffix_low (params : Parameters) (length : Nat) (fits : length < width params)
    (state : Registers params) :
    (evenSuffixStep params length fits state).1.2.val % 2 ^ (width params - length) =
      state.1.2.val % 2 ^ (width params - length) := by
  apply Nat.eq_of_testBit_eq
  intro index
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases low : index < width params - length
  · by_cases zero : index = 0
    · subst index
      have read := evenSuffix_control params length fits state
      simpa only [low, decide_true, Bool.true_and, targetLow, targetBit,
        MAU.Addition.TTK.ttkWithOverflowBit_get, MAU.Addition.TTK.ttkRightBit_get] using read
    · let selected : Fin (width params) := ⟨index, by omega⟩
      have read := (evenSuffixSubsystem params length fits).full_step_other_read
        (ModularAddition.source_onto length) (encoding_onto params) (targetBit params selected)
        (low_target_outside params length fits selected low zero)
        MAU.Addition.HRS.controlledBorrowedIncrementOutput state
      simpa only [low, decide_true, Bool.true_and, evenSuffixStep, targetBit,
        MAU.Addition.TTK.ttkWithOverflowBit_get, MAU.Addition.TTK.ttkRightBit_get,
        selected] using read
  · simp only [low, decide_false, Bool.false_and]

/-- The original low bit selects exactly this complete unsigned high-word increment. -/
lemma evenSuffix_target_of_control (params : Parameters) (length : Nat)
    (fits : length < width params) (state : Registers params)
    (selected : (targetLow params).get state = true) :
    (evenSuffixStep params length fits state).1.2.val =
      (state.1.2.val + 2 ^ (width params - length)) % 2 ^ width params := by
  have high := congrArg Fin.val (evenSuffix_high params length fits state)
  rw [ite_eq_left selected, Nat.FixedWidth.wordIncrement_val] at high
  have result := Nat.FixedWidth.ModularSuffix.increment_of_low_high
    (Nat.two_pow_pos (width params - length)) (evenSuffix_low params length fits state) high
  have widths : width params - length + length = width params := by omega
  rw [← Nat.pow_add, widths] at result
  exact result

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
