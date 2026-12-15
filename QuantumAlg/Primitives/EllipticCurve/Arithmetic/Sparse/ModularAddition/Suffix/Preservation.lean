/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix

/-!
# Preservation of the borrowed addend and inactive suffixes
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

private lemma borrowed_wire (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (index : Fin length) :
    ((suffixSubsystem params) length fits).wires
        (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.leftBit length index)).wire =
      ((addendBit params) ((highIndex params) length fits index)).wire := by
  apply Fin.ext
  change (if length - 1 - index.val < length then _
    else if length - 1 - index.val < length + length then _ else _) = _
  have bounded := index.isLt
  rw [ite_eq_left (by omega)]
  change length - 1 - index.val = (width params) - 1 - ((width params) - length + index.val)
  omega

private lemma low_addend_outside (params : Parameters) (length : Nat) (fits : length ≤ (width
    params)) (index : Fin (width params))
    (low : index.val < (width params) - length) :
    ((addendBit params) index).wire ∉ Set.range ((suffixSubsystem params) length fits).wires := by
  rintro ⟨source, same⟩
  have location := congrArg Fin.val same
  have bounded := source.isLt
  change source.val < length + length + 1 at bounded
  change (if source.val < length then source.val
    else if source.val < length + length then (width params) + (source.val - length)
    else (width params) + (width params)) = (width params) - 1 - index.val at location
  have within := index.isLt
  split_ifs at location <;> omega

/-- Every actual addend bit is retained, including the borrowed high subword. -/
lemma suffixIncrement_addend (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (state : (Registers params)) :
    ((suffixIncrementStep params) length fits state).1.1 = state.1.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < (width params) - length
  · have read := ((suffixSubsystem params) length fits).full_step_other_read (source_onto length)
      (encoding_onto params) ((addendBit params) index) ((low_addend_outside params) length fits
        index low)
      MAU.Addition.HRS.controlledBorrowedIncrementOutput state
    simpa only [suffixIncrementStep, addendBit,
      MAU.Addition.TTK.ttkWithOverflowBit_get,
      MAU.Addition.TTK.ttkLeftBit_get] using read
  · let selected : Fin length := ⟨index.val - ((width params) - length), by
      have within := index.isLt
      omega⟩
    have same : (highIndex params) length fits selected = index := by
      apply Fin.ext
      dsimp only [highIndex, selected]
      omega
    have before := ((suffixSubsystem params) length fits).full_source_read (source_onto length)
      (encoding_onto params)
      (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.leftBit length selected))
      ((addendBit params) ((highIndex params) length fits selected)) ((borrowed_wire params)
        length fits selected) state
    have after := ((suffixSubsystem params) length fits).full_step_source_read (source_onto length)
      (encoding_onto params)
      (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.leftBit length selected))
      ((addendBit params) ((highIndex params) length fits selected)) ((borrowed_wire params)
        length fits selected)
      MAU.Addition.HRS.controlledBorrowedIncrementOutput state
    have restored : ∀ original : MAU.Addition.TTK.OverflowRegisters length,
        (MAU.Addition.HRS.controlledBorrowedIncrementOutput original).1.1 = original.1.1 := by
      intro original
      have actual := MAU.Addition.HRS.hrsControlledBorrowedIncrement_restores length original
      rw [MAU.Addition.HRS.hrsControlledBorrowedIncrement_step] at actual
      exact actual.1
    simp only [same, MAU.Addition.TTK.ttkWithOverflowBit_get,
      MAU.Addition.TTK.ttkLeftBit_get, restored] at before after
    simpa only [suffixIncrementStep, addendBit,
      MAU.Addition.TTK.ttkWithOverflowBit_get,
      MAU.Addition.TTK.ttkLeftBit_get] using after.trans before

/-- A false original flag makes the entire actual physical action the identity. -/
lemma suffixIncrement_of_control_false (params : Parameters) (length : Nat) (fits : length ≤
    (width params))
    (state : (Registers params)) (disabled : state.2 = false) :
    (suffixIncrementStep params) length fits state = state := by
  let placement := ((suffixSubsystem params) length fits).full (source_onto length) (encoding_onto
    params)
  have control : (placement.grouping state).1.2 = false :=
    ((suffix_grouped_control params) length fits state).trans disabled
  have fixed : MAU.Addition.HRS.controlledBorrowedIncrementOutput
      (placement.grouping state).1 = (placement.grouping state).1 := by
    dsimp only [MAU.Addition.HRS.controlledBorrowedIncrementOutput]
    rw [control]
    rfl
  change placement.grouping.symm
    (MAU.Addition.HRS.controlledBorrowedIncrementOutput (placement.grouping state).1,
      (placement.grouping state).2) = state
  rw [fixed]
  exact placement.grouping.symm_apply_apply state

/-- The complete original frame translates only its target word under the original flag. -/
def suffixWordStep (params : Parameters) (length : Nat) (state : (Registers params)) : (Registers
    params) :=
  if state.2 then
    ((state.1.1, ⟨(state.1.2.val + 2 ^ ((width params) - length)) % 2 ^ (width params),
      Nat.mod_lt _ (Nat.two_pow_pos (width params))⟩), state.2)
  else state

/-- Full native semantics, including the complete arbitrary borrowed word and flag. -/
lemma suffixIncrementStep_eq_wordStep (params : Parameters) (length : Nat) (fits : length ≤ (width
    params))
    (state : (Registers params)) :
    (suffixIncrementStep params) length fits state = (suffixWordStep params) length state := by
  by_cases selected : state.2 = true
  · rw [suffixWordStep, ite_eq_left selected]
    apply Prod.ext
    · apply Prod.ext
      · exact (suffixIncrement_addend params) length fits state
      · apply Fin.ext
        exact (suffixIncrement_target_of_control params) length fits state selected
    · exact (suffixIncrement_control params) length fits state
  · have disabled : state.2 = false := Bool.eq_false_iff.mpr selected
    rw [suffixWordStep, ite_eq_right selected]
    exact (suffixIncrement_of_control_false params) length fits state disabled

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
