/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix

/-! # Complete dirty-word restoration and unsigned action of the actual even suffix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

private lemma borrowed_wire (params : Parameters) (length : Nat) (fits : length < width params)
    (index : Fin length) :
    (evenSuffixSubsystem params length fits).wires
        (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.leftBit length index)).wire =
      (addendBit params
        (ModularAddition.highIndex params length (Nat.le_of_lt fits) index)).wire := by
  apply Fin.ext
  change (if length - 1 - index.val < length then _
    else if length - 1 - index.val < length + length then _ else _) = _
  have bounded := index.isLt
  rw [ite_eq_left (by omega)]
  change length - 1 - index.val = width params - 1 - (width params - length + index.val)
  omega

private lemma low_addend_outside (params : Parameters) (length : Nat)
    (fits : length < width params) (index : Fin (width params))
    (low : index.val < width params - length) :
    (addendBit params index).wire ∉ Set.range (evenSuffixSubsystem params length fits).wires := by
  rintro ⟨source, same⟩
  have location := congrArg Fin.val same
  have bounded := source.isLt
  change source.val < length + length + 1 at bounded
  change (if source.val < length then source.val
    else if source.val < length + length then width params + (source.val - length)
    else width params + width params - 1) = width params - 1 - index.val at location
  have within := index.isLt
  split_ifs at location <;> omega

/-- The entire addend is restored, including the selected borrowed high subword. -/
lemma evenSuffix_addend (params : Parameters) (length : Nat) (fits : length < width params)
    (state : Registers params) :
    (evenSuffixStep params length fits state).1.1 = state.1.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < width params - length
  · have read := (evenSuffixSubsystem params length fits).full_step_other_read
      (ModularAddition.source_onto length) (encoding_onto params) (addendBit params index)
      (low_addend_outside params length fits index low)
      MAU.Addition.HRS.controlledBorrowedIncrementOutput state
    simpa only [evenSuffixStep, addendBit, MAU.Addition.TTK.ttkWithOverflowBit_get,
      MAU.Addition.TTK.ttkLeftBit_get] using read
  · let selected : Fin length := ⟨index.val - (width params - length), by
      have within := index.isLt
      omega⟩
    have same : ModularAddition.highIndex params length (Nat.le_of_lt fits) selected = index := by
      apply Fin.ext
      dsimp only [ModularAddition.highIndex, selected]
      omega
    have before := (evenSuffixSubsystem params length fits).full_source_read
      (ModularAddition.source_onto length) (encoding_onto params)
      (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.leftBit length selected))
      (addendBit params (ModularAddition.highIndex params length (Nat.le_of_lt fits) selected))
      (borrowed_wire params length fits selected) state
    have after := (evenSuffixSubsystem params length fits).full_step_source_read
      (ModularAddition.source_onto length) (encoding_onto params)
      (MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.leftBit length selected))
      (addendBit params (ModularAddition.highIndex params length (Nat.le_of_lt fits) selected))
      (borrowed_wire params length fits selected)
      MAU.Addition.HRS.controlledBorrowedIncrementOutput state
    have restored : ∀ original : MAU.Addition.TTK.OverflowRegisters length,
        (MAU.Addition.HRS.controlledBorrowedIncrementOutput original).1.1 = original.1.1 := by
      intro original
      have actual := MAU.Addition.HRS.hrsControlledBorrowedIncrement_restores length original
      rw [MAU.Addition.HRS.hrsControlledBorrowedIncrement_step] at actual
      exact actual.1
    simp only [same, MAU.Addition.TTK.ttkWithOverflowBit_get,
      MAU.Addition.TTK.ttkLeftBit_get, restored] at before after
    simpa only [evenSuffixStep, addendBit, MAU.Addition.TTK.ttkWithOverflowBit_get,
      MAU.Addition.TTK.ttkLeftBit_get] using after.trans before

/-- A false original target control makes the entire selected physical action the identity. -/
lemma evenSuffix_of_control_false (params : Parameters) (length : Nat)
    (fits : length < width params) (state : Registers params)
    (disabled : (targetLow params).get state = false) :
    evenSuffixStep params length fits state = state := by
  let placement := (evenSuffixSubsystem params length fits).full
    (ModularAddition.source_onto length) (encoding_onto params)
  have control : (placement.grouping state).1.2 = false :=
    (evenSuffix_grouped_control params length fits state).trans disabled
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

private lemma reduction_outside (params : Parameters) (length : Nat)
    (fits : length < width params) :
    (reductionBit params).wire ∉ Set.range (evenSuffixSubsystem params length fits).wires := by
  rintro ⟨source, same⟩
  have location := congrArg Fin.val same
  have bounded := source.isLt
  change source.val < length + length + 1 at bounded
  change (if source.val < length then source.val
    else if source.val < length + length then width params + (source.val - length)
    else width params + width params - 1) = width params + width params at location
  split_ifs at location <;> omega

/-- The original reduction flag is outside the subsystem and retains arbitrary incoming values. -/
lemma evenSuffix_flag (params : Parameters) (length : Nat) (fits : length < width params)
    (state : Registers params) :
    (evenSuffixStep params length fits state).2 = state.2 := by
  have read := (evenSuffixSubsystem params length fits).full_step_other_read
    (ModularAddition.source_onto length) (encoding_onto params) (reductionBit params)
    (reduction_outside params length fits) MAU.Addition.HRS.controlledBorrowedIncrementOutput state
  simpa only [evenSuffixStep, reductionBit, MAU.Addition.TTK.ttkOverflowBit_get] using read

/-- The full target word translates under its original retained low-bit control. -/
def evenSuffixWordStep (params : Parameters) (length : Nat) (state : Registers params) :
    Registers params :=
  if (targetLow params).get state then
    ((state.1.1, ⟨(state.1.2.val + 2 ^ (width params - length)) % 2 ^ width params,
      Nat.mod_lt _ (Nat.two_pow_pos (width params))⟩), state.2)
  else state

/-- Exact full native semantics retains every arbitrary borrowed bit and flag. -/
lemma evenSuffixStep_eq_wordStep (params : Parameters) (length : Nat)
    (fits : length < width params) (state : Registers params) :
    evenSuffixStep params length fits state = evenSuffixWordStep params length state := by
  by_cases selected : (targetLow params).get state = true
  · rw [evenSuffixWordStep, ite_eq_left selected]
    apply Prod.ext
    · apply Prod.ext
      · exact evenSuffix_addend params length fits state
      · apply Fin.ext
        exact evenSuffix_target_of_control params length fits state selected
    · exact evenSuffix_flag params length fits state
  · have disabled : (targetLow params).get state = false := Bool.eq_false_iff.mpr selected
    rw [evenSuffixWordStep, ite_eq_right selected]
    exact evenSuffix_of_control_false params length fits state disabled

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
