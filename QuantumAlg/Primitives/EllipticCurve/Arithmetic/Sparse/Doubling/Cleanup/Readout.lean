/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Cleanup.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Carry.Readout

/-! # Complete original-frame action of parameterized dirty-work doubling cleanup -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Cleanup

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

private def upperIndex (params : Parameters) (index : Fin (highWidth params)) :
    Fin (width params) :=
  ⟨index.val + 1, by have within := index.isLt; have same := widths params; omega⟩

private lemma input_wire (params : Parameters) (certificate : Certificate params)
    (index : Fin (highWidth params)) :
    (comparisonSubsystem params certificate).wires
        (MAU.Addition.HRS.carryInputBit (highWidth params) index).wire =
      (targetBit params (upperIndex params index)).wire := by
  apply Fin.ext
  change (if highWidth params - 1 - index.val < highWidth params then
      width params + (highWidth params - 1 - index.val)
    else if highWidth params - 1 - index.val = highWidth params then width params + width params
    else highWidth params - 1 - index.val - highWidth params - 1) =
      width params + (width params - 1 - (index.val + 1))
  have within := index.isLt
  have relation := widths params
  rw [ite_eq_left (by omega)]
  omega

lemma doublingCleanup_grouped_input (params : Parameters) (certificate : Certificate params)
    (state : Registers params) :
    (((comparisonSubsystem params certificate).full (high_onto params)
      (encoding_onto params)).grouping state).1.1 =
        highWord params (highWidth params) (Nat.sub_le _ _) state.1.2 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have read := (comparisonSubsystem params certificate).full_source_read
    (high_onto params) (encoding_onto params)
    (MAU.Addition.HRS.carryInputBit (highWidth params) index)
    (targetBit params (upperIndex params index)) (input_wire params certificate index) state
  have widthGap : width params - highWidth params = 1 := by
    have enough := atLeastTwo params
    change width params - (width params - 1) = 1
    omega
  simpa only [MAU.Addition.HRS.hrsCarryInputBit_get, targetBit,
    MAU.Addition.TTK.ttkWithOverflowBit_get, MAU.Addition.TTK.ttkRightBit_get,
    upperIndex, highWord, widthGap, Nat.testBit_div_two_pow, Nat.add_comm] using read

private lemma output_wire (params : Parameters) (certificate : Certificate params) :
    (comparisonSubsystem params certificate).wires
        (MAU.Addition.HRS.carryOutputBit (highWidth params)).wire = (reductionBit params).wire := by
  apply Fin.ext
  have actualWire :
      (MAU.Addition.HRS.carryOutputBit (highWidth params)).wire.val = highWidth params := by
    change highWidth params +
      (highWidth params - 2 + 1 - 1 - (highWidth params - 2)) = highWidth params
    omega
  change (if (MAU.Addition.HRS.carryOutputBit (highWidth params)).wire.val < highWidth params then
      width params + (MAU.Addition.HRS.carryOutputBit (highWidth params)).wire.val
    else if (MAU.Addition.HRS.carryOutputBit (highWidth params)).wire.val = highWidth params then
      width params + width params
    else (MAU.Addition.HRS.carryOutputBit (highWidth params)).wire.val - highWidth params - 1) =
      width params + width params
  rw [actualWire, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]

private lemma output_flip (params : Parameters) (certificate : Certificate params)
    (state : Registers params) :
    ((comparisonSubsystem params certificate).full (high_onto params) (encoding_onto params)).step
      (fun pair => ((MAU.Addition.HRS.carryOutputBit (highWidth params)).flip pair.1, pair.2))
      state = (reductionBit params).flip state := by
  have same : (comparisonSubsystem params certificate).placeBit (high_onto params)
      (encoding_onto params) (MAU.Addition.HRS.carryOutputBit (highWidth params)) =
        reductionBit params :=
    EncodedBit.eq_of_wire_eq _ _
      (((comparisonSubsystem params certificate).placeBit_wire
        (high_onto params) (encoding_onto params) _).trans (output_wire params certificate))
  exact congrArg (fun bit : EncodedBit (encoding params) => bit.flip state) same

lemma doublingCleanup_comparison_step (params : Parameters) (certificate : Certificate params)
    (state : Registers params) :
    comparisonStep params certificate state =
      if complement params / 2 ≤ state.1.2.val / 2 then
        (reductionBit params).flip state else state := by
  have grouped := congrArg Fin.val (doublingCleanup_grouped_input params certificate state)
  have balance : complement params / 2 + (comparisonConstant params certificate).val =
      2 ^ highWidth params :=
    Nat.add_sub_of_le (Nat.le_of_lt (complement_half_bound params))
  have comparison :
      2 ^ highWidth params ≤
          (((comparisonSubsystem params certificate).full (high_onto params)
            (encoding_onto params)).grouping state).1.1.val +
              (comparisonConstant params certificate).val ↔
        complement params / 2 ≤ state.1.2.val / 2 := by
    have widthGap : width params - highWidth params = 1 := by
      have enough := atLeastTwo params
      change width params - (width params - 1) = 1
      omega
    simp only [highWord, widthGap, pow_one] at grouped
    rw [grouped]
    omega
  have transported := ModularAddition.full_pair_selected
    ((comparisonSubsystem params certificate).full (high_onto params) (encoding_onto params))
    (fun original : MAU.Addition.HRS.CarryRegisters (highWidth params) =>
      decide (2 ^ highWidth params ≤ original.1.val + (comparisonConstant params certificate).val))
    (MAU.Addition.HRS.carryOutputBit (highWidth params)).flip state
  have source : comparisonStep params certificate state =
      if decide (2 ^ highWidth params ≤
          (((comparisonSubsystem params certificate).full (high_onto params)
            (encoding_onto params)).grouping state).1.1.val +
              (comparisonConstant params certificate).val) then
        ((comparisonSubsystem params certificate).full (high_onto params)
          (encoding_onto params)).step
          (fun pair => ((MAU.Addition.HRS.carryOutputBit (highWidth params)).flip pair.1, pair.2))
          state
      else state := by
    dsimp only [comparisonStep, MAU.Addition.HRS.carryOutput]
    exact transported
  rw [source]
  by_cases selected : complement params / 2 ≤ state.1.2.val / 2
  · rw [ite_eq_left (decide_eq_true (comparison.mpr selected)), ite_eq_left selected]
    exact output_flip params certificate state
  · rw [ite_eq_right (by
      simpa only [decide_eq_true_eq] using (not_congr comparison).mpr selected),
      ite_eq_right selected]

private lemma reduction_flip_low (params : Parameters) (state : Registers params) :
    (targetLow params).get ((reductionBit params).flip state) = (targetLow params).get state :=
  EncodedBit.get_flip_of_wire_ne (reductionBit params) (targetLow params)
    (low_reduction_ne params).symm state

private lemma cleanup_upper_step (params : Parameters) (certificate : Certificate params)
    (state : Registers params) :
    cleanupStep params certificate state =
      if (targetLow params).get state = true ∧ state.1.2.val / 2 < complement params / 2 then
        (reductionBit params).flip state else state := by
  rw [cleanupStep, cleanupGates, stepList_append, selectedComparisonGates_step]
  by_cases selected : (targetLow params).get state = true
  · rw [ite_eq_left selected, doublingCleanup_comparison_step]
    by_cases small : state.1.2.val / 2 < complement params / 2
    · rw [ite_eq_right (Nat.not_le.mpr small), ite_eq_left ⟨selected, small⟩]
      change cnotStep (targetLow params) (reductionBit params) state =
        (reductionBit params).flip state
      rw [cnotStep, ite_eq_left selected]
    · rw [ite_eq_left (Nat.le_of_not_gt small), ite_eq_right (by omega)]
      change cnotStep (targetLow params) (reductionBit params)
        ((reductionBit params).flip state) = state
      rw [cnotStep, reduction_flip_low, ite_eq_left selected, EncodedBit.flip_flip]
  · rw [ite_eq_right selected, ite_eq_right (fun condition => selected condition.1)]
    change cnotStep (targetLow params) (reductionBit params) state = state
    rw [cnotStep, ite_eq_right selected]

/-- Cleanup restores all original data and toggles only odd targets below the odd complement. -/
lemma doublingCleanup_step_eq (params : Parameters) (certificate : Certificate params)
    (oddComplement : complement params % 2 = 1) (state : Registers params) :
    cleanupStep params certificate state =
      if (targetLow params).get state = true ∧ state.1.2.val < complement params then
        (reductionBit params).flip state else state := by
  have upper := cleanup_upper_step params certificate state
  by_cases selected : (targetLow params).get state = true
  · have odd : state.1.2.val % 2 = 1 := by
      have bit : state.1.2.val.testBit 0 = true := by
        simpa only [targetLow, targetBit, MAU.Addition.TTK.ttkWithOverflowBit_get,
          MAU.Addition.TTK.ttkRightBit_get] using selected
      have nonzero := Nat.BinaryArithmetic.mod_two_ne_zero_of_testBit_zero_true _ bit
      omega
    have comparison := Nat.FixedWidth.NearPower.odd_comparison_upper_bits oddComplement odd
    by_cases small : state.1.2.val < complement params
    · rw [ite_eq_left ⟨selected, comparison.mp small⟩] at upper
      rw [ite_eq_left ⟨selected, small⟩]
      exact upper
    · rw [ite_eq_right (fun condition => small (comparison.mpr condition.2))] at upper
      rw [ite_eq_right (fun condition => small condition.2)]
      exact upper
  · rw [ite_eq_right (fun condition => selected condition.1)] at upper
    rw [ite_eq_right (fun condition => selected condition.1)]
    exact upper

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Cleanup
