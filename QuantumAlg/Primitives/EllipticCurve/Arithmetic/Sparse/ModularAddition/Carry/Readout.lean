/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Carry
import all QuantumAlg.Util.Nat.FixedWidth

/-!
# Physical input and output of the complement carry
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

private lemma pair_selected {Source Rest Target : Type} (grouping : Target ≃ Source × Rest)
    (test : Source → Bool) (update : Source → Source) (state : Target) :
    grouping.symm
        ((if test (grouping state).1 then update (grouping state).1 else (grouping state).1),
          (grouping state).2) =
      if test (grouping state).1 then
        grouping.symm (update (grouping state).1, (grouping state).2) else state := by
  by_cases selected : test (grouping state).1 = true
  · rw [ite_eq_left selected, ite_eq_left selected]
  · rw [ite_eq_right selected, ite_eq_right selected]
    exact grouping.symm_apply_apply state

private lemma full_pair_selected {Source Rest Target : Type}
    {source : BinaryLabelEncoding (Source × Rest)} {target : BinaryLabelEncoding Target}
    (placement : FullPlacement source target) (test : Source → Bool) (update : Source → Source)
    (state : Target) :
    placement.step (fun pair =>
      ((if test pair.1 then update pair.1 else pair.1), pair.2)) state =
      if test (placement.grouping state).1 then
        placement.step (fun pair => (update pair.1, pair.2)) state else state := by
  unfold FullPlacement.step
  exact pair_selected placement.grouping test update state

private lemma input_wire (params : Parameters) (index : Fin (width params)) :
    (carrySubsystem params).wires (MAU.Addition.HRS.carryInputBit (width params) index).wire =
      ((targetBit params) index).wire := by
  apply Fin.ext
  change (if (width params) - 1 - index.val < (width params) then (width params) + ((width params)
    - 1 - index.val)
    else if (width params) - 1 - index.val = (width params) then (width params) + (width params)
    else (width params) - 1 - index.val - (width params) - 1) = (width params) + ((width params) -
      1 - index.val)
  have bounded := index.isLt
  rw [ite_eq_left (by simp only [width] at bounded ⊢; omega)]

private lemma output_wire (params : Parameters) :
    (carrySubsystem params).wires (MAU.Addition.HRS.carryOutputBit (width params)).wire =
      (reductionBit params).wire := by
  apply Fin.ext
  have actualWire : (MAU.Addition.HRS.carryOutputBit (width params)).wire.val = (width params) := by
    change (width params) + ((width params) - 2 + 1 - 1 - ((width params) - 2)) = (width params)
    omega
  change (if (MAU.Addition.HRS.carryOutputBit (width params)).wire.val < (width params) then
    (width params) + (MAU.Addition.HRS.carryOutputBit (width params)).wire.val
    else if (MAU.Addition.HRS.carryOutputBit (width params)).wire.val = (width params) then (width
      params) + (width params)
    else (MAU.Addition.HRS.carryOutputBit (width params)).wire.val - (width params) - 1) = (width
      params) + (width params)
  rw [actualWire, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]

/-- The complete physical grouping reads the actual target word, with no basis restriction. -/
lemma complementCarry_grouped_input (params : Parameters) (state : (Registers params)) :
    (((carrySubsystem params).full (carryEncoding_onto params) (encoding_onto params)).grouping
      state).1.1 =
      state.1.2 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have read := (carrySubsystem params).full_source_read (carryEncoding_onto params) (encoding_onto
    params)
    (MAU.Addition.HRS.carryInputBit (width params) index) ((targetBit params) index) ((input_wire
      params) index) state
  simpa only [MAU.Addition.HRS.hrsCarryInputBit_get, targetBit,
    MAU.Addition.TTK.ttkWithOverflowBit_get, MAU.Addition.TTK.ttkRightBit_get] using read

private lemma output_flip (params : Parameters) (state : (Registers params)) :
    ((carrySubsystem params).full (carryEncoding_onto params) (encoding_onto params)).step
      (fun pair => ((MAU.Addition.HRS.carryOutputBit (width params)).flip pair.1, pair.2)) state =
        (reductionBit params).flip state := by
  have same : (carrySubsystem params).placeBit (carryEncoding_onto params) (encoding_onto params)
      (MAU.Addition.HRS.carryOutputBit (width params)) = (reductionBit params) :=
    EncodedBit.eq_of_wire_eq _ _
      (((carrySubsystem params).placeBit_wire (carryEncoding_onto params) (encoding_onto params)
        _).trans (output_wire params))
  exact congrArg (fun bit : EncodedBit (encoding params) => bit.flip state) same

/-- Carry by the actual sparse complement is exactly a modulus-comparison XOR. -/
lemma complementCarry_step_eq (params : Parameters) (state : (Registers params)) :
    (complementCarryStep params) state =
      if (modulus params) ≤ state.1.2.val then (reductionBit params).flip state else state := by
  have grouped := (complementCarry_grouped_input params) state
  have comparison :
      (capacity params) ≤
          (((carrySubsystem params).full (carryEncoding_onto params) (encoding_onto
            params)).grouping state).1.1.val +
            (complement params) ↔ (modulus params) ≤ state.1.2.val := by
    rw [grouped]
    have exactCapacity := (modulus_add_complement params)
    omega
  have transported := full_pair_selected
    ((carrySubsystem params).full (carryEncoding_onto params) (encoding_onto params))
    (fun original : MAU.Addition.HRS.CarryRegisters (width params) =>
      decide (2 ^ (width params) ≤ original.1.val + (complementWord params).val))
    (MAU.Addition.HRS.carryOutputBit (width params)).flip state
  have source : (complementCarryStep params) state =
      if decide ((capacity params) ≤
          (((carrySubsystem params).full (carryEncoding_onto params) (encoding_onto
            params)).grouping state).1.1.val +
            (complement params)) then
        ((carrySubsystem params).full (carryEncoding_onto params) (encoding_onto params)).step
          (fun pair => ((MAU.Addition.HRS.carryOutputBit (width params)).flip pair.1, pair.2)) state
      else state := by
    dsimp only [complementCarryStep, MAU.Addition.HRS.carryOutput]
    exact transported
  rw [source]
  by_cases selected : (modulus params) ≤ state.1.2.val
  · rw [ite_eq_left (decide_eq_true (comparison.mpr selected)), ite_eq_left selected]
    exact (output_flip params) state
  · rw [ite_eq_right (by simpa only [decide_eq_true_eq] using (not_congr comparison).mpr selected),
      ite_eq_right selected]

/-- The placed literal instructions have the same exact comparison action. -/
lemma complementCarryGates_step_eq (params : Parameters) (state : (Registers params)) :
    EncodedBit.GateSpec.stepList (complementCarryGates params) state =
      if (modulus params) ≤ state.1.2.val then (reductionBit params).flip state else state := by
  rw [complementCarryGates_step, complementCarry_step_eq]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
