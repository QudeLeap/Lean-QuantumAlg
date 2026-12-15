/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Preservation

/-! # Complete inverse of the original-low-bit controlled parameterized increment -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

private lemma reverse_control_congr (params : Parameters) {first second : Registers params}
    (same : first = second) : (targetLow params).get first = (targetLow params).get second :=
  congrArg (targetLow params).get same

private lemma reverse_source_congr (params : Parameters) {first second : Registers params}
    (same : first = second) : first.1.1 = second.1.1 :=
  congrArg (fun state : Registers params => state.1.1) same

private lemma reverse_flag_congr (params : Parameters) {first second : Registers params}
    (same : first = second) : first.2 = second.2 :=
  congrArg (fun state : Registers params => state.2) same

private lemma reverse_coordinates_eq {First Second Third : Type}
    {first second : (First × Second) × Third}
    (left : first.1.1 = second.1.1) (right : first.1.2 = second.1.2)
    (flag : first.2 = second.2) : first = second :=
  Prod.ext (Prod.ext left right) flag

-- Transport certified coordinate equations without folding the actual native instruction list.
attribute [local irreducible] GateSpec.stepList evenSuffixStep

def evenSuffixReverseWordStep (params : Parameters) (length : Nat) (state : Registers params) :
    Registers params :=
  if (targetLow params).get state then
    ((state.1.1,
      ⟨(state.1.2.val + (2 ^ width params - 2 ^ (width params - length))) % 2 ^ width params,
        Nat.mod_lt _ (Nat.two_pow_pos (width params))⟩), state.2)
  else state

lemma evenSuffix_reverse_control (params : Parameters) (length : Nat)
    (fits : length < width params) (state : Registers params) :
    (targetLow params).get (stepList (evenSuffixGates params length fits).reverse state) =
      (targetLow params).get state := by
  let before := stepList (evenSuffixGates params length fits).reverse state
  have forward : evenSuffixStep params length fits before = state := by
    have inverse := stepList_reverse_stepList (evenSuffixGates params length fits).reverse state
    rw [List.reverse_reverse, evenSuffixGates_step] at inverse
    exact inverse
  exact (evenSuffix_control params length fits before).symm.trans
    (reverse_control_congr params forward)

/-- Every native instruction, including every dirty-word repair, remains in the reversed list. -/
lemma evenSuffix_reverse_step (params : Parameters) (length : Nat) (fits : length < width params)
    (state : Registers params) :
    stepList (evenSuffixGates params length fits).reverse state =
      evenSuffixReverseWordStep params length state := by
  let before := stepList (evenSuffixGates params length fits).reverse state
  have forward : evenSuffixStep params length fits before = state := by
    have inverse := stepList_reverse_stepList (evenSuffixGates params length fits).reverse state
    rw [List.reverse_reverse, evenSuffixGates_step] at inverse
    exact inverse
  have control : (targetLow params).get before = (targetLow params).get state :=
    (evenSuffix_control params length fits before).symm.trans (reverse_control_congr params forward)
  have source : before.1.1 = state.1.1 :=
    (evenSuffix_addend params length fits before).symm.trans (reverse_source_congr params forward)
  have flag : before.2 = state.2 :=
    (evenSuffix_flag params length fits before).symm.trans (reverse_flag_congr params forward)
  by_cases selected : (targetLow params).get state = true
  · rw [evenSuffixReverseWordStep, ite_eq_left selected]
    have beforeSelected : (targetLow params).get before = true := control.trans selected
    have target := evenSuffix_target_of_control params length fits before beforeSelected
    rw [forward] at target
    have placeFits : 2 ^ (width params - length) ≤ 2 ^ width params :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have inverse := Nat.FixedWidth.ModularSuffix.increment_inverse
      (capacity := 2 ^ width params) (place := 2 ^ (width params - length))
      placeFits before.1.2.isLt
    rw [← target] at inverse
    exact reverse_coordinates_eq source (Fin.ext inverse.symm) flag
  · have disabled : (targetLow params).get state = false := Bool.eq_false_iff.mpr selected
    have beforeDisabled : (targetLow params).get before = false := control.trans disabled
    rw [evenSuffixReverseWordStep, ite_eq_right selected]
    exact (evenSuffix_of_control_false params length fits before beforeDisabled).symm.trans forward

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
