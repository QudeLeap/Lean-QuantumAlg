/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix.Preservation

/-!
# Exact reverse suffix arithmetic and cleanup
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

/-- Subtract the actual selected place value, retaining the original addend and control. -/
def suffixReverseWordStep (params : Parameters) (length : Nat) (state : (Registers params)) :
    (Registers params) :=
  if state.2 then
    ((state.1.1, ⟨(state.1.2.val + (2 ^ (width params) - 2 ^ ((width params) - length))) % 2 ^
      (width params),
      Nat.mod_lt _ (Nat.two_pow_pos (width params))⟩), state.2)
  else state

private lemma suffixWordStep_reverseWordStep (params : Parameters) (length : Nat) (state :
    (Registers params)) :
    (suffixWordStep params) length ((suffixReverseWordStep params) length state) = state := by
  have placeFits : 2 ^ ((width params) - length) ≤ 2 ^ (width params) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rcases state with ⟨⟨addend, target⟩, control⟩
  cases control with
  | false => rfl
  | true =>
      apply Prod.ext
      · apply Prod.ext
        · rfl
        · apply Fin.ext
          have inverse := Nat.FixedWidth.ModularSuffix.increment_inverse
            (capacity := 2 ^ (width params))
            (place := 2 ^ (width params) - 2 ^ ((width params) - length))
            (Nat.sub_le _ _) target.isLt
          rw [Nat.sub_sub_self placeFits] at inverse
          exact inverse
      · rfl

/-- Reversal includes every original dirty-wire restoration and subtracts the selected place. -/
lemma suffixIncrement_reverse_step (params : Parameters) (length : Nat) (fits : length ≤ (width
    params)) (state : (Registers params)) :
    stepList ((suffixIncrementGates params) length fits).reverse state =
      (suffixReverseWordStep params) length state := by
  let before := (suffixReverseWordStep params) length state
  have forward : stepList ((suffixIncrementGates params) length fits) before = state := by
    rw [suffixIncrementGates_step, suffixIncrementStep_eq_wordStep]
    exact (suffixWordStep_reverseWordStep params) length state
  have inverse := stepList_reverse_stepList ((suffixIncrementGates params) length fits) before
  rw [forward] at inverse
  exact inverse

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
