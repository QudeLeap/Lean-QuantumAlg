/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import Mathlib.Data.Nat.Bitwise
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Correction.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix.Preservation

/-! # Original low-bit CNOT equals the paid full increment on the selected-even branch -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Correction

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

private def lowWordBit (length : Nat) (positive : 0 < length) :
    EncodedBit (BinaryLabelEncoding.finIdentity length) :=
  BinaryLabelEncoding.finIdentityBit length (WireAddress.littleEndianWire ⟨0, positive⟩)

private lemma lowWordBit_flip_value (length : Nat) (positive : 0 < length)
    (word : Fin (2 ^ length)) :
    ((lowWordBit length positive).flip word).val = word.val ^^^ 1 := by
  change word.val ^^^ 2 ^ (WireAddress.bitIndex
    (WireAddress.littleEndianWire (⟨0, positive⟩ : Fin length))).val = word.val ^^^ 1
  rw [WireAddress.bitIndex_littleEndianWire]
  rfl

private lemma lowWordBit_flip_even (length : Nat) (positive : 0 < length)
    (word : Fin (2 ^ length)) (even : word.val % 2 = 0) :
    (lowWordBit length positive).flip word = Nat.FixedWidth.wordIncrement length word := by
  have value : ((lowWordBit length positive).flip word).val = word.val + 1 :=
    (lowWordBit_flip_value length positive word).trans
      (Nat.xor_one_of_even (Nat.even_iff.mpr even))
  have fits : word.val + 1 < 2 ^ length := value ▸
    ((lowWordBit length positive).flip word).isLt
  exact Fin.ext (value.trans (Nat.mod_eq_of_lt fits).symm)

private lemma width_positive (params : Parameters) : 0 < width params := by
  have enough := atLeastTwo params
  omega

private lemma full_suffix_word (params : Parameters) (state : Registers params) :
    suffixWordStep params (width params) state =
      if state.2 then
        ((state.1.1, Nat.FixedWidth.wordIncrement (width params) state.1.2), state.2)
      else state := by
  simp only [suffixWordStep, Nat.sub_self, Nat.pow_zero, Nat.FixedWidth.wordIncrement]

private lemma first_step_eq_word (params : Parameters) (state : Registers params)
    (even : state.2 = true → state.1.2.val % 2 = 0) :
    cnotStep (reductionBit params) (targetLow params) state =
      suffixWordStep params (width params) state := by
  have actual : cnotStep (reductionBit params) (targetLow params) state =
      if state.2 then
        ((state.1.1, (lowWordBit (width params) (width_positive params)).flip state.1.2), state.2)
      else state := rfl
  have pure :
      (if state.2 then
        ((state.1.1, (lowWordBit (width params) (width_positive params)).flip state.1.2), state.2)
      else state) =
      (if state.2 then
        ((state.1.1, Nat.FixedWidth.wordIncrement (width params) state.1.2), state.2)
      else state) := by
    by_cases selected : state.2 = true
    · rw [ite_eq_left selected, ite_eq_left selected]
      exact congrArg (fun word : Word params => ((state.1.1, word), state.2))
        (lowWordBit_flip_even (width params) (width_positive params) state.1.2 (even selected))
    · rw [ite_eq_right selected, ite_eq_right selected]
  exact actual.trans (pure.trans (full_suffix_word params state).symm)

/-- No target assumption is imposed on the disabled branch; all source work is retained. -/
lemma correctionStep_eq_sparseComplement (params : Parameters) (state : Registers params)
    (even : state.2 = true → state.1.2.val % 2 = 0) :
    correctionStep params state = sparseComplementStep params state := by
  have first := (first_step_eq_word params state even).trans
    (suffixIncrementStep_eq_wordStep params (width params) le_rfl state).symm
  exact congrArg (stepList ((terms params).flatMap (signedSuffixGates params))) first

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Correction
