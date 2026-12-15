/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Correction.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Reverse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Sparse.Program

/-! # Complete-word translation under an unchanged target low bit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

open Nat.FixedWidth.SignedPowers

private lemma forward_translation (params : Parameters) (length : Nat)
    (fits : length < width params) (state : Registers params) :
    evenSuffixStep params length fits state =
      fixedTranslation params ((targetLow params).get state)
        (2 ^ (width params - length)) state :=
  evenSuffixStep_eq_wordStep params length fits state

private lemma reverse_translation (params : Parameters) (length : Nat)
    (fits : length < width params) (state : Registers params) :
    stepList (evenSuffixGates params length fits).reverse state =
      fixedTranslation params ((targetLow params).get state)
        (capacity params - 2 ^ (width params - length)) state :=
  evenSuffix_reverse_step params length fits state

private lemma evenSignedSuffix_action (params : Parameters) (odd : complement params % 2 = 1)
    (t : { t // t ∈ terms params }) (state : Registers params) :
    stepList (evenSignedSuffixGates params odd t) state =
      fixedTranslation params ((targetLow params).get state)
        (residue (width params) t.val) state ∧
    (targetLow params).get (stepList (evenSignedSuffixGates params odd t) state) =
      (targetLow params).get state := by
  have fits := terms_fit params t.property
  cases flag : t.val.1
  · simp only [evenSignedSuffixGates, flag, Bool.false_eq_true, ↓reduceIte, residue]
    refine ⟨?_, evenSuffix_reverse_control params _ _ state⟩
    rw [reverse_translation, Nat.sub_sub_self fits, capacity]
  · simp only [evenSignedSuffixGates, flag, ↓reduceIte, residue, evenSuffixGates_step]
    refine ⟨?_, evenSuffix_control params _ _ state⟩
    rw [forward_translation, Nat.sub_sub_self fits]

/-- The low bit is excluded from every suffix and selects the entire even translation. -/
lemma evenFamilyStep_eq_wordStep (params : Parameters) (odd : complement params % 2 = 1)
    (state : Registers params) :
    evenFamilyStep params odd state =
      if (targetLow params).get state then
        ((state.1.1, ⟨(state.1.2.val + (complement params - 1)) % capacity params,
          Nat.mod_lt _ (Nat.two_pow_pos (width params))⟩), state.2)
      else state :=
  translate_terms params Subtype.val (targetLow params).get (evenSignedSuffixGates params odd)
    (List.attach_map_subtype_val (terms params))
    (fun t _ => evenSignedSuffix_action params odd t) state

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
