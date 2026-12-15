/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix.Reverse

/-!
# Whole-word semantics of the sparse correction
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

/-- Add the exact sparse complement under the existing flag, retaining every other coordinate. -/
def complementWordStep (params : Parameters) (state : (Registers params)) : (Registers params) :=
  if state.2 then
    ((state.1.1, ⟨(state.1.2.val + (complement params)) % 2 ^ (width params),
      Nat.mod_lt _ (Nat.two_pow_pos (width params))⟩), state.2)
  else state

open Nat.FixedWidth.SignedPowers

private lemma signedSuffix_action (params : Parameters) (t : Term) (ht : t ∈ terms params)
    (state : Registers params) :
    stepList (signedSuffixGates params t) state =
      fixedTranslation params state.2 (residue (width params) t) state ∧
    (stepList (signedSuffixGates params t) state).2 = state.2 := by
  have act : stepList (signedSuffixGates params t) state =
      fixedTranslation params state.2 (residue (width params) t) state := by
    cases flag : t.1 <;> simp only [signedSuffixGates, flag, Bool.false_eq_true, ↓reduceIte,
      suffixIncrement_reverse_step, suffixIncrementGates_step, suffixIncrementStep_eq_wordStep,
      suffixWordStep, suffixReverseWordStep, fixedTranslation, residue, capacity,
      Nat.sub_sub_self (terms_fit params ht)]
  refine ⟨act, ?_⟩
  rw [act, fixedTranslation]
  split <;> rfl

/-- The leading increment and all signed translations add the whole complement. -/
lemma sparseComplementStep_eq_wordStep (params : Parameters) (state : Registers params) :
    sparseComplementStep params state = complementWordStep params state := by
  rw [sparseComplementStep, suffixIncrementStep_eq_wordStep,
    translate_terms params id Prod.snd _ (List.map_id _) (signedSuffix_action params)]
  have positive : 0 < complement params := params.complementPositive
  rcases state with ⟨⟨addend, target⟩, control⟩
  cases control <;> simp only [suffixWordStep, fixedTranslation, complementWordStep,
    Bool.false_eq_true, ↓reduceIte, capacity, Nat.sub_self, Nat.pow_zero, Nat.mod_add_mod,
    Nat.add_assoc, Nat.add_sub_of_le positive]

/-- The same native correction retains all phases with this exact complete-word action. -/
lemma sparseComplement_word_realizes (params : Parameters) (environment :
    OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (sparseComplementProgram params) environment
      (complementWordStep params) := by
  exact realizesList_congrStep (QubitLayout.canonical _) .empty (sparseComplementGates params)
    (fun state => ((sparseComplementGates_step params) state).trans
      ((sparseComplementStep_eq_wordStep params) state)) environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
