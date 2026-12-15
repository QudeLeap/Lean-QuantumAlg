/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Nondegenerate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Correction.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Cleanup.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Correctness

/-! # Complete canonical endpoint and flag restoration of nondegenerate sparse doubling -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

private lemma conditional_sum_word {Source : Type} {bound : Nat} (positive : 0 < bound)
    (source : Source) (word result : Fin bound) (selected : Bool) (amount : Nat)
    (numeric : (if selected then (word.val + amount) % bound else word.val) = result.val) :
    (if selected then
      ((source, (⟨(word.val + amount) % bound, Nat.mod_lt _ positive⟩ : Fin bound)), selected)
    else ((source, word), selected)) = ((source, result), selected) := by
  cases selected with
  | true =>
      simp only [↓reduceIte] at numeric ⊢
      exact congrArg (fun target : Fin bound => ((source, target), true)) (Fin.ext numeric)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at numeric ⊢
      exact congrArg (fun target : Fin bound => ((source, target), false)) (Fin.ext numeric)

private lemma corrected_intermediate (params : Parameters) (source target : Word params)
    (canonical : Canonical params target) :
    let middle := intermediateWord params target canonical
    let wrap := decide (modulus params ≤ middle.val)
    sparseComplementStep params ((source, middle), wrap) =
      ((source, doubledWord params target), wrap) := by
  dsimp only
  have numeric := Nat.FixedWidth.NearPower.double_conditional_complement_eq_mod
    (modulus_add_complement params) canonical
  have middleValue : (intermediateWord params target canonical).val =
      Nat.FixedWidth.NearPower.doubleIntermediate (modulus params) (capacity params) target.val :=
    rfl
  have resultValue : (doubledWord params target).val = (2 * target.val) % modulus params := rfl
  rw [← middleValue, ← resultValue] at numeric
  have scalar :
      (if decide (modulus params ≤ (intermediateWord params target canonical).val) then
        ((intermediateWord params target canonical).val + complement params) % capacity params
      else (intermediateWord params target canonical).val) = (doubledWord params target).val := by
    simpa only [decide_eq_true_eq] using numeric
  exact (sparseComplementStep_eq_wordStep params _).trans
    (conditional_sum_word (Nat.two_pow_pos (width params)) source
      (intermediateWord params target canonical) (doubledWord params target)
      (decide (modulus params ≤ (intermediateWord params target canonical).val))
      (complement params) scalar)

private lemma cleanup_iff_wrap (params : Parameters) (odd : modulus params % 2 = 1)
    (source target : Word params) (canonical : Canonical params target) (flag : Bool) :
    ((targetLow params).get ((source, doubledWord params target), flag) = true ∧
      (doubledWord params target).val < complement params) ↔
        modulus params ≤ (intermediateWord params target canonical).val := by
  have arithmetic := Nat.FixedWidth.NearPower.double_cleanup_iff
    (modulus_add_complement params) odd canonical
  rw [Nat.FixedWidth.NearPower.double_reduceOnce_eq_mod
    (modulus_add_complement params) canonical] at arithmetic
  have lowRead :
      (targetLow params).get ((source, doubledWord params target), flag) =
        (doubledWord params target).val.testBit 0 := by
    simp only [targetLow, targetBit, MAU.Addition.TTK.ttkWithOverflowBit_get,
      MAU.Addition.TTK.ttkRightBit_get]
  rw [lowRead, ← Nat.mod_two_eq_one_iff_testBit_zero]
  simpa only [doubledWord, intermediateWord] using arithmetic.symm

private lemma cleanup_from_wrap (params : Parameters) (certificate : Cleanup.Certificate params)
    (odd : complement params % 2 = 1) (source target : Word params) (wrap : Bool)
    (condition : ((targetLow params).get ((source, target), wrap) = true ∧
      target.val < complement params) ↔ wrap = true) :
    Cleanup.cleanupStep params certificate ((source, target), wrap) =
      ((source, target), false) := by
  have actual := Cleanup.doublingCleanup_step_eq params certificate odd ((source, target), wrap)
  have pure :
      (if (targetLow params).get ((source, target), wrap) = true ∧
          target.val < complement params then
        (reductionBit params).flip ((source, target), wrap) else ((source, target), wrap)) =
      ((source, target), false) := by
    cases wrap with
    | true =>
        rw [ite_eq_left (condition.mpr rfl)]
        rfl
    | false =>
        rw [ite_eq_right (fun selected => Bool.false_ne_true (condition.mp selected))]
        rfl
  exact actual.trans pure

private lemma proposition_iff_decide (selected : Prop) [Decidable selected] :
    selected ↔ decide selected = true := by simp only [decide_eq_true_eq]

/-- The complete literal action doubles canonical targets and restores all dirty source work. -/
lemma nondegenerate_clean_canonical (params : Parameters) (odd : modulus params % 2 = 1)
    (certificate : Cleanup.Certificate params) (source target : Word params)
    (canonical : Canonical params target) :
    nondegenerateStep params odd certificate ((source, target), false) =
      ((source, doubledWord params target), false) := by
  let middle := intermediateWord params target canonical
  let wrap := decide (modulus params ≤ middle.val)
  have carried : complementCarryStep params ((source, middle), false) =
      ((source, middle), wrap) :=
    (carry_flag_step params ((source, middle), false)).trans
      (congrArg (fun flag : Bool => ((source, middle), flag)) (Bool.false_xor wrap))
  have even : wrap = true → middle.val % 2 = 0 := by
    intro selected
    have wrapped : modulus params ≤ middle.val := of_decide_eq_true selected
    exact Nat.FixedWidth.NearPower.doubleIntermediate_even_of_wrap canonical wrapped
  have corrected : Correction.correctionStep params ((source, middle), wrap) =
      ((source, doubledWord params target), wrap) :=
    (Correction.correctionStep_eq_sparseComplement params _ even).trans
      (corrected_intermediate params source target canonical)
  have condition :
      ((targetLow params).get ((source, doubledWord params target), wrap) = true ∧
        (doubledWord params target).val < complement params) ↔ wrap = true :=
    (cleanup_iff_wrap params odd source target canonical wrap).trans
      (proposition_iff_decide (modulus params ≤ middle.val))
  have afterCarry :=
    (congrArg (complementCarryStep params)
      (rotation_evenFamily_clean params (complement_odd_of_modulus_odd params odd)
        source target canonical)).trans carried
  have afterCorrection := (congrArg (Correction.correctionStep params) afterCarry).trans corrected
  exact (congrArg (Cleanup.cleanupStep params certificate) afterCorrection).trans
    (cleanup_from_wrap params certificate (complement_odd_of_modulus_odd params odd)
      source (doubledWord params target) wrap condition)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
