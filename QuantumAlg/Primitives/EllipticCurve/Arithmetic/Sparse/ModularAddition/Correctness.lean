/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Carry.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Sparse.Readout
import all QuantumAlg.Util.Nat.FixedWidth.Modular.NearPower.Carry

/-!
# Canonical modular addition with restored flags
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

/-- The mathematical modular sum in the original physical word. -/
def modularSumWord (params : Parameters) (left right : (Word params)) : (Word params) :=
  ⟨(left.val + right.val) % (modulus params),
    (Nat.mod_lt _ (modulus_positive params)).trans (modulus_lt_capacity params)⟩

private lemma carry_flag_step (params : Parameters) (state : (Registers params)) :
    (complementCarryStep params) state =
      (state.1, state.2 ^^ decide ((modulus params) ≤ state.1.2.val)) := by
  rw [complementCarry_step_eq]
  by_cases selected : (modulus params) ≤ state.1.2.val
  · rw [ite_eq_left selected, decide_eq_true selected, Bool.xor_true]
    rfl
  · rw [ite_eq_right selected, decide_eq_false selected, Bool.xor_false]

private lemma addition_step_readout (params : Parameters) (state : (Registers params)) :
    (additionStep params) state = MAU.Addition.TTK.comparisonOutput
      ((sparseComplementStep params) ((complementCarryStep params)
        (MAU.Addition.TTK.overflowOutput state))) :=
  rfl

/-- Exact canonical modular addition, with the supplied clean flag actually restored. -/
lemma addition_clean_canonical (params : Parameters) (left right : (Word params))
    (leftCanonical : (Canonical params) left) (rightCanonical : (Canonical params) right) :
    (additionStep params) ((left, right), false) = ((left, (modularSumWord params) left right),
      false) := by
  have leftBound : left.val < (modulus params) := leftCanonical
  have rightBound : right.val < (modulus params) := rightCanonical
  have sumBound : left.val + right.val < 2 * (modulus params) := by omega
  let lowWord : (Word params) :=
    ⟨(left.val + right.val) % (capacity params), Nat.mod_lt _ (Nat.two_pow_pos (width params))⟩
  let wrap : Bool := decide ((modulus params) ≤ left.val + right.val)
  have afterCarry :
      (complementCarryStep params) (MAU.Addition.TTK.overflowOutput ((left, right), false)) =
        ((left, lowWord), wrap) := by
    rw [carry_flag_step]
    change ((left, lowWord),
      (false ^^ decide ((capacity params) ≤ left.val + right.val)) ^^
        decide ((modulus params) ≤ (left.val + right.val) % (capacity params))) = ((left,
          lowWord), wrap)
    rw [Bool.false_xor,
      Nat.FixedWidth.NearPower.full_carry_xor_eq_wrap (modulus_add_complement params) sumBound]
  let corrected := (complementWordStep params) ((left, lowWord), wrap)
  have correctedAddend : corrected.1.1 = left := by
    dsimp only [corrected, complementWordStep]
    split <;> rfl
  have correctedFlag : corrected.2 = wrap := by
    dsimp only [corrected, complementWordStep]
    split <;> rfl
  have correctedWord : corrected.1.2 = (modularSumWord params) left right := by
    apply Fin.ext
    have arithmetic := Nat.FixedWidth.NearPower.correctedLow_eq_mod
      (modulus_add_complement params) sumBound
    simp only [Nat.FixedWidth.NearPower.correctedLow,
      Nat.FixedWidth.NearPower.full_carry_wrap_iff (modulus_add_complement params)] at arithmetic
    by_cases selected : (modulus params) ≤ left.val + right.val
    · rw [ite_eq_left selected] at arithmetic
      change ((complementWordStep params) ((left, lowWord), wrap)).1.2.val = _
      dsimp only [complementWordStep, wrap]
      rw [decide_eq_true selected]
      exact arithmetic
    · rw [ite_eq_right selected] at arithmetic
      change ((complementWordStep params) ((left, lowWord), wrap)).1.2.val = _
      dsimp only [complementWordStep, wrap]
      rw [decide_eq_false selected]
      exact arithmetic
  have afterSparse :
      (sparseComplementStep params) ((complementCarryStep params)
        (MAU.Addition.TTK.overflowOutput ((left, right), false))) = corrected :=
    (congrArg (sparseComplementStep params) afterCarry).trans
      ((sparseComplementStep_eq_wordStep params) ((left, lowWord), wrap))
  refine ((addition_step_readout params) ((left, right), false)).trans ?_
  refine (congrArg MAU.Addition.TTK.comparisonOutput afterSparse).trans ?_
  apply Prod.ext
  · apply Prod.ext
    · exact correctedAddend
    · exact correctedWord
  · change (corrected.2 ^^ decide (corrected.1.2.val < corrected.1.1.val)) = false
    rw [correctedFlag, correctedWord, correctedAddend]
    have cleanup := Nat.FixedWidth.NearPower.add_wrap_xor_cleanup
      (left := left.val) rightBound
    rw [Nat.FixedWidth.NearPower.reduceOnce_eq_mod sumBound] at cleanup
    exact cleanup

/-- Literal instructions realize the same canonical operation on every admitted input label. -/
lemma additionGates_clean_canonical (params : Parameters) (left right : (Word params))
    (leftCanonical : (Canonical params) left) (rightCanonical : (Canonical params) right) :
    stepList (additionGates params) ((left, right), false) =
      ((left, (modularSumWord params) left right), false) := by
  rw [additionGates_step]
  exact (addition_clean_canonical params) left right leftCanonical rightCanonical

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
