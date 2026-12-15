/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Preparation
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Initial.PortProgram
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Input.Preparation
import all QuantumAlg.Util.NumberTheory.SharedEEA.Word.Unloading
import all QuantumAlg.Core.Base.Layout.Qubit.Quantum
import all QuantumAlg.Components.Encoded.BitGates.Word.BasisLoad
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor

/-! # Arithmetic seed load count on the actual allocated complement -/

namespace QuantumAlg.MeasuredUncompute.InPlacePreparation

open MAU.Inversion.SharedEEA NumberTheory.SharedEEA
open scoped BigOperators

private def seedBit (modulus wire : Nat) : Nat :=
  let width := modulus.size
  if wire < width then 0
  else if wire < width + 3 then
    (4 * 2 ^ width + modulus) / 2 ^ (width + 3 - 1 - wire) % 2
  else if 2 * (width + 3) ≤ wire ∧ wire < 2 * (width + 3) + width.size then
    1 / 2 ^ (width.size - 1 - (wire - 2 * (width + 3))) % 2
  else 0

private lemma tail_mask_zero (modulus position : Nat) (tail : position < 3) :
    (InitialPortProgram.mask modulus).getLsbD position = false := by
  rw [InitialPortProgram.mask, WordUnloading.mainMask, BitVec.getLsbD_append]
  by_cases last : position < 1
  · simp only [last, ↓reduceIte, BitVec.getLsbD_zero]
  · rw [ite_eq_right last, BitVec.getLsbD_append]
    have high : position - 1 < 2 := by omega
    simp only [high, ↓reduceIte, BitVec.getLsbD_zero]

private lemma fixed_bit (modulus wire : Nat) :
    fixedBit modulus wire = decide (seedBit modulus wire = 1) := by
  by_cases cleared : wire < modulus.size
  · have within : wire < modulus.size + 3 := by omega
    rw [fixedBit, ite_eq_left within, firstWord_large_bit modulus ⟨wire, cleared⟩]
    simp [seedBit, cleared]
  · by_cases first : wire < modulus.size + 3
    · have tail : modulus.size + 3 - 1 - wire < 3 := by omega
      have position : modulus.size + 3 - 1 - wire < modulus.size + 3 := by omega
      rw [fixedBit, ite_eq_left first, firstWord, BitVec.getMsbD_eq_getLsbD,
        BitVec.getLsbD_xor, tail_mask_zero _ _ tail, InitialPortProgram.initialWord]
      simp only [seedBit, cleared, first, ↓reduceIte, decide_true, Bool.true_and,
        Bool.xor_false, BitVec.getLsbD_ofNat, position, Nat.testBit_eq_decide_div_mod_eq]
    · rw [fixedBit, ite_eq_right first, InputPreparation.fixedBit, ite_eq_right first]
      by_cases length : 2 * (modulus.size + 3) ≤ wire ∧
          wire < 2 * (modulus.size + 3) + modulus.size.size
      · have offset : wire - 2 * (modulus.size + 3) < modulus.size.size := by omega
        have reversed : modulus.size.size - 1 - (wire - 2 * (modulus.size + 3)) <
            modulus.size.size := by omega
        rw [ite_eq_left length, BitVec.getMsbD_eq_getLsbD]
        simp only [seedBit, cleared, length, first, ↓reduceIte, offset, decide_true,
          Bool.true_and, true_and, BitVec.getLsbD_ofNat, reversed, Nat.testBit_eq_decide_div_mod_eq]
      · simp [seedBit, cleared, first, length]

/-- An independent finite sum charges exactly the native X gates of the original fixed load. -/
def seedXCount (modulus : Nat) : Nat :=
  let width := modulus.size
  let capacity := (width + 6) + (4 * width.size + 5)
  ∑ index : Fin capacity,
    let reverse := capacity - 1 - index.val
    let wire := if reverse < width + 6 then reverse else width + reverse
    if seedBit modulus wire = 1 then 1 else 0

private lemma load_bit (modulus : Nat)
    (index : Fin (InputPreparation.auxiliaryWidth modulus.size)) :
    (loadConstant modulus).val.testBit index.val =
      decide (seedBit modulus (InputPreparation.auxiliaryPhysicalIndex modulus.size index.rev) =
        1) := by
  have bit := (InputPreparation.auxiliaryQubitLayout modulus.size).binaryIndexEquiv_bit
    (preparation modulus).value index.rev
  rw [Fin.rev_rev, preparation_bit, fixed_bit] at bit
  exact bit

lemma seedXCount_eq_actual (modulus : Nat) :
    EncodedBit.Word.BasisLoad.xCount (loadConstant modulus) = seedXCount modulus := by
  classical
  rw [EncodedBit.Word.BasisLoad.xCount, ← List.toFinset_card_of_nodup
    (EncodedBit.Word.constantOneIndices_nodup (loadConstant modulus))]
  have members : (EncodedBit.Word.constantOneIndices (loadConstant modulus)).toFinset =
      Finset.univ.filter (fun index => (loadConstant modulus).val.testBit index.val = true) := by
    ext index
    simpa only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and] using
      EncodedBit.Word.mem_constantOneIndices (loadConstant modulus) index
  rw [members, Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold seedXCount
  apply Finset.sum_congr rfl
  intro index _
  have mirror : index.rev.val =
      modulus.size + 6 + (4 * modulus.size.size + 5) - 1 - index.val := by
    have capacity : InputPreparation.auxiliaryWidth modulus.size =
        (modulus.size + 6) + (4 * modulus.size.size + 5) := rfl
    calc
      index.rev.val = InputPreparation.auxiliaryWidth modulus.size - (index.val + 1) :=
        Fin.val_rev index
      _ = (modulus.size + 6) + (4 * modulus.size.size + 5) - (index.val + 1) :=
        congrArg (· - (index.val + 1)) capacity
      _ = _ := by omega
  rw [load_bit, InputPreparation.auxiliaryPhysicalIndex, InputPreparation.prefixWidth, mirror]
  simp

end QuantumAlg.MeasuredUncompute.InPlacePreparation
