/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Input.Preparation
import all QuantumAlg.Core.Base.Layout.Qubit.Quantum
import all QuantumAlg.Components.Encoded.BitGates.Word.BasisLoad
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor

/-! # Exact fixed seed loading in the original shared EEA frame -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.InputPreparation

open scoped BigOperators

/-- A numeric budget for precisely the original fixed auxiliary X load. -/
macro "sharedEEASeedCount% " modulus:term:max : term =>
  `(let modulus : Nat := $modulus
    let width := modulus.size
    let capacity := (width + 6) + (4 * width.size + 5)
    ∑ index : Fin capacity,
      let reverse := capacity - 1 - index.val
      let wire := if reverse < width + 6 then reverse else width + reverse
      let bit :=
        if wire < width + 3 then
          (4 * 2 ^ width + modulus) / 2 ^ (width + 3 - 1 - wire) % 2
        else if 2 * (width + 3) ≤ wire ∧ wire < 2 * (width + 3) + width.size then
          1 / 2 ^ (width.size - 1 - (wire - 2 * (width + 3))) % 2
        else 0
      if bit = 1 then 1 else 0)

private def seedBit (modulus wire : Nat) : Nat :=
  let width := modulus.size
  if wire < width + 3 then
    (4 * 2 ^ width + modulus) / 2 ^ (width + 3 - 1 - wire) % 2
  else if 2 * (width + 3) ≤ wire ∧ wire < 2 * (width + 3) + width.size then
    1 / 2 ^ (width.size - 1 - (wire - 2 * (width + 3))) % 2
  else 0

private lemma fixed_bit (modulus wire : Nat) :
    fixedBit modulus wire = decide (seedBit modulus wire = 1) := by
  by_cases first : wire < modulus.size + 3
  · have position : modulus.size + 3 - 1 - wire < modulus.size + 3 := by omega
    rw [fixedBit, ite_eq_left first, BitVec.getMsbD_eq_getLsbD]
    simp only [seedBit, first, ↓reduceIte, BitVec.getLsbD_ofNat, position, decide_true,
      Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  · rw [fixedBit, ite_eq_right first]
    by_cases length : 2 * (modulus.size + 3) ≤ wire ∧
        wire < 2 * (modulus.size + 3) + modulus.size.size
    · have offset : wire - 2 * (modulus.size + 3) < modulus.size.size := by omega
      have reversed : modulus.size.size - 1 - (wire - 2 * (modulus.size + 3)) <
          modulus.size.size := by omega
      rw [ite_eq_left length, BitVec.getMsbD_eq_getLsbD]
      simp only [seedBit, first, length, ↓reduceIte, BitVec.getLsbD_ofNat, offset, reversed,
        decide_true, Bool.true_and, true_and, Nat.testBit_eq_decide_div_mod_eq]
    · simp [seedBit, first, length]

private lemma load_bit (modulus : Nat) (index : Fin (auxiliaryWidth modulus.size)) :
    (loadConstant modulus).val.testBit index.val =
      decide (seedBit modulus (auxiliaryPhysicalIndex modulus.size index.rev) = 1) := by
  have bit := (auxiliaryQubitLayout modulus.size).binaryIndexEquiv_bit
    (preparation modulus).value index.rev
  rw [Fin.rev_rev, preparation_bit, fixed_bit] at bit
  exact bit

/-- The finite sum expands to the number of gates of the original fixed load. -/
lemma literal_seed_count (modulus : Nat) :
    EncodedBit.Word.BasisLoad.xCount (loadConstant modulus) = sharedEEASeedCount% modulus := by
  classical
  rw [EncodedBit.Word.BasisLoad.xCount, ← List.toFinset_card_of_nodup
    (EncodedBit.Word.constantOneIndices_nodup (loadConstant modulus))]
  have members : (EncodedBit.Word.constantOneIndices (loadConstant modulus)).toFinset =
      Finset.univ.filter (fun index => (loadConstant modulus).val.testBit index.val = true) := by
    ext index
    simpa only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and] using
      EncodedBit.Word.mem_constantOneIndices (loadConstant modulus) index
  rw [members, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro index _
  have capacity : auxiliaryWidth modulus.size = (modulus.size + 6) + (4 * modulus.size.size + 5) :=
    rfl
  have mirror : index.rev.val = modulus.size + 6 + (4 * modulus.size.size + 5) - 1 - index.val := by
    calc
      index.rev.val = auxiliaryWidth modulus.size - (index.val + 1) := Fin.val_rev index
      _ = (modulus.size + 6) + (4 * modulus.size.size + 5) - (index.val + 1) :=
        congrArg (· - (index.val + 1)) capacity
      _ = _ := by omega
  rw [load_bit, auxiliaryPhysicalIndex, prefixWidth, mirror]
  simp [seedBit]

end QuantumAlg.MAU.Inversion.SharedEEA.InputPreparation
