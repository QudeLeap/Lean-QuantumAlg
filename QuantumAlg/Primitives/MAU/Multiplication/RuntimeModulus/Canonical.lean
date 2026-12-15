/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Program

/-!
# Complete clean-history labels and changed-target native cleanup

The canonical label retains every actual quantum multiplier and dirty-work
bit. Saving the source is proved for every canonical accumulator, so the
inverse can restore the source after a recursive call changes that target.
-/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.ModularAddition.RuntimeModulus (body arithmeticBody sumWord)

def Saved : Nat → Type
  | 0 => Unit
  | count + 1 => Saved count × (Bool × Bool)

def zeroWord (n : Nat) : Word n := ⟨0, Nat.two_pow_pos n⟩

/-- The label constructor describes supplied zero history, not circuit code generation. -/
def pack (n : Nat) : (count : Nat) → NativeRegisters n → Saved count → Registers n count
  | 0, state, _ => state
  | count + 1, state, saved => (pack n count state saved.1, (zeroWord n, saved.2))

def seed (n count : Nat) (p a b : Word n) (borrowed : Bool) (saved : Saved count) :
    Registers n count :=
  pack n count ((p, ((a, b), false)), borrowed) saved

lemma seed_succ (n count : Nat) (p a b : Word n) (borrowed : Bool)
    (saved : Saved (count + 1)) :
    seed n (count + 1) p a b borrowed saved =
      (seed n count p a b borrowed saved.1, (zeroWord n, saved.2)) := rfl

lemma root_pack (n count : Nat) (state : NativeRegisters n) (saved : Saved count) :
    root n count (pack n count state saved) = state := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih saved.1

lemma modifyRoot_pack (n count : Nat) (action : NativeRegisters n → NativeRegisters n)
    (state : NativeRegisters n) (saved : Saved count) :
    modifyRoot n count action (pack n count state saved) = pack n count (action state) saved := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change (modifyRoot n count action (pack n count state saved.1), _) = _
      rw [ih]
      rfl

lemma replaceTarget_seed (n count : Nat) (p a b value : Word n) (borrowed : Bool)
    (saved : Saved count) :
    replaceTarget n count (seed n count p a b borrowed saved) value =
      seed n count p a value borrowed saved :=
  modifyRoot_pack n count _ _ saved

lemma add_seed (n count : Nat) (p a b : Word n) (borrowed : Bool) (saved : Saved count)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    stepList (addGates n count) (seed n count p a b borrowed saved) =
      seed n count p a (sumWord p a b (by omega)) borrowed saved := by
  rw [addGates_step, seed, modifyRoot_pack]
  rw [← QuantumAlg.MAU.ModularAddition.RuntimeModulus.body_step,
    QuantumAlg.MAU.ModularAddition.RuntimeModulus.body_canonical_label
      n p a b borrowed ha hb padded]
  rfl

lemma swapSourceTarget_seed (n count : Nat) (p a b : Word n) (borrowed : Bool)
    (saved : Saved count) :
    stepList (swapSourceTarget n count) (seed n count p a b borrowed saved) =
      seed n count p b a borrowed saved := by
  rw [swapSourceTarget_step, seed, modifyRoot_pack]
  rfl

lemma swapHistory_seed (n count : Nat) (p a b history : Word n) (borrowed : Bool)
    (saved : Saved count) (flags : Bool × Bool) :
    stepList (swapHistory n count) (seed n count p a b borrowed saved, (history, flags)) =
      (seed n count p a history borrowed saved, (b, flags)) := by
  erw [swapHistory_step, replaceTarget_seed]
  change (_, ((root n count (pack n count _ saved)).1.2.1.2, flags)) = _
  rw [root_pack]

lemma sumWord_zero (n : Nat) (p a : Word n) (positive : 0 < p.val) (ha : a.val < p.val) :
    sumWord p a (zeroWord n) positive = a := by
  apply Fin.ext
  change (a.val + 0) % p.val = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt ha]

lemma sumWord_canonical (n : Nat) (p a b : Word n) (positive : 0 < p.val) :
    (sumWord p a b positive).val < p.val := Nat.mod_lt _ positive

lemma add_seed_suffix (n count : Nat) (p a b history : Word n) (borrowed : Bool)
    (saved : Saved count) (flags : Bool × Bool)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    stepList (addGates n (count + 1))
        (seed n count p a b borrowed saved, (history, flags)) =
      (seed n count p a (sumWord p a b (by omega)) borrowed saved, (history, flags)) := by
  erw [addGates_step]
  change (modifyRoot n count (arithmeticBody n) (seed n count p a b borrowed saved), _) = _
  rw [seed, modifyRoot_pack, ← QuantumAlg.MAU.ModularAddition.RuntimeModulus.body_step,
    QuantumAlg.MAU.ModularAddition.RuntimeModulus.body_canonical_label
      n p a b borrowed ha hb padded]
  rfl

lemma swapSourceTarget_seed_suffix (n count : Nat) (p a b history : Word n) (borrowed : Bool)
    (saved : Saved count) (flags : Bool × Bool) :
    stepList (swapSourceTarget n (count + 1))
        (seed n count p a b borrowed saved, (history, flags)) =
      (seed n count p b a borrowed saved, (history, flags)) := by
  erw [swapSourceTarget_step]
  change (modifyRoot n count _ (seed n count p a b borrowed saved), _) = _
  rw [seed, modifyRoot_pack]
  rfl

/-- The source is doubled out of place while every original accumulator is retained. -/
lemma prepare_canonical (n count : Nat) (p a b : Word n) (borrowed : Bool)
    (saved : Saved count) (flags : Bool × Bool)
    (ha : a.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    stepList (prepareGates n count)
        (seed n count p a b borrowed saved, (zeroWord n, flags)) =
      (seed n count p (sumWord p a a (by omega)) b borrowed saved, (a, flags)) := by
  have positive : 0 < p.val := by omega
  have hz : (zeroWord n).val < p.val := positive
  unfold prepareGates
  erw [stepList_append, stepList_append, stepList_append, stepList_append]
  erw [swapHistory_seed,
    add_seed_suffix n count p a (zeroWord n) b borrowed saved flags ha hz padded,
    sumWord_zero n p a positive ha,
    add_seed_suffix n count p a a b borrowed saved flags ha ha padded,
    swapSourceTarget_seed_suffix, swapHistory_seed]

/-- Cleanup retains any fresh changed target while restoring the source and zero history. -/
lemma cleanup_changed_target (n count : Nat) (p a changed : Word n) (borrowed : Bool)
    (saved : Saved count) (flags : Bool × Bool)
    (ha : a.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    stepList (prepareGates n count).reverse
        (seed n count p (sumWord p a a (by omega)) changed borrowed saved, (a, flags)) =
      (seed n count p a changed borrowed saved, (zeroWord n, flags)) := by
  rw [← prepare_canonical n count p a changed borrowed saved flags ha padded]
  exact prepare_reverse_restores n count _

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus
