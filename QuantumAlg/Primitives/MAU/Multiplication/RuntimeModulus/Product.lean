/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Canonical
import all QuantumAlg.Util.Nat.FixedWidth.Modular.ShiftAdd

/-!
# Complete quantum-register modular product and all history restoration

The actual low-to-high native scan adds multiplier times source to any
canonical initial accumulator. Source, modulus, multiplier bits, reduction
flag, arbitrary borrowed bits and all zero history words are restored.
-/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.ModularAddition.RuntimeModulus (sumWord)

def savedValue : (count : Nat) → Saved count → Nat
  | 0, _ => 0
  | count + 1, saved => saved.2.1.toNat + 2 * savedValue count saved.1

/-- The modular specification is a mathematical readout, never a circuit constructor argument. -/
def productWord {n : Nat} (p a b : Word n) (positive : 0 < p.val) (multiplier : Nat) : Word n :=
  ⟨(b.val + multiplier * a.val) % p.val, (Nat.mod_lt _ positive).trans p.isLt⟩

def selectedWord {n : Nat} (p a b : Word n) (positive : 0 < p.val) (selected : Bool) : Word n :=
  if selected then sumWord p a b positive else b

lemma selectedWord_canonical (n : Nat) (p a b : Word n) (positive : 0 < p.val)
    (hb : b.val < p.val) (selected : Bool) :
    (selectedWord p a b positive selected).val < p.val := by
  cases selected
  · exact hb
  · exact sumWord_canonical n p a b positive

lemma productWord_zero (n : Nat) (p a b : Word n) (positive : 0 < p.val)
    (hb : b.val < p.val) : productWord p a b positive 0 = b := by
  apply Fin.ext
  change (b.val + 0 * a.val) % p.val = b.val
  rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hb]

lemma productWord_step (n : Nat) (p a b : Word n) (positive : 0 < p.val)
    (bit : Bool) (higher : Nat) :
    productWord p (sumWord p a a positive) (selectedWord p a b positive bit) positive higher =
      productWord p a b positive (bit.toNat + 2 * higher) := by
  apply Fin.ext
  cases bit with
  | false =>
      exact QuantumAlg.Nat.FixedWidth.ModularShiftAdd.selected_double_step
        p.val a.val b.val higher false
  | true =>
      exact QuantumAlg.Nat.FixedWidth.ModularShiftAdd.selected_double_step
        p.val a.val b.val higher true

lemma selected_seed (n count : Nat) (p a b : Word n) (borrowed : Bool)
    (saved : Saved (count + 1)) (ha : a.val < p.val) (hb : b.val < p.val)
    (padded : 2 * p.val ≤ 2 ^ n) :
    stepList (selectedGates n count) (seed n (count + 1) p a b borrowed saved) =
      seed n (count + 1) p a (selectedWord p a b (by omega) saved.2.1) borrowed saved := by
  rcases saved with ⟨rest, selected, work⟩
  erw [seed_succ, selectedGates_step]
  cases selected
  · rfl
  · rw [seed, modifyRoot_pack, ← QuantumAlg.MAU.ModularAddition.RuntimeModulus.body_step,
      QuantumAlg.MAU.ModularAddition.RuntimeModulus.body_canonical_label
        n p a b borrowed ha hb padded]
    rfl

/-- The actual quantum-data program returns the product while restoring its complete history. -/
lemma canonical_product (n count : Nat) (p a b : Word n) (borrowed : Bool)
    (saved : Saved count) (ha : a.val < p.val) (hb : b.val < p.val)
    (padded : 2 * p.val ≤ 2 ^ n) :
    step n count (seed n count p a b borrowed saved) =
      seed n count p a (productWord p a b (by omega) (savedValue count saved)) borrowed saved := by
  have positive : 0 < p.val := by omega
  induction count generalizing a b with
  | zero =>
      rw [zero_step]
      change seed n 0 p a b borrowed saved =
        seed n 0 p a (productWord p a b positive 0) borrowed saved
      rw [productWord_zero n p a b positive hb]
  | succ count ih =>
      rcases saved with ⟨rest, flags⟩
      cases count with
      | zero =>
          rw [step, gates_one]
          change stepList (selectedGates n 0) (seed n 1 p a b borrowed (rest, flags)) = _
          rw [selected_seed n 0 p a b borrowed (rest, flags) ha hb padded]
          have canonical := selectedWord_canonical n p a b positive hb flags.1
          have word := productWord_step n p a b positive flags.1 0
          rw [productWord_zero n p (sumWord p a a positive)
            (selectedWord p a b positive flags.1) positive canonical] at word
          rw [word]
          rfl
      | succ count =>
          let selected := selectedWord p a b positive flags.1
          let doubled := sumWord p a a positive
          let result := productWord p doubled selected positive (savedValue (count + 1) rest)
          let start := seed n (count + 2) p a b borrowed (rest, flags)
          let added := seed n (count + 2) p a selected borrowed (rest, flags)
          let prepared : Registers n (count + 2) :=
            (seed n (count + 1) p doubled selected borrowed rest, (a, flags))
          let completed : Registers n (count + 2) :=
            (seed n (count + 1) p doubled result borrowed rest, (a, flags))
          let output := seed n (count + 2) p a result borrowed (rest, flags)
          have first : stepList (selectedGates n (count + 1)) start = added :=
            selected_seed n (count + 1) p a b borrowed (rest, flags) ha hb padded
          have prepare : stepList (prepareGates n (count + 1)) added = prepared :=
            prepare_canonical n (count + 1) p a selected borrowed rest flags ha padded
          have selectedCanonical := selectedWord_canonical n p a b positive hb flags.1
          have doubleCanonical := sumWord_canonical n p a a positive
          have recursive := ih doubled selected rest doubleCanonical selectedCanonical
          have middle : stepList (liftGates n (count + 1) (gates n (count + 1)))
              prepared = completed :=
            (liftGates_step n (count + 1) (gates n (count + 1)) prepared).trans
              (congrArg (fun state => (state, (a, flags))) recursive)
          have cleanup : stepList (prepareGates n (count + 1)).reverse completed = output :=
            cleanup_changed_target n (count + 1) p a result borrowed rest flags ha padded
          have word : result = productWord p a b positive
              (savedValue (count + 2) (rest, flags)) :=
            productWord_step n p a b positive flags.1 (savedValue (count + 1) rest)
          calc
            step n (count + 2) start =
                stepList (prepareGates n (count + 1)).reverse
                  (stepList (liftGates n (count + 1) (gates n (count + 1)))
                    (stepList (prepareGates n (count + 1))
                      (stepList (selectedGates n (count + 1)) start))) :=
              more_step n count start
            _ = stepList (prepareGates n (count + 1)).reverse
                (stepList (liftGates n (count + 1) (gates n (count + 1)))
                  (stepList (prepareGates n (count + 1)) added)) :=
              congrArg (fun state => stepList (prepareGates n (count + 1)).reverse
                (stepList (liftGates n (count + 1) (gates n (count + 1)))
                  (stepList (prepareGates n (count + 1)) state))) first
            _ = stepList (prepareGates n (count + 1)).reverse
                (stepList (liftGates n (count + 1) (gates n (count + 1))) prepared) :=
              congrArg (fun state => stepList (prepareGates n (count + 1)).reverse
                (stepList (liftGates n (count + 1) (gates n (count + 1))) state)) prepare
            _ = stepList (prepareGates n (count + 1)).reverse completed :=
              congrArg (stepList (prepareGates n (count + 1)).reverse) middle
            _ = output := cleanup
            _ = _ := congrArg
              (fun value => seed n (count + 2) p a value borrowed (rest, flags)) word

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus
