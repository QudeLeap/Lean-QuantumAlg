/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Rotation.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Correction.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Domain

/-! # Canonical intermediate after the actual parameterized rotation/even correction -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

def intermediateWord (params : Parameters) (target : Word params)
    (canonical : Canonical params target) : Word params :=
  ⟨Nat.FixedWidth.NearPower.doubleIntermediate (modulus params) (capacity params) target.val,
    Nat.FixedWidth.NearPower.doubleIntermediate_lt_capacity
      (modulus_add_complement params) canonical⟩

private lemma product_coordinates_eq {First Second Third : Type}
    {first second : (First × Second) × Third}
    (source : first.1.1 = second.1.1) (target : first.1.2 = second.1.2)
    (flag : first.2 = second.2) : first = second :=
  Prod.ext (Prod.ext source target) flag

private lemma conditional_word_eq {Source : Type} {bound : Nat} (positive : 0 < bound)
    (state : (Source × Fin bound) × Bool) (source : Source) (target : Fin bound)
    (selected : Bool) (amount : Nat) (sourceSame : state.1.1 = source)
    (flagSame : state.2 = false)
    (numeric : (state.1.2.val + if selected then amount else 0) % bound = target.val) :
    (if selected then
      ((state.1.1, (⟨(state.1.2.val + amount) % bound, Nat.mod_lt _ positive⟩ : Fin bound)),
        state.2) else state) = ((source, target), false) := by
  cases selected with
  | true =>
      simp only [↓reduceIte] at numeric ⊢
      exact product_coordinates_eq sourceSame (Fin.ext numeric) flagSame
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at numeric ⊢
      have targetSame : state.1.2 = target :=
        Fin.ext ((Nat.mod_eq_of_lt state.1.2.isLt).symm.trans numeric)
      exact product_coordinates_eq sourceSame targetSame flagSame

private lemma conditional_numeric {capacity original current amount result : Nat}
    (selected : Bool) (value : current = Nat.FixedWidth.NearPower.rotatedWord capacity original)
    (control : selected = decide (capacity ≤ 2 * original))
    (arithmetic : (Nat.FixedWidth.NearPower.rotatedWord capacity original +
      (if capacity ≤ 2 * original then amount else 0)) % capacity = result) :
    (current + if selected then amount else 0) % capacity = result := by
  rw [value, control]
  simpa only [decide_eq_true_eq] using arithmetic

section

attribute [local irreducible] GateSpec.stepList

private lemma evenFamily_of_readouts (params : Parameters) (odd : complement params % 2 = 1)
    (state : Registers params) (source target : Word params) (canonical : Canonical params target)
    (sourceSame : state.1.1 = source) (flagSame : state.2 = false)
    (value : state.1.2.val = Nat.FixedWidth.NearPower.rotatedWord (capacity params) target.val)
    (control : (targetLow params).get state = decide (capacity params ≤ 2 * target.val)) :
    evenFamilyStep params odd state =
      ((source, intermediateWord params target canonical), false) := by
  have actual := evenFamilyStep_eq_wordStep params odd state
  have arithmetic := Nat.FixedWidth.NearPower.rotatedWord_even_correction_mod
    params.complementPositive (modulus_add_complement params) canonical
  have numeric := conditional_numeric ((targetLow params).get state) value control arithmetic
  exact actual.trans (conditional_word_eq (Nat.two_pow_pos (width params)) state source
    (intermediateWord params target canonical) ((targetLow params).get state)
    (complement params - 1) sourceSame flagSame numeric)

/-- No source initialization or canonical-source condition is needed for modular doubling. -/
lemma rotation_evenFamily_clean (params : Parameters) (odd : complement params % 2 = 1)
    (source target : Word params) (canonical : Canonical params target) :
    evenFamilyStep params odd (stepList (rotationGates params) ((source, target), false)) =
      ((source, intermediateWord params target canonical), false) := by
  let original : Registers params := ((source, target), false)
  have rotation := rotationGates_step params original
  have sourceRetained : (stepList (rotationGates params) original).1.1 = source :=
    congrArg (fun state : Registers params => state.1.1) rotation
  have flagRetained : (stepList (rotationGates params) original).2 = false :=
    congrArg (fun state : Registers params => state.2) rotation
  exact evenFamily_of_readouts params odd (stepList (rotationGates params) original)
    source target canonical sourceRetained flagRetained
    (rotation_target_value params original) (rotation_target_control params original)

end

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
