/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants.Negative

/-!
# Actual common-cell low bits of the original negative native constants

The real cell retains its UInt L type. Each native W-bit index is embedded
into Fin L before reversal. The comparator's extra numeric bit W is literal
zero, including W=L, where no source reference at position W exists.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Constants.LowBits

noncomputable section

open Execution ClassicalRoutines.CounterDispatch

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- The two genuine negative representatives have identical bits below the native width. -/
lemma negative_bit {small large value : Nat} (within : small ≤ large)
    (positive : 0 < value) (fits : value < 2 ^ small) (index : Fin small) :
    (2 ^ large - value).testBit index.val = (2 ^ small - value).testBit index.val := by
  have successor : value = value - 1 + 1 := by omega
  have smallBound : value - 1 < 2 ^ small := by omega
  have largeBound : value - 1 < 2 ^ large :=
    smallBound.trans_le (Nat.pow_le_pow_right (by decide) within)
  conv_lhs => rw [successor]
  conv_rhs => rw [successor]
  rw [Nat.testBit_two_pow_sub_succ largeBound, Nat.testBit_two_pow_sub_succ smallBound]
  simp only [index.isLt, lt_of_lt_of_le index.isLt within, decide_true, Bool.true_and]

/-- The low W-bit numerical value is exactly the original W-bit negative representative. -/
lemma negative_mod {small large value : Nat} (within : small ≤ large)
    (positive : 0 < value) (fits : value < 2 ^ small) :
    (2 ^ large - value) % 2 ^ small = 2 ^ small - value := by
  apply Nat.eq_of_testBit_eq
  intro index
  rw [Nat.testBit_mod_two_pow]
  by_cases below : index < small
  · simp only [below, decide_true, Bool.true_and]
    exact negative_bit within positive fits ⟨index, below⟩
  · have rightZero : (2 ^ small - value).testBit index = false :=
      Nat.testBit_lt_two_pow (by
        have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : small ≤ index)
        omega)
    simp only [below, decide_false, Bool.false_and, rightZero]

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {small large : Nat}

/-- A real low-bit structural selector retains the original actual UInt L reference. -/
def input (within : small ≤ large) (source : CInputRef ctx (.unsignedWord large))
    (index : Fin small) : CInputRef ctx .bit :=
  .wordBitGet source (⟨index.val, lt_of_lt_of_le index.isLt within⟩ : Fin large).rev

/-- The genuine structural low-bit selector reads its original full-width word in any model. -/
lemma input_read (within : small ≤ large) (source : CInputRef ctx (.unsignedWord large))
    (store : Store ctx) (index : Fin small) :
    (store.read (input within source index)).toBool =
      (store.read source).toNat.testBit index.val := by
  change ((store.read source).wordBitGet
    (⟨index.val, lt_of_lt_of_le index.isLt within⟩ : Fin large).rev).toBool = _
  cases actual : store.read source with
  | unsignedWord value =>
      change value.val.testBit
        (large - 1 - (⟨index.val, lt_of_lt_of_le index.isLt within⟩ : Fin large).rev.val) =
          value.val.testBit index.val
      congr 1
      simp only [Fin.val_rev]
      have bound := index.isLt
      omega

/-- Original stored-source reads produce the exact smaller negative bits, without a UInt W cast. -/
lemma input_negative (within : small ≤ large) (source : CInputRef ctx (.unsignedWord large))
    (store : Store ctx) (value : Nat) (positive : 0 < value) (fits : value < 2 ^ small)
    (actual : (store.read source).toNat = 2 ^ large - value) (index : Fin small) :
    (store.read (input within source index)).toBool =
      (2 ^ small - value).testBit index.val := by
  rw [input_read, actual]
  exact negative_bit within positive fits index

/-- The original extended comparison uses a real zero high bit, rather than sign extension. -/
lemma comparison_high (width value : Nat) :
    (((0#1) ++ BitVec.ofNat width value) : BitVec (1 + width)).getLsbD width = false := by
  rw [BitVec.getLsbD_append]
  simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, BitVec.getLsbD_zero]

private lemma increment_fits {width value : Nat} (fits : value < 2 ^ width) :
    value + 1 < 2 ^ (width + 3) := by
  have positive := Nat.two_pow_pos width
  rw [Nat.pow_add]
  norm_num
  omega

variable {model : ExecutionModel} [BitWord.Selected model] {caller : RuntimeCtx model.kind}
  {capacity : Nat}

/-- Four paid preparation operations and the true two-op mutation supply the low p+1 negative
bits at the actual following Store. Original p fits m through the paid width-selection proof. -/
lemma prepared_plus (width : Nat) (within : width ≤ capacity) (refs : Refs caller capacity)
    (separate : Separate refs) (store : Store caller)
    (sourceFits : (store.read refs.input).toNat < 2 ^ width) (index : Fin (width + 3))
    (allowAllocation : Bool := true) :
    ((Negative.negateStep (model := model) refs.plus
      (prepareStep (model := model) refs store allowAllocation).1 allowAllocation).1.read
        (input (Nat.add_le_add_right within 3) (readWord refs.plus) index)).toBool =
      (2 ^ (width + 3) - ((store.read refs.input).toNat + 1)).testBit index.val :=
  input_negative (Nat.add_le_add_right within 3) (readWord refs.plus) _ _
    (by omega) (increment_fits sourceFits)
    (Negative.negate_prepared_plus refs separate store allowAllocation) index

/-- The independently paid half-cell mutation likewise supplies floor(p/2)+1 low negative bits. -/
lemma prepared_half (width : Nat) (within : width ≤ capacity) (refs : Refs caller capacity)
    (separate : Separate refs) (store : Store caller)
    (sourceFits : (store.read refs.input).toNat < 2 ^ width) (index : Fin (width + 3))
    (allowAllocation : Bool := true) :
    ((Negative.negateStep (model := model) refs.half
      (prepareStep (model := model) refs store allowAllocation).1 allowAllocation).1.read
        (input (Nat.add_le_add_right within 3) (readWord refs.half) index)).toBool =
      (2 ^ (width + 3) - ((store.read refs.input).toNat / 2 + 1)).testBit index.val :=
  input_negative (Nat.add_le_add_right within 3) (readWord refs.half) _ _
    (by omega) (increment_fits (lt_of_le_of_lt (Nat.div_le_self _ _) sourceFits))
    (Negative.negate_prepared_half refs separate store allowAllocation) index

end

end Inversion.Runtime.Constants.LowBits

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
