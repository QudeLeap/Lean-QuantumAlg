/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Bank
import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Multiplier
import all QuantumAlg.Components.Encoded.BitGates.StateEquality

/-!
# Complete input readouts of the native multiplication bank

The recursive input bank retains the original native registers and every
multiplier and borrowed-work bit. Its physical order is most significant
multiplier first, while the recursive arithmetic scan starts at the outermost,
least significant bit. These lenses identify both orders explicitly.
-/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus.Bank

noncomputable section

open QuantumAlg EncodedBit BinaryLabelEncoding

/-- The original native registers inside the recursively retained input pairs. -/
def nativeInput (n : Nat) : (count : Nat) → Inputs n count → NativeRegisters n
  | 0, state => state
  | count + 1, state => nativeInput n count state.1

/-- An original native-register bit retains its physical position in every input bank. -/
def nativeBit (n : Nat) : (count : Nat) →
    EncodedBit (nativeEncoding n) → EncodedBit (inputEncoding n count)
  | 0, bit => bit
  | count + 1, bit =>
      prodLeftBit (inputEncoding n count) ExternalWord.flags (nativeBit n count bit)

lemma nativeBit_wire (n count : Nat) (bit : EncodedBit (nativeEncoding n)) :
    (nativeBit n count bit).wire.val = bit.wire.val := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

lemma nativeBit_get_seed (n count : Nat) (bit : EncodedBit (nativeEncoding n))
    (state : NativeRegisters n) (saved : Saved count) :
    (nativeBit n count bit).get (inputSeed n count state saved) = bit.get state := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih saved.1

/-- Every native-register lens reads the same complete original native input. -/
lemma nativeBit_get_input (n count : Nat) (bit : EncodedBit (nativeEncoding n))
    (state : Inputs n count) :
    (nativeBit n count bit).get state = bit.get (nativeInput n count state) := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih state.1

lemma nativeInput_seed (n count : Nat) (state : NativeRegisters n) (saved : Saved count) :
    nativeInput n count (inputSeed n count state saved) = state := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih saved.1

/-- The two original arithmetic operands, before adjoining multiplier controls. -/
def operandValue (n : Nat) (side : Fin 2) (state : NativeRegisters n) : Word n :=
  if side = 0 then state.1.2.1.1 else state.1.2.1.2

/-- A numerical operand bit on its actual source or target position. -/
def operandBit (n : Nat) (side : Fin 2) (index : Fin n) : EncodedBit (nativeEncoding n) :=
  prodLeftBit (MAU.ModularAddition.RuntimeModulus.innerEncoding n) .bool
    (prodRightBit (finIdentity n) (MAU.Addition.TTK.overflowEncoding n)
      (MAU.Addition.TTK.withOverflowBit
        (if side = 0 then MAU.Addition.TTK.leftBit n index
          else MAU.Addition.TTK.rightBit n index)))

lemma operandBit_get (n : Nat) (side : Fin 2) (index : Fin n)
    (state : NativeRegisters n) :
    (operandBit n side index).get state = (operandValue n side state).val.testBit index.val := by
  fin_cases side
  · exact MAU.Addition.TTK.ttkLeftBit_get n index state.1.2.1
  · exact MAU.Addition.TTK.ttkRightBit_get n index state.1.2.1

lemma operandBit_wire (n : Nat) (side : Fin 2) (index : Fin n) :
    (operandBit n side index).wire.val = (side.val + 1) * n + (n - 1 - index.val) := by
  fin_cases side
  · change n + (n - 1 - index.val) = (0 + 1) * n + (n - 1 - index.val)
    omega
  · change n + (n + (n - 1 - index.val)) = (1 + 1) * n + (n - 1 - index.val)
    omega

/-- Original multiplier controls are indexed in their arithmetic, least significant order. -/
def controlBit (n : Nat) : (count : Nat) → Fin count → EncodedBit (inputEncoding n count)
  | 0, index => Fin.elim0 index
  | count + 1, index =>
      if zero : index.val = 0 then
        prodRightBit (inputEncoding n count) ExternalWord.flags
          (prodLeftBit .bool .bool boolBit)
      else prodLeftBit (inputEncoding n count) ExternalWord.flags
        (controlBit n count ⟨index.val - 1, by omega⟩)

/-- Each multiplier control retains its own original borrowed-work bit. -/
def workBit (n : Nat) : (count : Nat) → Fin count → EncodedBit (inputEncoding n count)
  | 0, index => Fin.elim0 index
  | count + 1, index =>
      if zero : index.val = 0 then
        prodRightBit (inputEncoding n count) ExternalWord.flags
          (prodRightBit .bool .bool boolBit)
      else prodLeftBit (inputEncoding n count) ExternalWord.flags
        (workBit n count ⟨index.val - 1, by omega⟩)

lemma controlBit_wire (n count : Nat) (index : Fin count) :
    (controlBit n count index).wire.val = 3 * n + 2 + 2 * index.rev.val := by
  induction count with
  | zero => exact Fin.elim0 index
  | succ count ih =>
      by_cases zero : index.val = 0
      · simp only [controlBit, zero, ↓reduceDIte]
        change (inputEncoding n count).width + 0 = _
        rw [input_width, Fin.val_rev, zero]
        omega
      · simp only [controlBit, zero, ↓reduceDIte]
        change (controlBit n count ⟨index.val - 1, by omega⟩).wire.val = _
        rw [ih, Fin.val_rev, Fin.val_rev]
        dsimp only
        have bound := index.isLt
        omega

lemma workBit_wire (n count : Nat) (index : Fin count) :
    (workBit n count index).wire.val = 3 * n + 2 + 2 * index.rev.val + 1 := by
  induction count with
  | zero => exact Fin.elim0 index
  | succ count ih =>
      by_cases zero : index.val = 0
      · simp only [workBit, zero, ↓reduceDIte]
        change (inputEncoding n count).width + 1 = _
        rw [input_width, Fin.val_rev, zero]
        omega
      · simp only [workBit, zero, ↓reduceDIte]
        change (workBit n count ⟨index.val - 1, by omega⟩).wire.val = _
        rw [ih, Fin.val_rev, Fin.val_rev]
        dsimp only
        have bound := index.isLt
        omega

lemma controlBit_get_seed (n count : Nat) (state : NativeRegisters n)
    (saved : Saved count) (index : Fin count) :
    (controlBit n count index).get (inputSeed n count state saved) =
      savedBit count saved index := by
  induction count with
  | zero => exact Fin.elim0 index
  | succ count ih =>
      by_cases zero : index.val = 0
      · simp only [controlBit, savedBit, zero, ↓reduceDIte]
        rfl
      · simp only [controlBit, savedBit, zero, ↓reduceDIte]
        exact ih saved.1 ⟨index.val - 1, by omega⟩

/-- The control at each physical bank position reads the original multiplier word. -/
lemma controlBit_get_word (n count : Nat) (state : NativeRegisters n)
    (value : Nat) (work : Nat → Bool) (index : Fin count) :
    (controlBit n count index).get
        (inputSeed n count state (savedForWord count value work)) =
      value.testBit index.val := by
  rw [controlBit_get_seed, savedForWord_bit]

/-- The adjacent work positions retain the supplied original work, including nonzero bits. -/
lemma workBit_get_word (n count : Nat) (state : NativeRegisters n)
    (value : Nat) (work : Nat → Bool) (index : Fin count) :
    (workBit n count index).get
        (inputSeed n count state (savedForWord count value work)) =
      work index.val := by
  induction count generalizing value work with
  | zero => exact Fin.elim0 index
  | succ count ih =>
      by_cases zero : index.val = 0
      · simp only [workBit, zero, ↓reduceDIte, inputSeed, savedForWord]
        rfl
      · simp only [workBit, zero, ↓reduceDIte, inputSeed, savedForWord]
        change (workBit n count ⟨index.val - 1, by omega⟩).get
          (inputSeed n count state
            (savedForWord count (value / 2) (fun offset => work (offset + 1)))) = _
        rw [ih]
        congr 1
        change index.val - 1 + 1 = index.val
        omega

/-- The native registers and both bits of every saved pair determine the entire input bank. -/
lemma input_eq_of_reads (n count : Nat)
    (nativeOnto : Function.Surjective (nativeEncoding n).encode)
    (first second : Inputs n count)
    (native : ∀ bit : EncodedBit (nativeEncoding n),
      (nativeBit n count bit).get first = (nativeBit n count bit).get second)
    (controls : ∀ index : Fin count,
      (controlBit n count index).get first = (controlBit n count index).get second)
    (work : ∀ index : Fin count,
      (workBit n count index).get first = (workBit n count index).get second) :
    first = second := by
  induction count with
  | zero => exact state_eq_of_get_eq nativeOnto first second native
  | succ count ih =>
      apply Prod.ext
      · apply ih first.1 second.1
        · exact fun bit => native bit
        · intro index
          simpa only [controlBit, Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero,
            and_false, ↓reduceDIte, Nat.add_sub_cancel, prodLeftBit, Fin.eta]
            using controls index.succ
        · intro index
          simpa only [workBit, Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero,
            and_false, ↓reduceDIte, Nat.add_sub_cancel, prodLeftBit, Fin.eta]
            using work index.succ
      · exact Prod.ext (controls ⟨0, Nat.succ_pos count⟩) (work ⟨0, Nat.succ_pos count⟩)

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus.Bank
