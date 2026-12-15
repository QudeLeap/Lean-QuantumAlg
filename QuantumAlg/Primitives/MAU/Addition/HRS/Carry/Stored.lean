/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.HRS.Carry
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources

/-! # Width-parametric paid HRS carry with original ordered native words and all-arm bounds -/

namespace QuantumAlg.MAU.Addition.HRS.Carry.Stored

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec

local instance {A : Type} : DecidableEq A := Classical.decEq A

open QuantumAlg.EncodedBit.StoredNative

variable {ctx : RuntimeCtx .quantum}

/-- The recursive syntax depends only on width, physical ports and fixed structural bit indices. -/
def prefixChunks (width : Nat) :
    (index : Nat) → index + 2 ≤ width → List (Chunk (carryEncoding width) width)
  | 0, h =>
      let low := carryInputBit width ⟨0, by omega⟩
      let high := carryPrefixInput width 0 h
      let output := carryPrefixWork width 0 h
      [⟨some ⟨1, by omega⟩,
        [.cnot high output (input_ne_work width _ _), .x high]⟩,
       ⟨some ⟨0, by omega⟩,
        [.toffoli low high output
          (input_ne_input width _ _ (by intro eq; have := congrArg Fin.val eq; simp at this))
          (input_ne_work width _ _) (input_ne_work width _ _)]⟩,
       ⟨some ⟨1, by omega⟩, [.x high]⟩]
  | index + 1, h =>
      let input := carryPrefixInput width (index + 1) h
      let previous := carryPrefixWork width index (by omega)
      let output := carryPrefixWork width (index + 1) h
      let toffoli := GateSpec.toffoli input previous output
        (input_ne_work width _ _) (input_ne_work width _ _)
        (work_ne_work width _ _ (by
          intro eq
          have values := congrArg Fin.val eq
          change index = index + 1 at values
          omega))
      [⟨some ⟨index + 2, by omega⟩,
        [.cnot input output (input_ne_work width _ _), .x input]⟩,
       ⟨none, [toffoli]⟩] ++ prefixChunks width index (by omega) ++
        [⟨none, [toffoli]⟩, ⟨some ⟨index + 2, by omega⟩, [.x input]⟩]

/-- The cleanup reverses only the lower prefix, exactly as the original carry. -/
def lowerChunks (width : Nat) :
    (index : Nat) → index + 2 ≤ width → List (Chunk (carryEncoding width) width)
  | 0, _ => []
  | index + 1, _ => prefixChunks width index (by omega)

/-- Complete literal carry syntax, including the zero- and one-bit cases. -/
def carryChunks : (width : Nat) → List (Chunk (carryEncoding width) width)
  | 0 => []
  | 1 => [⟨some 0, [.cnot (carryInputBit 1 0) (carryOutputBit 1)
      (input_ne_work 1 _ _)]⟩]
  | width + 2 => prefixChunks (width + 2) width (by omega) ++
      reverseChunks (lowerChunks (width + 2) width (by omega))

/-- The source consistency relation appears only in mathematics, never in circuit construction. -/
lemma prefix_word (width index : Nat) (bound : index + 2 ≤ width)
    (inputs : Fin width → CInputRef ctx .bit) (store : Store ctx)
    (constant : Fin (2 ^ width))
    (consistent : ∀ bit, (store.read (inputs bit)).toBool = constant.val.testBit bit.val) :
    word inputs (prefixChunks width index bound) store =
      carryPrefix width constant index bound := by
  induction index with
  | zero =>
      simp [prefixChunks, word, selected, carryPrefix, baseCarryGates, consistent]
  | succ index ih =>
      dsimp only [prefixChunks, carryPrefixInput, carryPrefixWork]
      rw [word_append, word_append, ih]
      simp [word, selected, carryPrefix, carryPrefixInput, carryPrefixWork,
        propagateCarryGates, consistent, List.append_assoc]

/-- The width-only actual schedule selects the original complete HRS carry gate list literally. -/
lemma carry_word (width : Nat) (inputs : Fin width → CInputRef ctx .bit)
    (store : Store ctx) (constant : Fin (2 ^ width))
    (consistent : ∀ bit, (store.read (inputs bit)).toBool = constant.val.testBit bit.val) :
    word inputs (carryChunks width) store = carryGates width constant := by
  cases width with
  | zero => rfl
  | succ width =>
      cases width with
      | zero => simp [carryChunks, word, selected, carryGates, consistent]
      | succ width =>
          rw [carryChunks, word_append, word_reverse, prefix_word _ _ _ _ _ _ consistent]
          cases width with
          | zero => rfl
          | succ width =>
              rw [lowerChunks, prefix_word _ _ _ _ _ _ consistent]
              rfl

/-- Static recursion contains its lower prefix once and only four additional native slots. -/
lemma prefix_length (width index : Nat) (bound : index + 2 ≤ width) :
    (prefixChunks width index bound).length = 4 * index + 3 := by
  induction index with
  | zero => rfl
  | succ index ih => simp [prefixChunks, ih]; omega

/-- Two additional optional source copies occur per recursive prefix stage. -/
lemma prefix_optionalCount (width index : Nat) (bound : index + 2 ≤ width) :
    optionalCount (prefixChunks width index bound) = 2 * index + 3 := by
  induction index with
  | zero => rfl
  | succ index ih =>
      have previous := ih (by omega)
      unfold optionalCount at previous
      dsimp only [prefixChunks, carryPrefixInput, carryPrefixWork]
      simp only [optionalCount, List.filter_append, List.length_append,
        List.filter_cons, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, List.filter_nil, List.length_nil]
      omega

/-- Every static stored arm is included in this linear width bound, including the lower cleanup. -/
lemma carry_length (width : Nat) : (carryChunks width).length ≤ 8 * width + 3 := by
  cases width with
  | zero => simp [carryChunks]
  | succ width =>
      cases width with
      | zero => simp [carryChunks]
      | succ width =>
          simp only [carryChunks, List.length_append, reverseChunks, List.length_map,
            List.length_reverse, prefix_length]
          cases width <;> simp [lowerChunks, prefix_length]; omega

/-- The five-bit ordinary instance contains both full prefixes and all sixteen paid slots. -/
lemma carry_five_static :
    (carryChunks 5).length = 26 ∧ optionalCount (carryChunks 5) = 16 := by
  decide

/-- Literal prefix storage grows by five native instructions per stage, including both arms. -/
lemma prefix_staticNativeSlots (width index : Nat) (bound : index + 2 ≤ width) :
    staticNativeSlots (prefixChunks width index bound) = 5 * index + 4 := by
  induction index with
  | zero => rfl
  | succ index ih =>
      have previous := ih (by omega)
      unfold staticNativeSlots at previous
      dsimp only [prefixChunks, carryPrefixInput, carryPrefixWork]
      simp only [staticNativeSlots, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      omega

/-- All native branch bodies, including the genuine lower cleanup, have a linear width bound. -/
lemma carry_staticNativeSlots (width : Nat) :
    staticNativeSlots (carryChunks width) ≤ 10 * width + 4 := by
  cases width with
  | zero => simp [staticNativeSlots, carryChunks]
  | succ width =>
      cases width with
      | zero => simp [staticNativeSlots, carryChunks]
      | succ width =>
          rw [carryChunks]
          simp only [staticNativeSlots, List.map_append, List.sum_append]
          change staticNativeSlots (prefixChunks (width + 2) width _) +
            staticNativeSlots (reverseChunks (lowerChunks (width + 2) width _)) ≤ _
          rw [prefix_staticNativeSlots, staticNativeSlots_reverse]
          cases width with
          | zero => simp [lowerChunks, staticNativeSlots]
          | succ width =>
              rw [lowerChunks, prefix_staticNativeSlots]
              omega

/-- The ordinary five-bit source stores thirty-three native instructions across all arms. -/
lemma carry_five_nativeSlots : staticNativeSlots (carryChunks 5) = 33 := by
  decide

/-- Read actual MSB-indexed nominal source storage at the required numerical LSB position. -/
def wordInputs {width : Nat} (input : CInputRef ctx (.unsignedWord width)) :
    Fin width → CInputRef ctx .bit :=
  fun index => .wordBitGet input index.rev

/-- The real structural source bit is exactly the original numerical bit, including endianness. -/
lemma wordInputs_read {width : Nat} (input : CInputRef ctx (.unsignedWord width))
    (store : Store ctx) (index : Fin width) :
    (store.read (wordInputs input index)).toBool =
      (StoredWordInput.storedWord input store).val.testBit index.val :=
  StoredWordInput.input_lsb input store index

/-- A single genuine source/scratch separation covers all actual paid structural bit copies. -/
lemma wordInputs_separate {width : Nat} (input : CInputRef ctx (.unsignedWord width))
    (scratch : CWriteRef ctx .bit) (separate : scratch.key ∉ input.storageKeys)
    (index : Fin width) : scratch.key ∉ (wordInputs input index).storageKeys := by
  change scratch.key ∉ input.storageKeys
  exact separate

/-- Actual nominal stored input supplies the carry constant without an external value premise. -/
lemma carry_word_actual_input {width : Nat} (input : CInputRef ctx (.unsignedWord width))
    (store : Store ctx) :
    word (wordInputs input) (carryChunks width) store =
      carryGates width (StoredWordInput.storedWord input store) :=
  carry_word width (wordInputs input) store (StoredWordInput.storedWord input store)
    (wordInputs_read input store)

end

end QuantumAlg.MAU.Addition.HRS.Carry.Stored
