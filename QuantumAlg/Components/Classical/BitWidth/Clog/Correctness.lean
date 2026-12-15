/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Clog.Record
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Core.Algorithm.ClassicalOp
public import QuantumAlg.Util.Nat.Clog.ThresholdCount

/-!
# The actual stored ceiling logarithm and source preservation

The runtime input is read from the original caller store. Each tested power
fits the actual threshold word, native comparison reads that word, and only
the genuine true arm increments the result. The final count fits without
wrapping for every word value, including zero and one. A modulus bounded by
the public capacity has a count within that capacity even at its upper endpoint.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Clog

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Actual supplied cells do not overwrite the source or the evolving result. -/
structure Separate (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) : Prop where
  threshold_input : threshold.key ∉ input.storageKeys
  output_input : output.key ∉ input.storageKeys
  flag_input : flag.key ∉ input.storageKeys
  threshold_output : threshold.key ≠ output.key
  flag_output : flag.key ≠ output.key

/-- A native conditional changes no structural read outside its actual result cell. -/
lemma runtimeClog_conditional_read_other (output : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) {shape : CShape} (other : CInputRef ctx shape)
    (separate : output.key ∉ other.storageKeys) (store : Store ctx) :
    (conditionalStep (model := model) output flag store).1.read other = store.read other := by
  cases choice : (store.read (bitRead flag)).toBool with
  | false => simp only [conditionalStep, choice]
  | true =>
      simp only [conditionalStep, choice]
      change (store.applyOp (incrementOp output)).read other = store.read other
      exact Store.read_applyOp_of_not_mem_storageKeys store (incrementOp output) other separate

/-- The native conditional performs exactly its selected wrapping increment. -/
lemma runtimeClog_conditional_read (output : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) (store : Store ctx) :
    ((conditionalStep (model := model) output flag store).1.read (wordRead output)).toNat =
      if (store.read (bitRead flag)).toBool then
        ((store.read (wordRead output)).toNat + 1) % 2 ^ width
      else (store.read (wordRead output)).toNat := by
  cases choice : (store.read (bitRead flag)).toBool with
  | false => simp only [conditionalStep, choice, Bool.false_eq_true, ite_false]
  | true =>
      have computed := congrArg CShape.Value.toNat
        (Store.read_applyOp_output store (incrementOp output))
      simpa only [conditionalStep, choice, incrementStep, BitWord.instructionStep,
        incrementOp, ClassicalOp.inputRef, ClassicalOp.outputRef, wordRead,
        ClassicalOp.eval_wordUnary, Resource.WordUnaryOpcode.eval,
        CShape.wordOfNat_val, CShape.wordModulus, ite_true] using computed

/-- One round preserves every structural read outside its three actual destination keys. -/
lemma runtimeClog_round_read_other (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponent : Nat) {shape : CShape} (other : CInputRef ctx shape)
    (thresholdSeparate : threshold.key ∉ other.storageKeys)
    (outputSeparate : output.key ∉ other.storageKeys)
    (flagSeparate : flag.key ∉ other.storageKeys) (store : Store ctx) :
    (roundStep (model := model) input threshold output flag exponent store).1.read other =
      store.read other := by
  change (conditionalStep (model := model) output flag
    (((loadStep (model := model) threshold (2 ^ exponent) store).1).applyOp
      (comparisonOp input threshold flag))).1.read other = _
  rw [runtimeClog_conditional_read_other output flag other outputSeparate]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (comparisonOp input threshold flag)
    other flagSeparate]
  exact ConstantWord.constantWord_fold_read_other threshold
    (List.ofFn (ConstantWord.constantBits width (2 ^ exponent))) other thresholdSeparate store

/-- The comparison and increment use the actual pre-comparison threshold and source. -/
lemma runtimeClog_compareAndIncrement_read (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (separate : flag.key ≠ output.key) (store : Store ctx) :
    ((compareAndIncrementStep (model := model) input threshold output flag store).1.read
      (wordRead output)).toNat =
      ((store.read (wordRead output)).toNat +
        if (store.read (wordRead threshold)).toNat < (store.read input).toNat then 1 else 0) %
          2 ^ width := by
  have computed := Store.read_applyOp_output store (comparisonOp input threshold flag)
  have selected :
      ((store.applyOp (comparisonOp input threshold flag)).read (bitRead flag)).toBool =
        decide ((store.read (wordRead threshold)).toNat < (store.read input).toNat) := by
    exact congrArg CShape.Value.toBool computed
  have preserved := Store.read_applyOp_of_not_mem_storageKeys store
    (comparisonOp input threshold flag) (wordRead output) (by
      simpa only [comparisonOp, ClassicalOp.outputRef, wordRead,
        CInputRef.storageKeys, List.mem_singleton] using separate)
  change ((conditionalStep (model := model) output flag
    (store.applyOp (comparisonOp input threshold flag))).1.read (wordRead output)).toNat = _
  rw [runtimeClog_conditional_read, selected, preserved]
  by_cases matched : (store.read (wordRead threshold)).toNat < (store.read input).toNat
  · simp only [matched, decide_true, ite_true]
  · simp only [matched, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (store.read (wordRead output)).toNat_lt).symm

/-- A structural exponent below the word width is compared without threshold truncation. -/
lemma runtimeClog_round_read (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (separate : Separate input threshold output flag) (exponent : Nat) (inside : exponent < width)
    (store : Store ctx) :
    ((roundStep (model := model) input threshold output flag exponent store).1.read
      (wordRead output)).toNat =
      ((store.read (wordRead output)).toNat +
        if 2 ^ exponent < (store.read input).toNat then 1 else 0) % 2 ^ width := by
  change ((compareAndIncrementStep (model := model) input threshold output flag
    (loadStep (model := model) threshold (2 ^ exponent) store).1).1.read
      (wordRead output)).toNat = _
  rw [runtimeClog_compareAndIncrement_read input threshold output flag separate.flag_output]
  have loaded := ConstantWord.constantWord_read (model := model) threshold (2 ^ exponent) store
  have exactThreshold : 2 ^ exponent % 2 ^ width = 2 ^ exponent :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) inside)
  have source := ConstantWord.constantWord_fold_read_other (model := model) threshold
    (List.ofFn (ConstantWord.constantBits width (2 ^ exponent))) input
    separate.threshold_input store
  have accumulator := ConstantWord.constantWord_fold_read_other (model := model) threshold
    (List.ofFn (ConstantWord.constantBits width (2 ^ exponent))) (wordRead output)
    (by simpa only [wordRead, CInputRef.storageKeys, List.mem_singleton]
      using separate.threshold_output) store
  change ((loadStep (model := model) threshold (2 ^ exponent) store).1.read
    (wordRead threshold)).toNat = _ at loaded
  change (loadStep (model := model) threshold (2 ^ exponent) store).1.read input =
    store.read input at source
  change (loadStep (model := model) threshold (2 ^ exponent) store).1.read (wordRead output) =
    store.read (wordRead output) at accumulator
  rw [exactThreshold] at loaded
  rw [loaded, source, accumulator]

/-- Every threshold round reads the unchanged original source word. -/
lemma runtimeClog_round_source (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (separate : Separate input threshold output flag) (exponent : Nat) (store : Store ctx) :
    (roundStep (model := model) input threshold output flag exponent store).1.read input =
      store.read input :=
  runtimeClog_round_read_other input threshold output flag exponent input
    separate.threshold_input separate.output_input separate.flag_input store

/-- The complete finite threshold fold preserves every external structural read. -/
lemma runtimeClog_fold_read_other (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponents : List Nat) {shape : CShape} (other : CInputRef ctx shape)
    (thresholdSeparate : threshold.key ∉ other.storageKeys)
    (outputSeparate : output.key ∉ other.storageKeys)
    (flagSeparate : flag.key ∉ other.storageKeys) (store : Store ctx) :
    (foldStep (model := model) input threshold output flag exponents store).1.read other =
      store.read other := by
  induction exponents generalizing store with
  | nil => rfl
  | cons exponent rest ih =>
      change (foldStep (model := model) input threshold output flag rest
        (roundStep (model := model) input threshold output flag exponent store).1).1.read other = _
      exact (ih _).trans (runtimeClog_round_read_other input threshold output flag exponent other
        thresholdSeparate outputSeparate flagSeparate store)

/-- The genuine fold has precisely the native wrapping-count arithmetic. -/
lemma runtimeClog_fold_read (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (separate : Separate input threshold output flag) (exponents : List Nat) :
    ∀ (_bounded : ∀ exponent ∈ exponents, exponent < width) (store : Store ctx),
    ((foldStep (model := model) input threshold output flag exponents store).1.read
      (wordRead output)).toNat =
      exponents.foldl (fun current exponent =>
        (current + if 2 ^ exponent < (store.read input).toNat then 1 else 0) % 2 ^ width)
        (store.read (wordRead output)).toNat := by
  induction exponents with
  | nil => intro _ store; rfl
  | cons exponent rest ih =>
      intro bounded store
      change ((foldStep (model := model) input threshold output flag rest
        (roundStep (model := model) input threshold output flag exponent store).1).1.read
          (wordRead output)).toNat = _
      rw [ih (fun position present => bounded position (List.mem_cons_of_mem _ present))]
      rw [runtimeClog_round_source input threshold output flag separate]
      rw [runtimeClog_round_read input threshold output flag separate exponent
        (bounded exponent List.mem_cons_self)]
      rfl

private lemma thresholdAdd_mod (number modulus seed exponent : Nat) :
    (seed % modulus + if 2 ^ exponent < number then 1 else 0) % modulus =
      (seed + if 2 ^ exponent < number then 1 else 0) % modulus := by
  simp only [Nat.add_mod, Nat.mod_mod]

private lemma thresholdFold_mod (number modulus : Nat) (positions : List Nat) (seed : Nat) :
    positions.foldl
      (fun current exponent => (current + if 2 ^ exponent < number then 1 else 0) % modulus)
      (seed % modulus) =
      positions.foldl
        (fun current exponent => current + if 2 ^ exponent < number then 1 else 0) seed %
          modulus := by
  induction positions generalizing seed with
  | nil => rfl
  | cons position rest ih =>
      simp only [List.foldl_cons, thresholdAdd_mod]
      exact ih (seed + if 2 ^ position < number then 1 else 0)

/-- Actual initialization and comparisons compute the exact unclipped ceiling logarithm. -/
lemma runtimeClog_circuit_read (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit) (separate : Separate input threshold output flag)
    (store : Store ctx) :
    ((circuitStep (model := model) capacity input threshold output flag store).1.read
      (wordRead output)).toNat = Nat.clog 2 (store.read input).toNat := by
  change ((foldStep (model := model) input threshold output flag (List.range (capacity + 1))
    (loadStep (model := model) output 0 store).1).1.read (wordRead output)).toNat = _
  rw [runtimeClog_fold_read input threshold output flag separate
    (List.range (capacity + 1)) (fun position present => List.mem_range.mp present)]
  have source := ConstantWord.constantWord_fold_read_other (model := model) output
    (List.ofFn (ConstantWord.constantBits (capacity + 1) 0)) input separate.output_input store
  have initialized := ConstantWord.constantWord_read (model := model) output 0 store
  change ((loadStep (model := model) output 0 store).1.read (wordRead output)).toNat = _
    at initialized
  change (loadStep (model := model) output 0 store).1.read input = store.read input at source
  rw [source, initialized]
  rw [thresholdFold_mod, RuntimeWidth.runtimeWidth_count_foldl]
  simp only [Nat.zero_add]
  rw [Nat.mod_eq_of_lt (RuntimeWidth.runtimeWidth_count_lt_word_modulus _ _)]
  exact RuntimeWidth.runtimeWidth_count_eq_clog_of_lt_pow (store.read input).toNat_lt

/-- The complete paid computation changes no unrelated actual structural input. -/
lemma runtimeClog_circuit_read_other (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit) {shape : CShape} (other : CInputRef ctx shape)
    (thresholdSeparate : threshold.key ∉ other.storageKeys)
    (outputSeparate : output.key ∉ other.storageKeys)
    (flagSeparate : flag.key ∉ other.storageKeys) (store : Store ctx) :
    (circuitStep (model := model) capacity input threshold output flag store).1.read other =
      store.read other := by
  change (foldStep (model := model) input threshold output flag (List.range (capacity + 1))
    (loadStep (model := model) output 0 store).1).1.read other = _
  rw [runtimeClog_fold_read_other input threshold output flag _ other
    thresholdSeparate outputSeparate flagSeparate]
  exact ConstantWord.constantWord_fold_read_other output
    (List.ofFn (ConstantWord.constantBits (capacity + 1) 0)) other outputSeparate store

/-- The original runtime source survives result initialization and every paid threshold round. -/
lemma runtimeClog_circuit_source (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit) (separate : Separate input threshold output flag)
    (store : Store ctx) :
    (circuitStep (model := model) capacity input threshold output flag store).1.read input =
      store.read input :=
  runtimeClog_circuit_read_other capacity input threshold output flag input
    separate.threshold_input separate.output_input separate.flag_input store

/-- Every machine value returns an honest count within the complete input-word width. -/
lemma runtimeClog_circuit_le_wordWidth (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit) (separate : Separate input threshold output flag)
    (store : Store ctx) :
    ((circuitStep (model := model) capacity input threshold output flag store).1.read
      (wordRead output)).toNat ≤ capacity + 1 := by
  rw [runtimeClog_circuit_read capacity input threshold output flag separate]
  exact Nat.clog_le_of_le_pow (store.read input).toNat_lt.le

/-- The original modulus capacity is retained, including a modulus equal to its power bound. -/
lemma runtimeClog_circuit_le_capacity (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit) (separate : Separate input threshold output flag)
    (store : Store ctx) (fits : (store.read input).toNat ≤ 2 ^ capacity) :
    ((circuitStep (model := model) capacity input threshold output flag store).1.read
      (wordRead output)).toNat ≤ capacity := by
  rw [runtimeClog_circuit_read capacity input threshold output flag separate]
  exact Nat.clog_le_of_le_pow fits

end

end QuantumAlg.ClassicalRoutines.BitWidth.Clog
