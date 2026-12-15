/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Size.Record
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Util.NumberTheory.SharedEEA.LeadingBit
import Mathlib.Data.List.Sort

/-!
# Actual primitive reads and the source-size tag range

All assertions use the same real instruction updates and original structural
source references. Caller separation is explicit, including dirty supplied
output/scratch cells. The ordinary binary length fits the compact tag even
for zero and the complete maximum source word.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Size

open Execution

noncomputable section

private lemma wordXor_zero {width : Nat} (value : CShape.Value (.unsignedWord width)) :
    Resource.WordBinaryOpcode.eval .bitXor width (.product value value) =
      CShape.wordOfNat width 0 := by
  cases value with
  | unsignedWord value =>
      change CShape.wordOfNat width (value.val ^^^ value.val) = _
      rw [Nat.xor_self]

private lemma bitXor_zero (value : CShape.Value .bit) :
    (Resource.BitOpcode.eval .xor (.product value value)).toBool = false := by
  cases value with
  | bit value => exact Bool.xor_self value

private lemma bitNot_read (value : CShape.Value .bit) :
    (Resource.BitOpcode.eval .not value).toBool = !value.toBool := by
  cases value
  rfl

private lemma bitAnd_read (first second : CShape.Value .bit) :
    (Resource.BitOpcode.eval .and (.product first second)).toBool =
      (first.toBool && second.toBool) := by
  cases first
  cases second
  rfl

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

structure Separate (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) : Prop where
  tag_input : tag.key ∉ input.storageKeys
  found_input : found.key ∉ input.storageKeys
  flag_input : flag.key ∉ input.storageKeys
  found_tag : found.key ≠ tag.key
  flag_tag : flag.key ≠ tag.key
  found_flag : found.key ≠ flag.key

omit [BitWord.Selected model] in
lemma clearWord_read {width : Nat} (tag : CWriteRef ctx (.unsignedWord width))
    (store : Store ctx) :
    (store.applyOp (clearWordOp tag)).read (readWord tag) = CShape.wordOfNat width 0 := by
  have actual := Store.read_applyOp_output store (clearWordOp tag)
  change (store.applyOp (clearWordOp tag)).read (readWord tag) =
    Resource.WordBinaryOpcode.eval .bitXor width
      (.product (store.read (readWord tag)) (store.read (readWord tag))) at actual
  exact actual.trans (wordXor_zero (store.read (readWord tag)))

omit [BitWord.Selected model] in
lemma clearBit_read (flag : CWriteRef ctx .bit) (store : Store ctx) :
    ((store.applyOp (clearBitOp flag)).read (readBit flag)).toBool = false := by
  have actual := congrArg CShape.Value.toBool
    (Store.read_applyOp_output store (clearBitOp flag))
  change ((store.applyOp (clearBitOp flag)).read (readBit flag)).toBool =
    (Resource.BitOpcode.eval .xor
      (.product (store.read (readBit flag)) (store.read (readBit flag)))).toBool at actual
  exact actual.trans (bitXor_zero (store.read (readBit flag)))

omit [BitWord.Selected model] in
lemma source_bit (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (position : Fin (wordWidth capacity)) (store : Store ctx) :
    (store.read (.wordBitGet input position)).toBool =
      (store.read input).toNat.testBit (wordWidth capacity - 1 - position.val) := by
  change ((store.read input).wordBitGet position).toBool = _
  cases store.read input
  rfl

omit [BitWord.Selected model] in
lemma copy_read (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity))) (flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (store : Store ctx) :
    ((store.applyOp (copyOp capacity input flag position)).read (readBit flag)).toBool =
      (store.read input).toNat.testBit (wordWidth capacity - 1 - position.val) := by
  have actual := congrArg CShape.Value.toBool
    (Store.read_applyOp_output store (copyOp capacity input flag position))
  change _ = (store.read (.wordBitGet input position)).toBool at actual
  exact actual.trans (source_bit capacity input position store)

omit [BitWord.Selected model] in
lemma invertFound_read (found : CWriteRef ctx .bit) (store : Store ctx) :
    ((store.applyOp (invertFoundOp found)).read (readBit found)).toBool =
      !(store.read (readBit found)).toBool := by
  have actual := congrArg CShape.Value.toBool
    (Store.read_applyOp_output store (invertFoundOp found))
  change _ = (Resource.BitOpcode.eval .not (store.read (readBit found))).toBool at actual
  exact actual.trans (bitNot_read (store.read (readBit found)))

omit [BitWord.Selected model] in
lemma eligible_read (found flag : CWriteRef ctx .bit) (store : Store ctx) :
    ((store.applyOp (eligibleOp found flag)).read (readBit flag)).toBool =
      ((store.read (readBit flag)).toBool && (store.read (readBit found)).toBool) := by
  have actual := congrArg CShape.Value.toBool
    (Store.read_applyOp_output store (eligibleOp found flag))
  change _ = (Resource.BitOpcode.eval .and
    (.product (store.read (readBit flag)) (store.read (readBit found)))).toBool at actual
  exact actual.trans (bitAnd_read (store.read (readBit flag)) (store.read (readBit found)))

omit [BitWord.Selected model] in
lemma mark_read (found flag : CWriteRef ctx .bit) (store : Store ctx) :
    ((store.applyOp (markOp found flag)).read (readBit found)).toBool =
      (store.read (readBit flag)).toBool :=
  congrArg CShape.Value.toBool (Store.read_applyOp_output store (markOp found flag))

lemma original_size_fits (capacity value : Nat) (fits : value < 2 ^ wordWidth capacity) :
    value.size < 2 ^ tagWidth capacity :=
  NumberTheory.SharedEEA.LeadingBit.encoded_length_fits (wordWidth capacity) value fits

lemma original_size_le (capacity value : Nat) (fits : value < 2 ^ wordWidth capacity) :
    value.size ≤ capacity + 1 := Nat.size_le.mpr fits


lemma predicate_read_other (found flag : CWriteRef ctx .bit) {shape : CShape}
    (other : CInputRef ctx shape) (foundSeparate : found.key ∉ other.storageKeys)
    (flagSeparate : flag.key ∉ other.storageKeys) (store : Store ctx) :
    (predicateStep (model := model) found flag store).1.read other = store.read other := by
  change (((store.applyOp (invertFoundOp found)).applyOp (eligibleOp found flag)).applyOp
    (invertFoundOp found)).read other = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (invertFoundOp found) other
    (by exact foundSeparate)]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (eligibleOp found flag) other
    (by exact flagSeparate)]
  exact Store.read_applyOp_of_not_mem_storageKeys _ (invertFoundOp found) other foundSeparate

lemma predicate_found (found flag : CWriteRef ctx .bit) (different : found.key ≠ flag.key)
    (store : Store ctx) :
    ((predicateStep (model := model) found flag store).1.read (readBit found)).toBool =
      (store.read (readBit found)).toBool := by
  let first := store.applyOp (invertFoundOp found)
  let second := first.applyOp (eligibleOp found flag)
  have preserved := Store.read_applyOp_of_not_mem_storageKeys first
    (eligibleOp found flag) (readBit found) (by
      simpa only [eligibleOp, ClassicalOp.outputRef, readBit,
        CInputRef.storageKeys, List.mem_singleton] using different.symm)
  have secondRead : (second.read (readBit found)).toBool =
      !(store.read (readBit found)).toBool :=
    (congrArg CShape.Value.toBool preserved).trans (invertFound_read found store)
  have actual := invertFound_read found second
  rw [secondRead, Bool.not_not] at actual
  exact actual

lemma predicate_flag (found flag : CWriteRef ctx .bit) (different : found.key ≠ flag.key)
    (store : Store ctx) :
    ((predicateStep (model := model) found flag store).1.read (readBit flag)).toBool =
      ((store.read (readBit flag)).toBool && !(store.read (readBit found)).toBool) := by
  let first := store.applyOp (invertFoundOp found)
  let second := first.applyOp (eligibleOp found flag)
  have firstFlag := Store.read_applyOp_of_not_mem_storageKeys store
    (invertFoundOp found) (readBit flag) (by
      simpa only [invertFoundOp, ClassicalOp.outputRef, readBit,
        CInputRef.storageKeys, List.mem_singleton] using different)
  have lastFlag := Store.read_applyOp_of_not_mem_storageKeys second
    (invertFoundOp found) (readBit flag) (by
      simpa only [invertFoundOp, ClassicalOp.outputRef, readBit,
        CInputRef.storageKeys, List.mem_singleton] using different)
  have actual := congrArg CShape.Value.toBool lastFlag
  have selected := eligible_read found flag first
  have notFound := invertFound_read found store
  change (first.read (readBit found)).toBool = _ at notFound
  rw [selected, firstFlag, notFound] at actual
  exact actual

lemma selected_read_other (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) {shape : CShape} (other : CInputRef ctx shape)
    (tagSeparate : tag.key ∉ other.storageKeys) (foundSeparate : found.key ∉ other.storageKeys)
    (store : Store ctx) :
    (selectedStep (model := model) capacity tag found flag position store).1.read other =
      store.read other := by
  change ((ConstantWord.foldStep (model := model) tag
    (List.ofFn (ConstantWord.constantBits (tagWidth capacity)
      (wordWidth capacity - position.val))) store).1.applyOp (markOp found flag)).read other = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (markOp found flag) other
    (by exact foundSeparate)]
  exact ConstantWord.constantWord_fold_read_other tag _ other tagSeparate store

lemma selected_tag (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (different : found.key ≠ tag.key)
    (store : Store ctx) :
    ((selectedStep (model := model) capacity tag found flag position store).1.read
      (readWord tag)).toNat = wordWidth capacity - position.val := by
  let first := (ConstantWord.foldStep (model := model) tag
    (List.ofFn (ConstantWord.constantBits (tagWidth capacity)
      (wordWidth capacity - position.val))) store).1
  have preserved := Store.read_applyOp_of_not_mem_storageKeys first (markOp found flag)
    (readWord tag) (by
      simpa only [markOp, ClassicalOp.outputRef, readWord,
        CInputRef.storageKeys, List.mem_singleton] using different)
  have loaded := ConstantWord.constantWord_read (model := model) tag
    (wordWidth capacity - position.val) store
  have fits : wordWidth capacity - position.val < 2 ^ tagWidth capacity :=
    (Nat.sub_le _ _).trans_lt (Nat.lt_size_self (wordWidth capacity))
  change (first.read (readWord tag)).toNat = _ at loaded
  exact (congrArg CShape.Value.toNat preserved).trans
    (loaded.trans (Nat.mod_eq_of_lt fits))

lemma selected_found (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (different : flag.key ≠ tag.key)
    (store : Store ctx) :
    ((selectedStep (model := model) capacity tag found flag position store).1.read
      (readBit found)).toBool = (store.read (readBit flag)).toBool := by
  let first := (ConstantWord.foldStep (model := model) tag
    (List.ofFn (ConstantWord.constantBits (tagWidth capacity)
      (wordWidth capacity - position.val))) store).1
  have preserved := ConstantWord.constantWord_fold_read_other (model := model) tag
    (List.ofFn (ConstantWord.constantBits (tagWidth capacity)
      (wordWidth capacity - position.val))) (readBit flag) (by
        simpa only [readBit, CInputRef.storageKeys, List.mem_singleton] using different.symm) store
  have actual := mark_read found flag first
  rw [preserved] at actual
  exact actual

lemma conditional_read_other (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) {shape : CShape} (other : CInputRef ctx shape)
    (tagSeparate : tag.key ∉ other.storageKeys) (foundSeparate : found.key ∉ other.storageKeys)
    (store : Store ctx) :
    (conditionalStep (model := model) capacity tag found flag position store).1.read other =
      store.read other := by
  cases choice : (store.read (readBit flag)).toBool with
  | false => simp only [conditionalStep, choice]
  | true =>
      simp only [conditionalStep, choice]
      exact selected_read_other capacity tag found flag position other
        tagSeparate foundSeparate store

lemma round_read_other (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) {shape : CShape} (other : CInputRef ctx shape)
    (tagSeparate : tag.key ∉ other.storageKeys) (foundSeparate : found.key ∉ other.storageKeys)
    (flagSeparate : flag.key ∉ other.storageKeys) (store : Store ctx) :
    (roundStep (model := model) capacity input tag found flag position store).1.read other =
      store.read other := by
  change (conditionalStep (model := model) capacity tag found flag position
    (predicateStep (model := model) found flag
      (store.applyOp (copyOp capacity input flag position))).1).1.read other = _
  rw [conditional_read_other capacity tag found flag position other tagSeparate foundSeparate,
    predicate_read_other found flag other foundSeparate flagSeparate]
  exact Store.read_applyOp_of_not_mem_storageKeys store
    (copyOp capacity input flag position) other flagSeparate

lemma fold_read_other (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (positions : List (Fin (wordWidth capacity))) {shape : CShape} (other : CInputRef ctx shape)
    (tagSeparate : tag.key ∉ other.storageKeys) (foundSeparate : found.key ∉ other.storageKeys)
    (flagSeparate : flag.key ∉ other.storageKeys) (store : Store ctx) :
    (foldStep (model := model) capacity input tag found flag positions store).1.read other =
      store.read other := by
  induction positions generalizing store with
  | nil => rfl
  | cons position rest ih =>
      change (foldStep (model := model) capacity input tag found flag rest
        (roundStep (model := model) capacity input tag found flag position store).1).1.read other =
          store.read other
      rw [ih]
      exact round_read_other capacity input tag found flag position other
        tagSeparate foundSeparate flagSeparate store


lemma conditional_tag (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (different : found.key ≠ tag.key)
    (store : Store ctx) :
    ((conditionalStep (model := model) capacity tag found flag position store).1.read
      (readWord tag)).toNat = if (store.read (readBit flag)).toBool then
        wordWidth capacity - position.val else (store.read (readWord tag)).toNat := by
  cases choice : (store.read (readBit flag)).toBool with
  | false => simp only [conditionalStep, choice, Bool.false_eq_true, ite_false]
  | true =>
      simp only [conditionalStep, choice, ite_true]
      exact selected_tag capacity tag found flag position different store

lemma conditional_found (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (different : flag.key ≠ tag.key)
    (store : Store ctx) :
    ((conditionalStep (model := model) capacity tag found flag position store).1.read
      (readBit found)).toBool = if (store.read (readBit flag)).toBool then true
        else (store.read (readBit found)).toBool := by
  cases choice : (store.read (readBit flag)).toBool with
  | false => simp only [conditionalStep, choice, Bool.false_eq_true, ite_false]
  | true =>
      simp only [conditionalStep, choice, ite_true]
      exact (selected_found capacity tag found flag position different store).trans choice

private lemma found_or (found source : Bool) :
    (if source && !found then true else found) = (found || source) := by
  cases found <;> cases source <;> rfl

lemma round_tag (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (separate : Separate capacity input tag found flag)
    (store : Store ctx) :
    ((roundStep (model := model) capacity input tag found flag position store).1.read
      (readWord tag)).toNat =
      if (store.read input).toNat.testBit (wordWidth capacity - 1 - position.val) &&
          !(store.read (readBit found)).toBool then wordWidth capacity - position.val
      else (store.read (readWord tag)).toNat := by
  let first := store.applyOp (copyOp capacity input flag position)
  let middle := (predicateStep (model := model) found flag first).1
  have firstFound := Store.read_applyOp_of_not_mem_storageKeys store
    (copyOp capacity input flag position) (readBit found) (by
      simpa only [copyOp, ClassicalOp.outputRef, readBit,
        CInputRef.storageKeys, List.mem_singleton] using separate.found_flag.symm)
  have firstTag := Store.read_applyOp_of_not_mem_storageKeys store
    (copyOp capacity input flag position) (readWord tag) (by
      simpa only [copyOp, ClassicalOp.outputRef, readWord,
        CInputRef.storageKeys, List.mem_singleton] using separate.flag_tag)
  have middleTag := (predicate_read_other found flag (readWord tag)
    (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton]
        using separate.found_tag)
    (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton]
        using separate.flag_tag) first).trans firstTag
  have middleFlag := predicate_flag found flag separate.found_flag first
  rw [copy_read capacity input flag position, firstFound] at middleFlag
  have actual := conditional_tag capacity tag found flag position separate.found_tag middle
  rw [middleFlag, middleTag] at actual
  exact actual

lemma round_found (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (separate : Separate capacity input tag found flag)
    (store : Store ctx) :
    ((roundStep (model := model) capacity input tag found flag position store).1.read
      (readBit found)).toBool =
      ((store.read (readBit found)).toBool ||
        (store.read input).toNat.testBit (wordWidth capacity - 1 - position.val)) := by
  let first := store.applyOp (copyOp capacity input flag position)
  let middle := (predicateStep (model := model) found flag first).1
  have firstFound := Store.read_applyOp_of_not_mem_storageKeys store
    (copyOp capacity input flag position) (readBit found) (by
      simpa only [copyOp, ClassicalOp.outputRef, readBit,
        CInputRef.storageKeys, List.mem_singleton] using separate.found_flag.symm)
  have middleFound := predicate_found found flag separate.found_flag first
  rw [firstFound] at middleFound
  have middleFlag := predicate_flag found flag separate.found_flag first
  rw [copy_read capacity input flag position, firstFound] at middleFlag
  have actual := conditional_found capacity tag found flag position separate.flag_tag middle
  rw [middleFlag, middleFound] at actual
  exact actual.trans (found_or _ _)


lemma fold_found (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (separate : Separate capacity input tag found flag)
    (positions : List (Fin (wordWidth capacity))) (store : Store ctx)
    (already : (store.read (readBit found)).toBool = true) :
    ((foldStep (model := model) capacity input tag found flag positions store).1.read
      (readBit found)).toBool = true ∧
    ((foldStep (model := model) capacity input tag found flag positions store).1.read
      (readWord tag)).toNat = (store.read (readWord tag)).toNat := by
  induction positions generalizing store with
  | nil => exact ⟨already, rfl⟩
  | cons position rest ih =>
      let middle := (roundStep (model := model) capacity input tag found flag position store).1
      have middleFound : (middle.read (readBit found)).toBool = true := by
        rw [round_found capacity input tag found flag position separate store]
        simp only [already, Bool.true_or]
      have middleTag : (middle.read (readWord tag)).toNat =
          (store.read (readWord tag)).toNat := by
        rw [round_tag capacity input tag found flag position separate store]
        simp only [already, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      have actual := ih middle middleFound
      exact ⟨actual.1, actual.2.trans middleTag⟩

lemma fold_no_one (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (separate : Separate capacity input tag found flag)
    (positions : List (Fin (wordWidth capacity))) (store : Store ctx)
    (empty : (store.read (readBit found)).toBool = false)
    (zeros : ∀ position ∈ positions,
      (store.read input).toNat.testBit (wordWidth capacity - 1 - position.val) = false) :
    ((foldStep (model := model) capacity input tag found flag positions store).1.read
      (readBit found)).toBool = false ∧
    ((foldStep (model := model) capacity input tag found flag positions store).1.read
      (readWord tag)).toNat = (store.read (readWord tag)).toNat := by
  induction positions generalizing store with
  | nil => exact ⟨empty, rfl⟩
  | cons position rest ih =>
      let middle := (roundStep (model := model) capacity input tag found flag position store).1
      have zero := zeros position (List.mem_cons_self ..)
      have middleFound : (middle.read (readBit found)).toBool = false := by
        rw [round_found capacity input tag found flag position separate store]
        simp only [empty, zero, Bool.false_or]
      have middleTag : (middle.read (readWord tag)).toNat =
          (store.read (readWord tag)).toNat := by
        rw [round_tag capacity input tag found flag position separate store]
        simp only [zero, Bool.false_and, Bool.false_eq_true, ite_false]
      have source := round_read_other capacity input tag found flag position input
        separate.tag_input separate.found_input separate.flag_input store
      have actual := ih middle middleFound (fun index present => by
        rw [source]
        exact zeros index (List.mem_cons_of_mem position present))
      exact ⟨actual.1, actual.2.trans middleTag⟩

lemma fold_leading (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (separate : Separate capacity input tag found flag) (leading : Fin (wordWidth capacity)) :
    ∀ positions : List (Fin (wordWidth capacity)),
      positions.Pairwise (fun first second => first.val < second.val) → leading ∈ positions →
      ∀ store : Store ctx, (store.read (readBit found)).toBool = false →
      NumberTheory.SharedEEA.LeadingBit.selected (wordWidth capacity)
        (store.read input).toNat leading →
      ((foldStep (model := model) capacity input tag found flag positions store).1.read
        (readBit found)).toBool = true ∧
      ((foldStep (model := model) capacity input tag found flag positions store).1.read
        (readWord tag)).toNat = wordWidth capacity - leading.val := by
  intro positions
  induction positions with
  | nil => intro _ present; exact False.elim (List.not_mem_nil present)
  | cons position rest ih =>
      intro ordered present store empty chosen
      rcases List.pairwise_cons.mp ordered with ⟨before, tailOrdered⟩
      rcases List.mem_cons.mp present with same | remaining
      · subst leading
        let middle := (roundStep (model := model) capacity input tag found flag position store).1
        have middleFound : (middle.read (readBit found)).toBool = true := by
          rw [round_found capacity input tag found flag position separate store]
          simp only [empty, chosen.2, Bool.false_or]
        have middleTag : (middle.read (readWord tag)).toNat =
            wordWidth capacity - position.val := by
          rw [round_tag capacity input tag found flag position separate store]
          simp only [chosen.2, empty, Bool.not_false, Bool.and_true, ite_true]
        have actual := fold_found capacity input tag found flag separate rest middle middleFound
        exact ⟨actual.1, actual.2.trans middleTag⟩
      · let middle := (roundStep (model := model) capacity input tag found flag position store).1
        have zero := chosen.1 ⟨position.val, before leading remaining⟩
        have middleFound : (middle.read (readBit found)).toBool = false := by
          rw [round_found capacity input tag found flag position separate store]
          simp only [empty, zero, Bool.false_or]
        have source := round_read_other capacity input tag found flag position input
          separate.tag_input separate.found_input separate.flag_input store
        have middleChosen : NumberTheory.SharedEEA.LeadingBit.selected (wordWidth capacity)
            (middle.read input).toNat leading := by
          rw [source]
          exact chosen
        exact ih tailOrdered remaining middle middleFound middleChosen

lemma all_positions_ordered (capacity : Nat) :
    (List.finRange (wordWidth capacity)).Pairwise
      (fun first second => first.val < second.val) :=
  (List.sortedLT_finRange (wordWidth capacity)).pairwise


lemma cleanup_read_other (found flag : CWriteRef ctx .bit) {shape : CShape}
    (other : CInputRef ctx shape) (foundSeparate : found.key ∉ other.storageKeys)
    (flagSeparate : flag.key ∉ other.storageKeys) (store : Store ctx) :
    (cleanupStep (model := model) found flag store).1.read other = store.read other := by
  change ((store.applyOp (clearBitOp found)).applyOp (clearBitOp flag)).read other = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (clearBitOp flag) other flagSeparate]
  exact Store.read_applyOp_of_not_mem_storageKeys store (clearBitOp found) other foundSeparate

lemma cleanup_found (found flag : CWriteRef ctx .bit) (different : found.key ≠ flag.key)
    (store : Store ctx) :
    ((cleanupStep (model := model) found flag store).1.read (readBit found)).toBool = false := by
  have retained := Store.read_applyOp_of_not_mem_storageKeys (store.applyOp (clearBitOp found))
    (clearBitOp flag) (readBit found) (by
      simpa only [clearBitOp, ClassicalOp.outputRef, readBit,
        CInputRef.storageKeys, List.mem_singleton] using different.symm)
  exact (congrArg CShape.Value.toBool retained).trans (clearBit_read found store)

lemma cleanup_flag (found flag : CWriteRef ctx .bit) (store : Store ctx) :
    ((cleanupStep (model := model) found flag store).1.read (readBit flag)).toBool = false :=
  clearBit_read flag (store.applyOp (clearBitOp found))

lemma circuit_read_other (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    {shape : CShape} (other : CInputRef ctx shape)
    (tagSeparate : tag.key ∉ other.storageKeys) (foundSeparate : found.key ∉ other.storageKeys)
    (flagSeparate : flag.key ∉ other.storageKeys) (store : Store ctx) :
    (circuitStep (model := model) capacity input tag found flag store).1.read other =
      store.read other := by
  change (cleanupStep (model := model) found flag
    (foldStep (model := model) capacity input tag found flag (List.finRange (wordWidth capacity))
      ((store.applyOp (clearWordOp tag)).applyOp (clearBitOp found))).1).1.read other = _
  rw [cleanup_read_other found flag other foundSeparate flagSeparate,
    fold_read_other capacity input tag found flag _ other tagSeparate foundSeparate flagSeparate]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (clearBitOp found) other foundSeparate]
  exact Store.read_applyOp_of_not_mem_storageKeys store (clearWordOp tag) other tagSeparate

/-- The complete actual program returns the original unsigned word's ordinary binary size. -/
lemma circuit_read (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (separate : Separate capacity input tag found flag) (store : Store ctx) :
    ((circuitStep (model := model) capacity input tag found flag store).1.read
      (readWord tag)).toNat = (store.read input).toNat.size := by
  let initial := (store.applyOp (clearWordOp tag)).applyOp (clearBitOp found)
  let middle := (foldStep (model := model) capacity input tag found flag
    (List.finRange (wordWidth capacity)) initial).1
  have source : initial.read input = store.read input := by
    rw [Store.read_applyOp_of_not_mem_storageKeys _ (clearBitOp found) input separate.found_input]
    exact Store.read_applyOp_of_not_mem_storageKeys store (clearWordOp tag)
      input separate.tag_input
  have initialFound : (initial.read (readBit found)).toBool = false :=
    clearBit_read found (store.applyOp (clearWordOp tag))
  have tagPreserved := Store.read_applyOp_of_not_mem_storageKeys (store.applyOp (clearWordOp tag))
    (clearBitOp found) (readWord tag) (by
      simpa only [clearBitOp, ClassicalOp.outputRef, readWord,
        CInputRef.storageKeys, List.mem_singleton] using separate.found_tag)
  have initialTag : (initial.read (readWord tag)).toNat = 0 := by
    rw [tagPreserved, clearWord_read]
    simp only [CShape.wordOfNat_val, Nat.zero_mod]
  have cleanupTag := cleanup_read_other found flag (readWord tag)
    (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton]
        using separate.found_tag)
    (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton]
        using separate.flag_tag) middle
  have folded : (middle.read (readWord tag)).toNat = (store.read input).toNat.size := by
    by_cases zero : (store.read input).toNat = 0
    · have actual := fold_no_one capacity input tag found flag separate
        (List.finRange (wordWidth capacity)) initial initialFound (fun position _ => by
          rw [source, zero, Nat.zero_testBit])
      exact actual.2.trans (by simpa only [zero, Nat.size_zero] using initialTag)
    · have positive : 0 < (store.read input).toNat := Nat.pos_of_ne_zero zero
      let leading := NumberTheory.SharedEEA.LeadingBit.index (wordWidth capacity)
        (store.read input).toNat (store.read input).toNat_lt positive
      have chosen := NumberTheory.SharedEEA.LeadingBit.index_selected (wordWidth capacity)
        (store.read input).toNat (store.read input).toNat_lt positive
      have actual := fold_leading capacity input tag found flag separate leading
        (List.finRange (wordWidth capacity)) (all_positions_ordered capacity)
        (List.mem_finRange leading) initial initialFound (by rw [source]; exact chosen)
      have size := (NumberTheory.SharedEEA.LeadingBit.selected_iff_size (wordWidth capacity)
        (store.read input).toNat (store.read input).toNat_lt leading).mp chosen
      exact actual.2.trans size.symm
  exact (congrArg CShape.Value.toNat cleanupTag).trans folded

/-- Both actual auxiliary bit cells are explicitly zero at the complete program endpoint. -/
lemma circuit_scratch_zero (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (different : found.key ≠ flag.key) (store : Store ctx) :
    ((circuitStep (model := model) capacity input tag found flag store).1.read
      (readBit found)).toBool = false ∧
    ((circuitStep (model := model) capacity input tag found flag store).1.read
      (readBit flag)).toBool = false := by
  let middle := (foldStep (model := model) capacity input tag found flag
    (List.finRange (wordWidth capacity))
    ((store.applyOp (clearWordOp tag)).applyOp (clearBitOp found))).1
  exact ⟨cleanup_found found flag different middle, cleanup_flag found flag middle⟩

end

end QuantumAlg.ClassicalRoutines.BitWidth.Size
