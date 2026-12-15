/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Record
import all QuantumAlg.Components.Classical.CounterDispatch.Readout

/-! # Correct stored-arm index from the real paid native prefix -/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch

noncomputable section

open Execution

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

structure Separate {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit) : Prop where
  counter_tag : counter.key ∉ tag.storageKeys
  test_tag : test.key ∉ tag.storageKeys
  counter_test : counter.key ≠ test.key

omit [BitWord.Selected model] in
lemma compare_tag (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (store : Store ctx) :
    (store.applyOp (compareOp tag counter test)).read tag = store.read tag :=
  Store.read_applyOp_of_not_mem_storageKeys store (compareOp tag counter test) tag
    separate.test_tag

omit [BitWord.Selected model] in
lemma compare_counter (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (store : Store ctx) :
    (store.applyOp (compareOp tag counter test)).read (readWord counter) =
      store.read (readWord counter) :=
  Store.read_applyOp_of_not_mem_storageKeys store (compareOp tag counter test)
    (readWord counter) (by
      simpa only [compareOp, ClassicalOp.outputRef, readWord,
        CInputRef.storageKeys, List.mem_singleton] using separate.counter_test.symm)

omit [BitWord.Selected model] in
lemma increment_tag (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (store : Store ctx) :
    (store.applyOp (incrementOp counter)).read tag = store.read tag :=
  Store.read_applyOp_of_not_mem_storageKeys store (incrementOp counter) tag separate.counter_tag

/-- The genuine bounded counter reaches exactly the stored arm with that original tag value. -/
lemma selectRecord_index (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (target : Nat) (fits : target < 2 ^ width)
    (arms : List (Circuit model ctx ctx false)) :
    ∀ (store : Store ctx) (start : Nat),
      (store.read tag).toNat = target → (store.read (readWord counter)).toNat = start →
      start ≤ target → target - start < arms.length →
      (selectionIndex (selectRecord (model := model) tag counter test arms store)).map Fin.val =
        some (target - start) := by
  induction arms with
  | nil =>
      intro store start _ _ _ present
      simp only [List.length_nil] at present
      omega
  | cons arm rest ih =>
      intro store start tagValue counterValue before present
      let compared := Native.step (model := model) (allowAllocation := false)
        (compareOp tag counter test) store
      have flag : (compared.1.read (readBit test)).toBool = decide (target = start) := by
        simpa only [compared, Native.step, BitWord.instructionStep, tagValue, counterValue]
          using compare_read tag counter test store
      have retainedTag : (compared.1.read tag).toNat = target :=
        (congrArg CShape.Value.toNat (compare_tag tag counter test separate store)).trans tagValue
      have retainedCounter : (compared.1.read (readWord counter)).toNat = start :=
        (congrArg CShape.Value.toNat (compare_counter tag counter test separate store)).trans
          counterValue
      by_cases same : target = start
      · have selected : (compared.1.read (readBit test)).toBool = true := by
          rw [flag, same]
          exact decide_eq_true rfl
        rw [selectRecord]
        change (selectionIndex (if (compared.1.read (readBit test)).toBool then _ else _)).map
          Fin.val = _
        rw [selected]
        simp only [ite_true, selectionIndex, Option.map_some, same, Nat.sub_self]
      · have selected : (compared.1.read (readBit test)).toBool = false := by
          rw [flag]
          exact decide_eq_false same
        have strict : start < target := by omega
        let increased := Native.step (model := model) (allowAllocation := false)
          (incrementOp counter) compared.1
        have nextTag : (increased.1.read tag).toNat = target :=
          (congrArg CShape.Value.toNat
            (increment_tag tag counter test separate compared.1)).trans retainedTag
        have nextCounter : (increased.1.read (readWord counter)).toNat = start + 1 := by
          change ((compared.1.applyOp (incrementOp counter)).read (readWord counter)).toNat = _
          rw [increment_read, retainedCounter]
          exact Nat.mod_eq_of_lt (by omega)
        have nextPresent : target - (start + 1) < rest.length := by
          simp only [List.length_cons] at present
          omega
        have next := ih increased.1 (start + 1) nextTag nextCounter (by omega) nextPresent
        rw [selectRecord]
        change (selectionIndex (if (compared.1.read (readBit test)).toBool then _ else _)).map
          Fin.val = _
        rw [selected]
        simp only [Bool.false_eq_true, ite_false]
        cases chosen : selectRecord (model := model) tag counter test rest increased.1 with
        | missing after path =>
            rw [chosen] at next
            change none = some (target - (start + 1)) at next
            cases next
        | hit index beforeBody inject =>
            rw [chosen] at next
            change some index.val = some (target - (start + 1)) at next
            have value := Option.some.inj next
            change some (index.val + 1) = some (target - start)
            congr 1
            omega

end

end QuantumAlg.ClassicalRoutines.CounterDispatch
