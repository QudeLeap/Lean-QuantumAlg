/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Correctness
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-!
# Actual initialization, exact stored index and complete post-child cleanup

Cleanup applies to an arbitrary incoming CQ state after the selected quantum
child. It does not assume the child has been evaluated classically, nor that
the original caller scratch was initially zero. Both actual output cells are
cleared and their real output history is retained before a lexical pop.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

def initializationStep (counter : CWriteRef ctx (.unsignedWord width))
    (test : CWriteRef ctx .bit) : Store ctx →
      Store ctx × (initialization (model := model) counter test).Path :=
  Circuit.sequenceStoreRecord
    (Native.leaf (model := model) (allowAllocation := false) (clearWordOp counter))
    (Native.leaf (clearBitOp test))
    (Native.step (model := model) (allowAllocation := false) (clearWordOp counter))
    (Native.step (model := model) (allowAllocation := false) (clearBitOp test))

def cleanupStep (counter : CWriteRef ctx (.unsignedWord width))
    (test : CWriteRef ctx .bit) : Store ctx →
      Store ctx × (cleanup (model := model) counter test).Path :=
  Circuit.sequenceStoreRecord
    (Native.leaf (model := model) (allowAllocation := false) (clearBitOp test))
    (Native.leaf (clearWordOp counter))
    (Native.step (model := model) (allowAllocation := false) (clearBitOp test))
    (Native.step (model := model) (allowAllocation := false) (clearWordOp counter))

lemma initialization_counter (counter : CWriteRef ctx (.unsignedWord width))
    (test : CWriteRef ctx .bit) (different : counter.key ≠ test.key) (store : Store ctx) :
    ((initializationStep (model := model) counter test store).1.read (readWord counter)) =
      CShape.wordOfNat width 0 := by
  change ((store.applyOp (clearWordOp counter)).applyOp (clearBitOp test)).read
    (readWord counter) = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (clearBitOp test) _ (by
    change test.key ∉ [counter.key]
    simpa only [List.mem_singleton] using different.symm)]
  exact clearWord_read counter store

lemma initialization_tag (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (store : Store ctx) :
    (initializationStep (model := model) counter test store).1.read tag = store.read tag := by
  change ((store.applyOp (clearWordOp counter)).applyOp (clearBitOp test)).read tag = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (clearBitOp test) tag separate.test_tag,
    Store.read_applyOp_of_not_mem_storageKeys _ (clearWordOp counter) tag separate.counter_tag]

lemma cleanup_counter (counter : CWriteRef ctx (.unsignedWord width))
    (test : CWriteRef ctx .bit) (store : Store ctx) :
    ((cleanupStep (model := model) counter test store).1.read (readWord counter)) =
      CShape.wordOfNat width 0 := by
  change ((store.applyOp (clearBitOp test)).applyOp (clearWordOp counter)).read
    (readWord counter) = _
  exact clearWord_read counter (store.applyOp (clearBitOp test))

lemma cleanup_test (counter : CWriteRef ctx (.unsignedWord width))
    (test : CWriteRef ctx .bit) (different : counter.key ≠ test.key) (store : Store ctx) :
    ((cleanupStep (model := model) counter test store).1.read (readBit test)).toBool = false := by
  change (((store.applyOp (clearBitOp test)).applyOp (clearWordOp counter)).read
    (readBit test)).toBool = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (clearWordOp counter) _ (by
    change counter.key ∉ [test.key]
    simpa only [List.mem_singleton] using different)]
  exact clearBit_read test store

/-- The actual initialized native prefix selects the fixed zero-through-limit arm for its tag. -/
lemma code_index (limit : Nat) (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (fits : limit < 2 ^ width)
    (arms : Fin (limit + 1) → Circuit model ctx ctx false) (store : Store ctx)
    (bounded : (store.read tag).toNat ≤ limit) :
    (selectionIndex (selectRecord (model := model) tag counter test (List.ofFn arms)
      (initializationStep (model := model) counter test store).1)).map Fin.val =
        some (store.read tag).toNat := by
  have tagValue := initialization_tag tag counter test separate store
  have counterValue := initialization_counter counter test separate.counter_test store
  have selected := selectRecord_index tag counter test separate (store.read tag).toNat
    (by omega) (List.ofFn arms) (initializationStep (model := model) counter test store).1
    0 (congrArg CShape.Value.toNat tagValue) (by
      rw [counterValue]
      simp only [CShape.Value.toNat, CShape.wordOfNat, Nat.zero_mod])
    (Nat.zero_le _) (by simpa only [List.length_ofFn, Nat.sub_zero] using Nat.lt_succ_of_le bounded)
  simpa only [Nat.sub_zero] using selected

lemma initialization_execute (counter : CWriteRef ctx (.unsignedWord width))
    (test : CWriteRef ctx .bit) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (initialization (model := model) counter test).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := initializationStep (model := model) counter test entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (Native.leaf (model := model) (allowAllocation := false) (clearWordOp counter))
    (Native.leaf (clearBitOp test)) environment
    (Native.step (model := model) (allowAllocation := false) (clearWordOp counter))
    (Native.step (model := model) (allowAllocation := false) (clearBitOp test))
    (fun reference _ _ incoming => Native.leaf_execute (model := model)
      (allowAllocation := false) (clearWordOp counter) environment reference incoming)
    (fun reference _ _ incoming => Native.leaf_execute (model := model)
      (allowAllocation := false) (clearBitOp test) environment reference incoming) Reference state

/-- After any real quantum child, cleanup keeps the full reference, hidden state and old history. -/
lemma cleanup_execute (counter : CWriteRef ctx (.unsignedWord width))
    (test : CWriteRef ctx .bit) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (cleanup (model := model) counter test).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := cleanupStep (model := model) counter test entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (Native.leaf (model := model) (allowAllocation := false) (clearBitOp test))
    (Native.leaf (clearWordOp counter)) environment
    (Native.step (model := model) (allowAllocation := false) (clearBitOp test))
    (Native.step (model := model) (allowAllocation := false) (clearWordOp counter))
    (fun reference _ _ incoming => Native.leaf_execute (model := model)
      (allowAllocation := false) (clearBitOp test) environment reference incoming)
    (fun reference _ _ incoming => Native.leaf_execute (model := model)
      (allowAllocation := false) (clearWordOp counter) environment reference incoming)
    Reference state

end

end QuantumAlg.ClassicalRoutines.CounterDispatch
