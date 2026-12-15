/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Circuit
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Core.Execution.Borrowed.Classical
import all QuantumAlg.Core.Execution.Context.Embedding.Borrowed.Classical

/-! # Exact actual counter, equality and cleanup readouts -/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch

open Execution

private lemma word_xor_zero {width : Nat} (value : CShape.Value (.unsignedWord width)) :
    Resource.WordBinaryOpcode.eval .bitXor width (.product value value) =
      CShape.wordOfNat width 0 := by
  cases value with
  | unsignedWord value =>
      change CShape.wordOfNat width (value.val ^^^ value.val) = _
      rw [Nat.xor_self]

private lemma bit_xor_zero (value : CShape.Value .bit) :
    (Resource.BitOpcode.eval .xor (.product value value)).toBool = false := by
  cases value with
  | bit value => exact Bool.xor_self value

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

lemma clearWord_read (counter : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    (store.applyOp (clearWordOp counter)).read (readWord counter) = CShape.wordOfNat width 0 := by
  have actual := Store.read_applyOp_output store (clearWordOp counter)
  change (store.applyOp (clearWordOp counter)).read (readWord counter) =
    Resource.WordBinaryOpcode.eval .bitXor width
      (.product (store.read (readWord counter)) (store.read (readWord counter))) at actual
  exact actual.trans (word_xor_zero (store.read (readWord counter)))

lemma clearBit_read (test : CWriteRef ctx .bit) (store : Store ctx) :
    ((store.applyOp (clearBitOp test)).read (readBit test)).toBool = false := by
  have actual := congrArg CShape.Value.toBool
    (Store.read_applyOp_output store (clearBitOp test))
  change _ = (Resource.BitOpcode.eval .xor
    (.product (store.read (readBit test)) (store.read (readBit test)))).toBool at actual
  exact actual.trans (bit_xor_zero (store.read (readBit test)))

lemma compare_read (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (store : Store ctx) :
    ((store.applyOp (compareOp tag counter test)).read (readBit test)).toBool =
      decide ((store.read tag).toNat = (store.read (readWord counter)).toNat) := by
  have actual := congrArg CShape.Value.toBool
    (Store.read_applyOp_output store (compareOp tag counter test))
  exact actual

lemma increment_read (counter : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    ((store.applyOp (incrementOp counter)).read (readWord counter)).toNat =
      ((store.read (readWord counter)).toNat + 1) % 2 ^ width := by
  have actual := congrArg CShape.Value.toNat
    (Store.read_applyOp_output store (incrementOp counter))
  exact actual

/-- This source stability follows from the actual writable-role rule of the native operation. -/
lemma native_borrowed_source {input output : CShape} (op : ClassicalOp input output ctx ctx)
    {shape : CShape} (source : CStorageRef ctx shape) (borrowed : source.role = .borrowedInput)
    (store : Store ctx) :
    (store.applyOp op).read (.storage source) = store.read (.storage source) :=
  Store.store_borrowed_read_eq_of_label _ _
    (Store.readBorrowedClassical_applyOp store op) source borrowed

end QuantumAlg.ClassicalRoutines.CounterDispatch
