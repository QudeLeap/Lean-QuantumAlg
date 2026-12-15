/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Cells
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Inputs

/-! # The original native bank's value invariant holds on actual allocated operand cells -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace Cells.Partition Gate.ClassicalMask OrderPreparation.Runtime

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx (width + 1))
    (cells : Cells ctx (bankWorkShapes width)) (distinct : cells.Distinct)

/-- The bank's original order copy writes one of its own allocated scalar cells. -/
lemma bankFromCells_order_key :
    (bankFromCells target cells distinct).order.key ∈ cells.keys := by
  let splitFields := split (bankScalarShapes width) cells
  let first : Fin (bankScalarShapes width).length := ⟨0, (show 0 < 10 from by decide)⟩
  have present := workspaceCells_cellAt_key_mem_keys splitFields.1 first
  exact (split_keys (bankScalarShapes width) cells) ▸
    (List.mem_append_left splitFields.2.keys present)

/-- The actual first four scalar operands and every suffix retain distinct typed storage. -/
lemma bankFromCells_inputLayout :
    (bankFromCells target cells distinct).InputLayout := by
  let block := split (bankScalarShapes width) cells
  let bySuffix := split (suffixShapes width) block.2
  let fields := block.1
  let suffix := bySuffix.1
  let key := fun i : Fin 10 => (cellAt fields
    ⟨i.val, by
      change i.val < 10
      exact i.isLt⟩).ref.key
  have keyMember (i : Fin 10) : key i ∈ fields.keys :=
    workspaceCells_cellAt_key_mem_keys fields ⟨i.val, i.isLt⟩
  have fieldDistinct := (split_distinct (bankScalarShapes width) cells distinct).1
  have keyApart (i j : Fin 10) (different : i ≠ j) : key i ≠ key j := by
    intro same
    apply different
    apply Fin.ext
    exact congrArg Fin.val (workspaceCells_cellAt_key_injective fields fieldDistinct same)
  let suffixKey := fun i : Fin (width + 1) =>
    (refAt (fun _ : Fin (width + 1) => .unsignedWord (width + 1)) suffix i).key
  have suffixDistinct : suffix.Distinct := (split_distinct (suffixShapes width) block.2
    (split_distinct (bankScalarShapes width) cells distinct).2).1
  have suffixInj : Function.Injective suffixKey := by
    intro i j same
    exact workspaceCells_refAt_key_injective _ suffix suffixDistinct same
  have appended : (fields.keys ++ block.2.keys).Nodup := by
    rw [split_keys (bankScalarShapes width) cells]
    exact Cells.workspaceCells_distinct_keys_nodup cells distinct
  have suffixApart (i : Fin (width + 1)) (j : Fin 10) : suffixKey i ≠ key j := by
    intro equal
    have member : suffixKey i ∈ block.2.keys := by
      rw [← split_keys (suffixShapes width) block.2]
      exact List.mem_append_left _ (workspaceCells_refAt_key_mem_keys _ suffix i)
    exact List.disjoint_left.mp (List.disjoint_of_nodup_append appended) (keyMember j)
      (equal ▸ member)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, suffixInj, ?_, ?_, ?_, ?_⟩
  · simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact keyApart 1 0 (by decide)
  · simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact keyApart 2 0 (by decide)
  · simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact keyApart 3 0 (by decide)
  · simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact keyApart 2 1 (by decide)
  · simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact keyApart 3 1 (by decide)
  · simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact keyApart 3 2 (by decide)
  · intro i
    simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact suffixApart i 0
  · intro i
    simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact suffixApart i 1
  · intro i
    simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact suffixApart i 2
  · intro i
    simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exact suffixApart i 3

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
