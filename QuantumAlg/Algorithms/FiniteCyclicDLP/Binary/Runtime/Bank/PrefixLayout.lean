/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.CellLayout
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX.Values

/-! # Every actual prefix flag is separated from the operands and from other Hadamard flags -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace Cells.Partition Gate.ClassicalMask OrderPreparation.Runtime

noncomputable section

private lemma ordered_key_separation {first second : List StorageKey} {a b : StorageKey}
    (allKeys : (first ++ second).Nodup) (before : a ∈ first) (after : b ∈ second) : a ≠ b := by
  intro equal
  exact List.disjoint_left.mp (List.disjoint_of_nodup_append allKeys) before (equal.symm ▸ after)

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx (width + 1))
    (cells : Cells ctx (bankWorkShapes width)) (distinct : cells.Distinct)

/-- All read/write separations required by the original prefix and gap proofs follow from the
actual workspace package's distinct keys. -/
lemma bankFromCells_prefixLayout : (bankFromCells target cells distinct).PrefixLayout := by
  let scalarSplit := split (bankScalarShapes width) cells
  let suffixSplit := split (suffixShapes width) scalarSplit.2
  let hSplit := split (copyShapes (width + 1)) suffixSplit.2
  let flagsSplit := split (copyShapes (width + 1)) hSplit.2
  let field := scalarSplit.1
  let suffix := suffixSplit.1
  let hFlags := hSplit.1
  let invFlags := flagsSplit.1
  let xFlags := flagsSplit.2
  let scalarKey := fun i : Fin 10 => (cellAt field ⟨i.val, i.isLt⟩).ref.key
  let suffixKey := fun i : Fin (width + 1) =>
    (refAt (fun _ : Fin (width + 1) => .unsignedWord (width + 1)) suffix i).key
  let hKey := fun i : Fin (width + 1) => (workspaceBit hFlags i).key
  let invKey := fun i : Fin (width + 1) => (workspaceBit invFlags i).key
  let xKey := fun i : Fin (width + 1) => (workspaceBit xFlags i).key
  have complete : (field.keys ++
      (suffix.keys ++ (hFlags.keys ++ (invFlags.keys ++ xFlags.keys)))).Nodup := by
    rw [split_keys (copyShapes (width + 1)) hSplit.2,
      split_keys (copyShapes (width + 1)) suffixSplit.2,
      split_keys (suffixShapes width) scalarSplit.2,
      split_keys (bankScalarShapes width) cells]
    exact Cells.workspaceCells_distinct_keys_nodup cells distinct
  have fieldDistinct := (split_distinct (bankScalarShapes width) cells distinct).1
  have hDistinct := (split_distinct (copyShapes (width + 1)) suffixSplit.2
    (split_distinct (suffixShapes width) scalarSplit.2
      (split_distinct (bankScalarShapes width) cells distinct).2).2).1
  have fieldMember (i : Fin 10) : scalarKey i ∈ field.keys :=
    workspaceCells_cellAt_key_mem_keys field ⟨i.val, i.isLt⟩
  have suffixMember (i : Fin (width + 1)) : suffixKey i ∈ suffix.keys :=
    workspaceCells_refAt_key_mem_keys _ suffix i
  have hMember (i : Fin (width + 1)) : hKey i ∈ hFlags.keys :=
    workspaceCells_refAt_key_mem_keys _ hFlags i
  have invMember (i : Fin (width + 1)) : invKey i ∈ invFlags.keys :=
    workspaceCells_refAt_key_mem_keys _ invFlags i
  have xMember (i : Fin (width + 1)) : xKey i ∈ xFlags.keys :=
    workspaceCells_refAt_key_mem_keys _ xFlags i
  have fieldApart (i j : Fin 10) (different : i ≠ j) : scalarKey i ≠ scalarKey j := by
    intro same
    apply different
    apply Fin.ext
    exact congrArg Fin.val (workspaceCells_cellAt_key_injective field fieldDistinct same)
  have suffixApart (i : Fin 10) (j : Fin (width + 1)) : scalarKey i ≠ suffixKey j :=
    ordered_key_separation complete (fieldMember i) (List.mem_append_left _ (suffixMember j))
  have hApart (i j : Fin (width + 1)) (different : i ≠ j) : hKey i ≠ hKey j :=
    fun same => different (workspaceCells_refAt_key_injective _ hFlags hDistinct same)
  have flagKeys (key : StorageKey) (member : key ∈ hFlags.keys ++ (invFlags.keys ++ xFlags.keys))
      (i : Fin 10) : key ≠ scalarKey i :=
    (ordered_key_separation complete (fieldMember i) (List.mem_append_right _ member)).symm
  have flagSuffix (key : StorageKey) (member : key ∈ hFlags.keys ++ (invFlags.keys ++ xFlags.keys))
      (i : Fin (width + 1)) : key ≠ suffixKey i :=
    (ordered_key_separation complete.of_append_right (suffixMember i) member).symm
  have invLeaves (i : Fin (width + 1)) : invKey i ∈ hFlags.keys ++ (invFlags.keys ++ xFlags.keys) :=
    List.mem_append_right _ (List.mem_append_left _ (invMember i))
  have xLeaves (i : Fin (width + 1)) : xKey i ∈ hFlags.keys ++ (invFlags.keys ++ xFlags.keys) :=
    List.mem_append_right _ (List.mem_append_right _ (xMember i))
  have hLeaves (i : Fin (width + 1)) : hKey i ∈ hFlags.keys ++ (invFlags.keys ++ xFlags.keys) :=
    List.mem_append_left _ (hMember i)
  have flagsField (i : Fin (width + 1)) (j : Fin 10) :
      invKey i ≠ scalarKey j ∧ xKey i ≠ scalarKey j ∧ hKey i ≠ scalarKey j :=
    ⟨flagKeys _ (invLeaves i) j, flagKeys _ (xLeaves i) j, flagKeys _ (hLeaves i) j⟩
  let bank := bankFromCells target cells distinct
  have orderSafe : bank.scratch.FreshFor (readWord bank.order) := by
    constructor <;> simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exacts [fieldApart 4 0 (by decide), fieldApart 5 0 (by decide), fieldApart 6 0 (by decide),
      fieldApart 7 0 (by decide), fieldApart 8 0 (by decide), fieldApart 9 0 (by decide)]
  have zeroSafe : bank.scratch.FreshFor (readWord bank.zero) := by
    constructor <;> simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exacts [fieldApart 4 1 (by decide), fieldApart 5 1 (by decide), fieldApart 6 1 (by decide),
      fieldApart 7 1 (by decide), fieldApart 8 1 (by decide), fieldApart 9 1 (by decide)]
  have oneSafe : bank.scratch.FreshFor (readWord bank.one) := by
    constructor <;> simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exacts [fieldApart 4 2 (by decide), fieldApart 5 2 (by decide), fieldApart 6 2 (by decide),
      fieldApart 7 2 (by decide), fieldApart 8 2 (by decide), fieldApart 9 2 (by decide)]
  have bitSafe : bank.scratch.FreshFor (readWord bank.oneBit) := by
    constructor <;> simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exacts [fieldApart 4 3 (by decide), fieldApart 5 3 (by decide), fieldApart 6 3 (by decide),
      fieldApart 7 3 (by decide), fieldApart 8 3 (by decide), fieldApart 9 3 (by decide)]
  have suffixSafe (i : Fin (width + 1)) :
      bank.scratch.FreshFor (readWord (bank.suffix i)) := by
    constructor <;> simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    exacts [suffixApart 4 i, suffixApart 5 i, suffixApart 6 i, suffixApart 7 i,
      suffixApart 8 i, suffixApart 9 i]
  have arithmetic : SlotOperandLayout bank.scratch (readWord bank.order) (readWord bank.zero)
      (readWord bank.one) bank.suffix (readWord bank.oneBit) := by
    refine ⟨orderSafe, zeroSafe, oneSafe, bitSafe, suffixSafe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [upperChoice, firstChoice, CInputRef.storageKeys, List.mem_singleton]
    exacts [fieldApart 4 9 (by decide), fieldApart 5 9 (by decide), fieldApart 6 9 (by decide),
      fieldApart 4 7 (by decide), fieldApart 5 7 (by decide), fieldApart 6 7 (by decide),
      fieldApart 8 7 (by decide), fieldApart 9 7 (by decide)]
  have writesAway (i : Fin (width + 1)) {shape : CShape} (observed : CWriteRef ctx shape)
      (apart : invKey i ≠ observed.key ∧ xKey i ≠ observed.key ∧ hKey i ≠ observed.key) :
      (bank.prefixFlags i).WritesAway (.storage observed.toCStorageRef) := by
    constructor
    · simp only [CInputRef.storageKeys, List.mem_singleton]
      exact apart.1
    · simp only [CInputRef.storageKeys, List.mem_singleton]
      exact apart.2.1
    · simp only [CInputRef.storageKeys, List.mem_singleton]
      exact apart.2.2
  refine ⟨arithmetic, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact writesAway i bank.order (flagsField i 0)
  · intro i
    exact writesAway i bank.zero (flagsField i 1)
  · intro i
    exact writesAway i bank.one (flagsField i 2)
  · intro i
    exact writesAway i bank.oneBit (flagsField i 3)
  · intro i j
    exact writesAway i (bank.suffix j)
      ⟨flagSuffix _ (invLeaves i) j, flagSuffix _ (xLeaves i) j, flagSuffix _ (hLeaves i) j⟩
  · intro i
    constructor <;> simp only [readBit, CInputRef.storageKeys, List.mem_singleton]
    exacts [(flagKeys _ (hLeaves i) 4).symm, (flagKeys _ (hLeaves i) 5).symm,
      (flagKeys _ (hLeaves i) 6).symm, (flagKeys _ (hLeaves i) 7).symm,
      (flagKeys _ (hLeaves i) 8).symm, (flagKeys _ (hLeaves i) 9).symm]
  · intro i j different
    exact writesAway i (bank.prefixFlags j).h
      ⟨(ordered_key_separation complete.of_append_right.of_append_right (hMember j)
        (List.mem_append_left _ (invMember i))).symm,
       (ordered_key_separation complete.of_append_right.of_append_right (hMember j)
         (List.mem_append_right _ (xMember i))).symm, hApart i j different⟩
  · intro i
    constructor <;> simp only [firstChoice, upperChoice, readBit, CInputRef.storageKeys,
      List.mem_singleton]
    exacts [flagKeys _ (invLeaves i) 7, flagKeys _ (invLeaves i) 9,
      flagKeys _ (xLeaves i) 7, flagKeys _ (xLeaves i) 9,
      ordered_key_separation complete.of_append_right.of_append_right.of_append_right
        (invMember i) (xMember i),
      ordered_key_separation complete.of_append_right.of_append_right (hMember i)
        (List.mem_append_right _ (xMember i))]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
