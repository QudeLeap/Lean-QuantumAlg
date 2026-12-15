/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan.Record
import all QuantumAlg.Core.Execution.Store.Read
import Mathlib.Data.Nat.Bitwise

/-! # Exact paid suffix values on the original order word
A later destination cannot overwrite a different suffix. Every full stored
word therefore gives the corresponding division of the original borrowed input.
-/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {capacity slots : Nat} (suffix : Fin (slots + 1) → CWriteRef ctx (.unsignedWord capacity))
    (distinct : Function.Injective (fun i => (suffix i).key))

include distinct in
private lemma suffixSteps_value (count : Nat) (fits : count ≤ slots)
    (store : Store ctx) (index : Fin (slots + 1)) (before : index.val ≤ count) :
    (((suffixStepsRecord (model := model) suffix count fits store).1).read
      (readWord (suffix index))).toNat =
      (store.read (readWord (suffix 0))).toNat / 2 ^ index.val := by
  induction count generalizing index with
  | zero =>
      have same : index = 0 := by
        apply Fin.ext
        simpa using Nat.eq_zero_of_le_zero before
      subst index
      simp [suffixStepsRecord, suffixStepsRecordWith]
  | succ count ih =>
      let next : Fin (slots + 1) := ⟨count + 1, by omega⟩
      let previous : Fin (slots + 1) := ⟨count, by omega⟩
      let prefixStore := (suffixStepsRecord (model := model) suffix count (by omega) store).1
      change ((prefixStore.applyOp (advanceSuffix (suffix previous) (suffix next))).read
        (readWord (suffix index))).toNat = _
      by_cases last : index = next
      · rw [last, advanceSuffix_value]
        have readPrevious := ih (by omega) previous (by rfl)
        change (prefixStore.read (readWord (suffix previous))).toNat = _ at readPrevious
        rw [readPrevious, Nat.div_div_eq_div_mul, pow_succ]
      · have different : (suffix next).key ≠ (suffix index).key :=
          fun same => last (distinct same).symm
        rw [Store.read_applyOp_of_not_mem_storageKeys prefixStore
          (advanceSuffix (suffix previous) (suffix next)) _ (by
            simpa only [advanceSuffix, ClassicalOp.outputRef, readWord, CInputRef.storageKeys,
              List.mem_singleton] using different)]
        exact ih (by omega) index (by
          have notNext : index.val ≠ count + 1 := fun h => last (Fin.ext h)
          omega)

include distinct in
/-- The same paid scan supplies the original order shifted by the requested slot. -/
lemma suffixScan_value (order : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) (index : Fin (slots + 1)) :
    (((suffixScanRecord (model := model) suffix order store).1).read
      (readWord (suffix index))).toNat = (store.read order).toNat >>> index.val := by
  change (((suffixStepsRecord (model := model) suffix slots le_rfl
    (store.applyOp (loadSuffix order (suffix 0)))).1).read (readWord (suffix index))).toNat = _
  rw [suffixSteps_value suffix distinct slots le_rfl _ _ (by omega), loadSuffix_value,
    Nat.shiftRight_eq_div_pow]

private lemma suffixSteps_preserves {shape : CShape} (input : CInputRef ctx shape)
    (fresh : ∀ index, (suffix index).key ∉ input.storageKeys)
    (count : Nat) (fits : count ≤ slots) (store : Store ctx) :
    (suffixStepsRecord (model := model) suffix count fits store).1.read input =
      store.read input := by
  induction count with
  | zero => rfl
  | succ count ih =>
      let previous : Fin (slots + 1) := ⟨count, by omega⟩
      let next : Fin (slots + 1) := ⟨count + 1, by omega⟩
      let incoming := (suffixStepsRecord (model := model) suffix count (by omega) store).1
      change (incoming.applyOp (advanceSuffix (suffix previous) (suffix next))).read input = _
      rw [Store.read_applyOp_of_not_mem_storageKeys incoming
        (advanceSuffix (suffix previous) (suffix next)) input
        (by simpa only [advanceSuffix, ClassicalOp.outputRef] using fresh next)]
      exact ih (by omega)

/-- Copying and shifting preserve every observation outside the actual suffix cells. -/
lemma suffixScan_preserves (order : CInputRef ctx (.unsignedWord capacity))
    {shape : CShape} (input : CInputRef ctx shape)
    (fresh : ∀ index, (suffix index).key ∉ input.storageKeys) (store : Store ctx) :
    (suffixScanRecord (model := model) suffix order store).1.read input = store.read input := by
  let copied := store.applyOp (loadSuffix order (suffix 0))
  change (suffixStepsRecord (model := model) suffix slots le_rfl copied).1.read input = _
  rw [suffixSteps_preserves suffix input fresh slots le_rfl copied]
  exact Store.read_applyOp_of_not_mem_storageKeys store (loadSuffix order (suffix 0)) input
    (by simpa only [loadSuffix, ClassicalOp.outputRef] using fresh 0)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
