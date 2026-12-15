/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Invariant

/-! # Values established by the actual four seed-cell writes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open Execution ClassicalRoutines

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

omit [BitWord.Selected model] in
private lemma record_store_of_heq {First Second : Type} (same : First = Second)
    (first : Store ctx × First) (second : Store ctx × Second) (records : HEq first second) :
    first.1 = second.1 := by
  cases same
  exact congrArg Prod.fst (eq_of_heq records)

/-- Transporting a dependent path does not change the actual chronological Store. -/
lemma loadLeafRecord_store (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (output : CWriteRef ctx .bit) (index : Fin 4) (store : Store ctx) :
    (loadLeafRecord (model := model) w input output index store).1 =
      if index.val < 3 then
        if present : index.val < w + 1 then
          store.applyOp (BitWidth.Size.copyOp w input output
            (⟨index.val, present⟩ : Fin (w + 1)).rev)
        else store.applyOp (BitWidth.Size.clearBitOp output)
      else (store.applyOp (BitWidth.Size.clearBitOp output)).applyOp
        (BitWidth.Size.invertFoundOp output) := by
  by_cases small : index.val < 3
  · by_cases present : index.val < w + 1
    · rw [ite_eq_left small, dite_eq_left present]
      let op := BitWidth.Size.copyOp w input output
        (⟨index.val, present⟩ : Fin (w + 1)).rev
      exact record_store_of_heq (by
        simp only [loadLeaf, ite_eq_left small, dite_eq_left present, op])
        (loadLeafRecord (model := model) w input output index store)
        (CounterDispatch.Native.step (model := model) (allowAllocation := false) op store) (by
          simp only [loadLeafRecord, dite_eq_left small, dite_eq_left present,
            eq_mpr_eq_cast, cast_cast]
          exact cast_heq _ _)
    · rw [ite_eq_left small, dite_eq_right present]
      exact record_store_of_heq (by
        simp only [loadLeaf, ite_eq_left small, dite_eq_right present])
        (loadLeafRecord (model := model) w input output index store)
        (CounterDispatch.Native.step (model := model) (allowAllocation := false)
          (BitWidth.Size.clearBitOp output) store) (by
          simp only [loadLeafRecord, dite_eq_left small, dite_eq_right present,
            eq_mpr_eq_cast, cast_cast]
          exact cast_heq _ _)
  · rw [ite_eq_right small]
    let first := CounterDispatch.Native.leaf (model := model) (allowAllocation := false)
      (BitWidth.Size.clearBitOp output)
    let second := CounterDispatch.Native.leaf (model := model) (allowAllocation := false)
      (BitWidth.Size.invertFoundOp output)
    let firstStep := CounterDispatch.Native.step (model := model) (allowAllocation := false)
      (BitWidth.Size.clearBitOp output)
    let secondStep := CounterDispatch.Native.step (model := model) (allowAllocation := false)
      (BitWidth.Size.invertFoundOp output)
    exact record_store_of_heq (by simp only [loadLeaf, ite_eq_right small, first, second])
      (loadLeafRecord (model := model) w input output index store)
      (Circuit.sequenceStoreRecord first second firstStep secondStep store) (by
        simp only [loadLeafRecord, dite_eq_right small, eq_mpr_eq_cast]
        exact cast_heq _ _)

/-- Every unrelated structural read survives each actual write, including the two-write one. -/
lemma loadLeafRecord_preserves_read (w : Nat)
    (input : CInputRef ctx (.unsignedWord (w + 1))) (output : CWriteRef ctx .bit)
    (index : Fin 4) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : output.key ∉ observed.storageKeys) (store : Store ctx) :
    (loadLeafRecord (model := model) w input output index store).1.read observed =
      store.read observed := by
  rw [loadLeafRecord_store]
  split_ifs
  · exact Store.read_applyOp_of_not_mem_storageKeys store _ observed separate
  · exact Store.read_applyOp_of_not_mem_storageKeys store _ observed separate
  · exact (Store.read_applyOp_of_not_mem_storageKeys _ (BitWidth.Size.invertFoundOp output)
      observed separate).trans
        (Store.read_applyOp_of_not_mem_storageKeys store (BitWidth.Size.clearBitOp output)
          observed separate)

/-- Each leaf writes its original low modulus bit or the actual constant one. -/
lemma loadLeafRecord_value (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (output : CWriteRef ctx .bit) (index : Fin 4) (store : Store ctx) :
    ((loadLeafRecord (model := model) w input output index store).1.read
      (BitWidth.Size.readBit output)).toBool =
        if index.val < 3 then (store.read input).toNat.testBit index.val else true := by
  rw [loadLeafRecord_store]
  split_ifs with small present
  · exact copy_lowBit_read (model := model) w input output ⟨index.val, present⟩ store
  · exact (BitWidth.Size.clearBit_read output store).trans
      (absent_lowBit (model := model) w input index.val (Nat.le_of_not_gt present) store).symm
  · exact clear_then_one_read (model := model) output store

/-- Independent actual output cells hold all four values from the same original stored modulus. -/
lemma loadBitsRecord_values (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (outputs : Fin 4 → CWriteRef ctx .bit)
    (distinct : Function.Injective (fun index => (outputs index).key))
    (separate : ∀ index, (outputs index).key ∉ input.storageKeys) (store : Store ctx) :
    (∀ index,
      ((loadBitsRecord (model := model) w input outputs store).1.read
        (BitWidth.Size.readBit (outputs index))).toBool =
          if index.val < 3 then (store.read input).toNat.testBit index.val else true) ∧
    (loadBitsRecord (model := model) w input outputs store).1.read input = store.read input := by
  have result := Circuit.forRangeStoreRecord_invariant 4
    (fun index => loadLeaf (model := model) w input (outputs index) index)
    (fun index => loadLeafRecord (model := model) w input (outputs index) index)
    (fun completed current =>
      (∀ index : Fin 4, index.val < completed →
        (current.read (BitWidth.Size.readBit (outputs index))).toBool =
          if index.val < 3 then (store.read input).toNat.testBit index.val else true) ∧
      current.read input = store.read input)
    (by
      intro index current established
      constructor
      · intro observed earlier
        by_cases same : observed = index
        · subst observed
          exact (loadLeafRecord_value (model := model) w input (outputs index) index current).trans
            (by rw [established.2])
        · have previous : observed.val < index.val := by
            have different : observed.val ≠ index.val := fun equal => same (Fin.ext equal)
            omega
          have unchanged := loadLeafRecord_preserves_read (model := model)
            w input (outputs index) index
            (BitWidth.Size.readBit (outputs observed)) (by
              change (outputs index).key ∉ [(outputs observed).key]
              intro member
              exact same (distinct (List.mem_singleton.mp member)).symm) current
          exact (congrArg CShape.Value.toBool unchanged).trans (established.1 observed previous)
      · exact (loadLeafRecord_preserves_read (model := model) w input (outputs index) index input
          (separate index) current).trans established.2)
    store ⟨fun index impossible => (Nat.not_lt_zero index.val impossible).elim, rfl⟩
  exact ⟨fun index => result.1 index index.isLt, result.2⟩

/-- The same chronological load preserves every caller read outside its four output keys. -/
lemma loadBitsRecord_preserves_read (w : Nat)
    (input : CInputRef ctx (.unsignedWord (w + 1))) (outputs : Fin 4 → CWriteRef ctx .bit)
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : ∀ index, (outputs index).key ∉ observed.storageKeys) (store : Store ctx) :
    (loadBitsRecord (model := model) w input outputs store).1.read observed =
      store.read observed :=
  Circuit.forRangeStoreRecord_invariant 4
    (fun index => loadLeaf (model := model) w input (outputs index) index)
    (fun index => loadLeafRecord (model := model) w input (outputs index) index)
    (fun _ current => current.read observed = store.read observed)
    (fun index current established =>
      (loadLeafRecord_preserves_read (model := model) w input (outputs index) index observed
        (separate index) current).trans established) store rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
