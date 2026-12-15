/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Stable
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Value

/-! # Both caller outputs of the original per-bit traversal, including shared destinations -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum}

private abbrev Pair (ctx : RuntimeCtx .quantum) := CInputRef ctx .bit × CInputRef ctx .bit

lemma eq_bit {stored : CShape.Value .bit} {bit : Bool} (same : stored.toBool = bit) :
    stored = .bit bit := by
  rw [← same]
  cases stored
  rfl

private lemma stable_step (parity temporary : CWriteRef ctx .bit)
    (step pair : Pair ctx) (stable : Stable pair) (store : Store ctx) :
    (stepStore parity temporary step store).read pair.1 = store.read pair.1 ∧
    (stepStore parity temporary step store).read pair.2 = store.read pair.2 := by
  unfold stepStore Store.applyOp
  exact ⟨(stable _ _ _).1.trans (stable _ _ _).1, (stable _ _ _).2.trans (stable _ _ _).2⟩

variable (parity temporary : CWriteRef ctx .bit)

private lemma stable_fold_parity (different : parity.key ≠ temporary.key)
    (pairs : List (Pair ctx)) (stable : ∀ pair ∈ pairs, Stable pair) (store : Store ctx) :
    ((foldStore parity temporary pairs store).read (.storage parity.toCStorageRef)).toBool =
      ((store.read (.storage parity.toCStorageRef)).toBool ^^ value pairs store) := by
  induction pairs generalizing store with
  | nil => simp only [foldStore, value, List.foldr_nil, Bool.xor_false]
  | cons pair rest ih =>
    rw [foldStore, ih (fun input member => stable input (List.mem_cons_of_mem _ member)),
      stepStore_parity parity temporary different]
    have same : value rest (stepStore parity temporary pair store) = value rest store :=
      value_congr _ _ _ (fun input member =>
        stable_step _ _ _ _ (stable input (List.mem_cons_of_mem _ member)) _)
    rw [same]
    exact Bool.xor_assoc _ _ _

private lemma alias_fold_parity (same : parity.key = temporary.key)
    (pairs : List (Pair ctx)) (store : Store ctx)
    (cleared : (store.read (.storage parity.toCStorageRef)).toBool = false) :
    ((foldStore parity temporary pairs store).read (.storage parity.toCStorageRef)).toBool =
      false := by
  induction pairs generalizing store with
  | nil => exact cleared
  | cons pair rest ih =>
    apply ih
    rw [stepStore, xorOp_read, CStorageRef.storageRef_eq_of_key parity.toCStorageRef
      temporary.toCStorageRef same, Bool.xor_self]

lemma original_output (pairs : List (Pair ctx)) (stable : ∀ pair ∈ pairs, Stable pair)
    (store : Store ctx) :
    (storeStep parity temporary pairs store).read (.storage parity.toCStorageRef) =
      .bit (if parity.key = temporary.key then false else value pairs store) := by
  apply eq_bit
  by_cases same : parity.key = temporary.key
  · rw [ite_eq_left same]
    exact alias_fold_parity parity temporary same pairs _ (MaskParity.clearOp_read parity store)
  · rw [ite_eq_right same, storeStep, stable_fold_parity parity temporary same pairs stable,
      MaskParity.clearOp_read, Bool.false_xor]
    exact value_congr _ _ _ (fun pair member => stable pair member _ _ _)

private lemma last_and (different : parity.key ≠ temporary.key)
    (prior : List (Pair ctx)) (last : Pair ctx) (stable : Stable last) (store : Store ctx) :
    ((foldStore parity temporary (prior ++ [last]) store).read
      (.storage temporary.toCStorageRef)).toBool =
        ((store.read last.1).toBool && (store.read last.2).toBool) := by
  induction prior generalizing store with
  | nil =>
    rw [List.nil_append, foldStore, foldStore, stepStore]
    rw [Store.read_applyOp_of_not_mem_storageKeys _ (MaskParity.xorOp parity
      (.storage temporary.toCStorageRef)) (.storage temporary.toCStorageRef) (by
        change parity.key ∉ [temporary.key]
        simpa only [List.mem_singleton] using different)]
    exact andOp_read _ _ _
  | cons input rest ih =>
    have retained := stable_step parity temporary input last stable store
    rw [List.cons_append, foldStore, ih, retained.1, retained.2]

variable {extra : Nat} (table : CInputRef ctx (.unsignedWord (extra + 3)))
  (measured : CInputRef ctx (.bits (extra + 3)))
  (store : Store ctx)

private lemma original_temporary (different : parity.key ≠ temporary.key) :
    (storeStep parity temporary (inputs table measured) store).read
      (.storage temporary.toCStorageRef) =
        .bit (((store.read table).toNat &&& maskValue measured store).testBit (extra + 2)) := by
  let last : Pair ctx := (wordBit table (Fin.last (extra + 2)),
    .bitsGet measured (Fin.last (extra + 2)))
  have stable := inputs_stable table measured last (List.mem_ofFn.mpr ⟨(Fin.last (extra + 2)), rfl⟩)
  have split : ∃ prior, inputs table measured = prior ++ [last] := by
    unfold inputs
    rw [List.ofFn_succ_last (n := extra + 2)]
    exact ⟨_, rfl⟩
  obtain ⟨prior, split⟩ := split
  apply eq_bit
  rw [storeStep, split, last_and parity temporary different prior last stable]
  have same := stable store (MaskParity.clearOp parity).outputRef
    ((MaskParity.clearOp parity).eval (store.read (MaskParity.clearOp parity).inputRef))
  rw [Store.applyOp, same.1, same.2, Nat.testBit_and]
  exact congrArg₂ Bool.and (wordBit_read table (Fin.last (extra + 2)) store)
    (maskValue_bit measured store (Fin.last (extra + 2))).symm

/-- The two writes describe the entire original store, with no separation assumption. -/
lemma original_store :
    storeStep parity temporary (inputs table measured) store =
      (store.write temporary
        (.bit (((store.read table).toNat &&& maskValue measured store).testBit (extra + 2)))).write
          parity
          (.bit (if parity.key = temporary.key then false
            else value (inputs table measured) store)) := by
  apply Store.store_eq_write_of_read_frame
  · exact original_output _ _ _ (inputs_stable _ _) _
  intro shape other outside
  by_cases same : temporary.key = other.key
  · have shapes := CStorageRef.storageRef_shape_eq_of_key temporary.toCStorageRef other same
    cases shapes
    have refs := CStorageRef.storageRef_eq_of_key temporary.toCStorageRef other same
    cases refs
    rw [Store.read_write_same]
    exact original_temporary parity temporary table measured store outside
  · rw [Store.read_write_other _ _ _ _ same]
    exact storeStep_read_other parity temporary _ (.storage other)
      (by simpa only [CInputRef.storageKeys, List.mem_singleton] using outside)
      (by simpa only [CInputRef.storageKeys, List.mem_singleton] using same) store

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word
