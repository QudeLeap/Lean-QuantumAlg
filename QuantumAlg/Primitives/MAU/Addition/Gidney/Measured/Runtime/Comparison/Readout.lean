/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Preparation
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Actual prepared comparison readouts

The readout facts follow from the three real native writes. The two scratch
keys must be separated from the source and each other; ordinary lexical
allocation supplies those structural facts. No threshold bound or nonzero
assumption is needed, including for a zero-width classical word.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison

noncomputable section

open Execution

variable {width : Nat} {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The actual first write clears its existing destination. -/
def clearedStore (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) : Store ctx :=
  store.applyOp (clearOp threshold negative)

/-- The actual equality reads the original source and that same written zero. -/
def testedStore (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (store : Store ctx) : Store ctx :=
  (clearedStore threshold negative store).applyOp (zeroOp threshold negative isZero)

/-- The actual final subtraction overwrites the same scratch word with the negative threshold. -/
def preparedStore (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (store : Store ctx) : Store ctx :=
  (testedStore threshold negative isZero store).applyOp (negateOp threshold negative)

/-- The proved execution record returns exactly these three chronological native writes. -/
lemma prepareRecord_store (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (store : Store ctx) :
    (prepareRecord (oracles := oracles) (services := services)
      threshold negative isZero store).1 = preparedStore threshold negative isZero store := rfl

private lemma subtract_self (value : CShape.Word width) :
    CShape.wordSub width value value = CShape.wordOfNat width 0 := by
  cases value with
  | unsignedWord actual =>
      apply congrArg CShape.Value.unsignedWord
      apply Fin.ext
      change (actual.val + 2 ^ width - actual.val) % 2 ^ width = 0 % 2 ^ width
      have cancel : actual.val + 2 ^ width - actual.val = 2 ^ width := by omega
      rw [cancel, Nat.mod_self, Nat.zero_mod]

/-- The first paid subtraction establishes actual zero, independently of the previous scratch value.
-/
lemma clearedStore_zero (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    (clearedStore threshold negative store).read (preparedRead negative) =
      CShape.wordOfNat width 0 := by
  change (store.applyOp (clearOp threshold negative)).read
    (.storage (clearOp threshold negative).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  exact subtract_self (store.read threshold)

/-- Neither prepared scratch write changes any structural source occurrence. -/
lemma testedStore_source (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (sourceWord : negative.key ∉ threshold.storageKeys)
    (sourceFlag : isZero.key ∉ threshold.storageKeys) (store : Store ctx) :
    (testedStore threshold negative isZero store).read threshold = store.read threshold := by
  rw [testedStore, Store.read_applyOp_of_not_mem_storageKeys _ _ _ sourceFlag,
    clearedStore, Store.read_applyOp_of_not_mem_storageKeys _ _ _ sourceWord]

/-- Testing the zero word retains that exact word in the separately addressed scratch cell. -/
lemma testedStore_zero (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (separate : negative.key ≠ isZero.key) (store : Store ctx) :
    (testedStore threshold negative isZero store).read (preparedRead negative) =
      CShape.wordOfNat width 0 := by
  change ((clearedStore threshold negative store).write isZero _).read
    (.storage negative.toCStorageRef) = _
  rw [Store.read_write_other _ _ _ _ separate.symm]
  exact clearedStore_zero threshold negative store

/-- The actual equality result is exactly the zero test of the original complete source word. -/
lemma testedStore_flag (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (sourceWord : negative.key ∉ threshold.storageKeys) (store : Store ctx) :
    (testedStore threshold negative isZero store).read (.storage isZero.toCStorageRef) =
      .bit (decide ((storedWord threshold store) = 0)) := by
  change ((clearedStore threshold negative store).applyOp
    (zeroOp threshold negative isZero)).read
      (.storage (zeroOp threshold negative isZero).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  change CShape.Value.bit (decide
    (((clearedStore threshold negative store).read threshold).toNat =
      ((clearedStore threshold negative store).read (preparedRead negative)).toNat)) = _
  rw [clearedStore_zero]
  change CShape.Value.bit (decide
    (((clearedStore threshold negative store).read threshold).toNat = 0 % 2 ^ width)) = _
  rw [Nat.zero_mod]
  have retained := Store.read_applyOp_of_not_mem_storageKeys store
    (clearOp threshold negative) threshold sourceWord
  change (clearedStore threshold negative store).read threshold = store.read threshold at retained
  rw [retained]
  cases actual : store.read threshold with
  | unsignedWord value =>
      simp only [storedWord, actual]
      have equivalent : value.val = 0 ↔ BitVec.ofFin value = 0 := by
        exact (BitVec.toNat_inj (x := BitVec.ofFin value)
          (y := BitVec.ofNat width 0))
      change CShape.Value.bit (decide (value.val = 0)) =
        CShape.Value.bit (decide (BitVec.ofFin value = 0))
      apply congrArg CShape.Value.bit
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using equivalent)

/-- The final actual word is the two's-complement negative of the original source value. -/
lemma preparedStore_negative (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (sourceWord : negative.key ∉ threshold.storageKeys)
    (sourceFlag : isZero.key ∉ threshold.storageKeys)
    (separate : negative.key ≠ isZero.key) (store : Store ctx) :
    storedWord (preparedRead negative) (preparedStore threshold negative isZero store) =
      -storedWord threshold store := by
  have read : (preparedStore threshold negative isZero store).read (preparedRead negative) =
      CShape.wordSub width (CShape.wordOfNat width 0) (store.read threshold) := by
    change ((testedStore threshold negative isZero store).applyOp
      (negateOp threshold negative)).read
        (.storage (negateOp threshold negative).outputRef.toCStorageRef) = _
    rw [Store.read_applyOp_output]
    change CShape.wordSub width
      ((testedStore threshold negative isZero store).read (preparedRead negative))
      ((testedStore threshold negative isZero store).read threshold) = _
    rw [testedStore_zero threshold negative isZero separate,
      testedStore_source threshold negative isZero sourceWord sourceFlag]
  unfold storedWord
  rw [read]
  cases store.read threshold with
  | unsignedWord value =>
      apply BitVec.eq_of_toNat_eq
      change (0 + 2 ^ width - value.val) % 2 ^ width = (-BitVec.ofFin value).toNat
      have represented : (BitVec.ofFin value).toNat = value.val := rfl
      rw [BitVec.toNat_neg, represented, Nat.zero_add]

/-- The final native subtraction preserves the actually tested flag at its separate key. -/
lemma preparedStore_flag (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (sourceWord : negative.key ∉ threshold.storageKeys)
    (separate : negative.key ≠ isZero.key) (store : Store ctx) :
    ((preparedStore threshold negative isZero store).read
      (.storage isZero.toCStorageRef)).toBool = decide (storedWord threshold store = 0) := by
  change (((testedStore threshold negative isZero store).write negative _).read
    (.storage isZero.toCStorageRef)).toBool = _
  rw [Store.read_write_other _ _ _ _ separate,
    testedStore_flag threshold negative isZero sourceWord]
  rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison
