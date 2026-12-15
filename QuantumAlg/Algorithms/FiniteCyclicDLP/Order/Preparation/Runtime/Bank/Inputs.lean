/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Gap
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX.Values
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Hadamard.Physical

/-! # Only the live borrowed order drives the real bank's arithmetic and native choices -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution ClassicalRoutines

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel} (bank : Bank ctx width)

/-- The real constant and scan writes preserve the caller's order and all operand words. -/
structure Bank.InputLayout : Prop where
  zeroOrder : bank.zero.key ∉ (readWord bank.order).storageKeys
  oneOrder : bank.one.key ∉ (readWord bank.order).storageKeys
  bitOrder : bank.oneBit.key ∉ (readWord bank.order).storageKeys
  oneZero : bank.one.key ∉ (readWord bank.zero).storageKeys
  bitZero : bank.oneBit.key ∉ (readWord bank.zero).storageKeys
  bitOne : bank.oneBit.key ∉ (readWord bank.one).storageKeys
  suffixDistinct : Function.Injective (fun index => (bank.suffix index).key)
  suffixOrder : ∀ index, (bank.suffix index).key ∉ (readWord bank.order).storageKeys
  suffixZero : ∀ index, (bank.suffix index).key ∉ (readWord bank.zero).storageKeys
  suffixOne : ∀ index, (bank.suffix index).key ∉ (readWord bank.one).storageKeys
  suffixBit : ∀ index, (bank.suffix index).key ∉ (readWord bank.oneBit).storageKeys

private lemma literal_read {bits : Nat} (output : CWriteRef ctx (.unsignedWord bits)) (value : Nat)
    (store : Store ctx) :
    (((loadConstantRecord (oracles := oracles) (width := width)
      output value store).1).read (readWord output)).toNat = value % 2 ^ bits := by
  unfold loadConstantRecord
  rw [ConstantWord.foldStep_sameStore]
  exact ConstantWord.constantWord_read (model := BankModel width oracles) output value store

private lemma literal_preserves {bits : Nat}
    (output : CWriteRef ctx (.unsignedWord bits)) (value : Nat)
    (store : Store ctx) {shape : CShape} (input : CInputRef ctx shape)
    (fresh : output.key ∉ input.storageKeys) :
    ((loadConstantRecord (oracles := oracles) (width := width) output value store).1).read input =
      store.read input := by
  unfold loadConstantRecord
  rw [ConstantWord.foldStep_sameStore]
  exact ConstantWord.constantWord_fold_read_other (model := BankModel width oracles) output
    (List.ofFn (ConstantWord.constantBits bits value)) input fresh store

private lemma constant_inputs (layout : bank.InputLayout) (store : Store ctx) {N : Nat}
    (orderValue : (store.read (readWord bank.order)).toNat = N) :
    let after := (bank.constantsRecord (oracles := oracles) store).1
    (after.read (readWord bank.order)).toNat = N ∧ (after.read (readWord bank.zero)).toNat = 0 ∧
      (after.read (readWord bank.one)).toNat = 1 ∧
      (after.read (readWord bank.oneBit)).toNat = 1 := by
  let zeroed := (loadConstantRecord (oracles := oracles) (width := width) bank.zero 0 store).1
  let setOne := (loadConstantRecord (oracles := oracles) (width := width) bank.one 1 zeroed).1
  let setBit := (loadConstantRecord (oracles := oracles) (width := width) bank.oneBit 1 setOne).1
  change (setBit.read (readWord bank.order)).toNat = N ∧
    (setBit.read (readWord bank.zero)).toNat = 0 ∧
    (setBit.read (readWord bank.one)).toNat = 1 ∧ (setBit.read (readWord bank.oneBit)).toNat = 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold setBit setOne zeroed
    rw [literal_preserves bank.oneBit 1 _ (readWord bank.order) layout.bitOrder,
      literal_preserves bank.one 1 _ (readWord bank.order) layout.oneOrder,
      literal_preserves bank.zero 0 _ (readWord bank.order) layout.zeroOrder, orderValue]
  · unfold setBit setOne zeroed
    rw [literal_preserves bank.oneBit 1 _ (readWord bank.zero) layout.bitZero,
      literal_preserves bank.one 1 _ (readWord bank.zero) layout.oneZero,
      literal_read, Nat.zero_mod]
  · unfold setBit setOne
    rw [literal_preserves bank.oneBit 1 _ (readWord bank.one) layout.bitOne, literal_read]
    exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))
  · unfold setBit
    rw [literal_read]
    rfl

private def Bank.seededStore (store : Store ctx) : Store ctx :=
  (suffixScanRecordWith (model := BankModel width oracles) bank.suffix false (readWord bank.order)
    (bank.constantsRecord (oracles := oracles) store).1).1

/-- The actual initial classical phase fills the original gap operands from the read input. -/
lemma Bank.classical_slotValues (layout : bank.InputLayout) (store : Store ctx) {N : Nat}
    (orderValue : (store.read (readWord bank.order)).toNat = N) :
    bank.slotValues N
      (bank.seededStore (oracles := oracles) store) := by
  let next := (bank.constantsRecord (oracles := oracles) store).1
  have values := constant_inputs (oracles := oracles) bank layout store orderValue
  dsimp only at values
  change bank.slotValues N
    (suffixScanRecordWith (model := BankModel width oracles) bank.suffix false
      (readWord bank.order) next).1
  rw [suffixScan_sameStore]
  exact suffixScan_slotValues (model := BankModel width oracles) (readWord bank.order)
    (readWord bank.zero) (readWord bank.one) bank.suffix (readWord bank.oneBit)
    N next layout.suffixDistinct values.1 values.2.1 values.2.2.1 values.2.2.2
    layout.suffixOrder layout.suffixZero layout.suffixOne layout.suffixBit

/-- Actual low-H selection is the source predicate on every physical position of the bank. -/
lemma Bank.lowHadamard_sourceMask (layout : bank.InputLayout) (prefixLayout : bank.PrefixLayout)
    (environment : oracles.Interpretation) (store : Store ctx) {N : Nat} (positive : 0 < N)
    (orderValue : (store.read (readWord bank.order)).toNat = N) :
    let seeded := bank.seededStore (oracles := oracles) store
    let next := (bank.initialXRecord (oracles := oracles) seeded).1
    bank.lowHadamards.operator environment next =
      Gate.maskedProduct ctx.quantumLayout oracles Gate.HOp bank.position bank.qubit
        (fun index => decide (index.val < (OrderExpansion.canonical N positive).first))
        environment := by
  let first := (OrderExpansion.canonical N positive).first
  let scanned : Store ctx := bank.seededStore (oracles := oracles) store
  let next := (bank.initialXRecord (oracles := oracles) scanned).1
  have operands := bank.classical_slotValues (oracles := oracles) layout store orderValue
  have flags (index : Fin (width + 1)) :
      (next.read (readBit (bank.prefixFlags index).h)).toBool = decide (index.val < first) := by
    rw [bank.initialX_H_values (oracles := oracles) prefixLayout scanned operands index]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact lowHadamardFlag_iff_original positive
  have matching : (fun index => (next.read (readBit (bank.prefixFlags index).h)).toBool) =
      (fun index => decide (index.val < first)) := funext flags
  change bank.lowHadamards.operator environment next = _
  rw [bank.lowHadamards_eq_maskedProduct, matching]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
