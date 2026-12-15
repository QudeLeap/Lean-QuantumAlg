/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Exact
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Selector.Values

/-! # The real initial X loop preserves the scan and retains all low-H flags -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

section Range

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}

private lemma rangeStore_invariant (count : Nat)
    (body : Fin count → Circuit (BankModel width oracles) ctx ctx false)
    (record : ∀ index, Store ctx → Store ctx × (body index).Path)
    (invariant : Store ctx → Prop)
    (each : ∀ index store, invariant store → invariant (record index store).1)
    (store : Store ctx) (valid : invariant store) :
    invariant (Circuit.forRangeStoreRecord count body record store).1 := by
  induction count generalizing store with
  | zero => exact valid
  | succ count step =>
    exact step (fun i => body i.succ) (fun i => record i.succ)
      (fun i => each i.succ) (record 0 store).1 (each 0 store valid)

private lemma rangeStore_selected (count : Nat)
    (body : Fin count → Circuit (BankModel width oracles) ctx ctx false)
    (record : ∀ index, Store ctx → Store ctx × (body index).Path)
    (invariant selected : Store ctx → Prop) (index : Fin count)
    (each : ∀ index store, invariant store → invariant (record index store).1)
    (write : ∀ store, invariant store → selected (record index store).1)
    (keep : ∀ other store, other ≠ index → selected store → selected (record other store).1)
    (store : Store ctx) (valid : invariant store) :
    selected (Circuit.forRangeStoreRecord count body record store).1 := by
  induction count generalizing store with
  | zero => exact index.elim0
  | succ count step =>
    let tail := fun i : Fin count => body i.succ
    let tailRecord := fun i : Fin count => record i.succ
    rcases Fin.eq_zero_or_eq_succ index with zero | ⟨earlier, successor⟩
    · subst index
      exact rangeStore_invariant count tail tailRecord selected
        (fun i current present => keep i.succ current (Fin.succ_ne_zero _) present)
        (record 0 store).1 (write store valid)
    · subst index
      exact step tail tailRecord earlier (fun i => each i.succ) write
        (fun i current different => keep i.succ current
          (fun same => different (Fin.succ_injective _ same)))
        (record 0 store).1 (each 0 store valid)

end Range

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel} (bank : Bank ctx width)

private abbrev Bank.slotValues (bank : Bank ctx width) (N : Nat) :=
  SlotValues (readWord bank.order) (readWord bank.zero) (readWord bank.one)
    bank.suffix (readWord bank.oneBit) N

/-- The statically distinct paid bit and word destinations of the actual prefix loop. -/
structure Bank.PrefixLayout : Prop where
  operands : SlotOperandLayout bank.scratch (readWord bank.order) (readWord bank.zero)
    (readWord bank.one) bank.suffix (readWord bank.oneBit)
  flagOrder : ∀ index, (bank.prefixFlags index).WritesAway (readWord bank.order)
  flagZero : ∀ index, (bank.prefixFlags index).WritesAway (readWord bank.zero)
  flagOne : ∀ index, (bank.prefixFlags index).WritesAway (readWord bank.one)
  flagOneBit : ∀ index, (bank.prefixFlags index).WritesAway (readWord bank.oneBit)
  flagSuffix : ∀ index readIndex,
    (bank.prefixFlags index).WritesAway (readWord (bank.suffix readIndex))
  flagHRead : ∀ index, bank.scratch.FreshFor (readBit (bank.prefixFlags index).h)
  flagHKeep : ∀ index earlier, index ≠ earlier →
    (bank.prefixFlags index).WritesAway (readBit (bank.prefixFlags earlier).h)
  flagLocal : ∀ index, PrefixFlags.FreshForSelector bank.scratch (bank.prefixFlags index)

private lemma initialXSlotRecord_store (index : Fin (width + 1)) (store : Store ctx) :
    (initialXSlotRecord (oracles := oracles) bank index store).1 =
      (bankPrefixRecord (oracles := oracles) bank index store).1 := by
  let next := (bankPrefixRecord (oracles := oracles) bank index store).1
  change (prefixGateRecord (oracles := oracles) (width := width + 1)
    (readBit (bank.prefixFlags index).x) (bank.position index) (bank.qubit index)
    Gate.XOp next).1 = next
  unfold prefixGateRecord
  rw [Circuit.ifBitStoreRecord_store, ite_self]

private lemma initialXSlot_preserves (index : Fin (width + 1)) (store : Store ctx)
    {shape : CShape} (input : CInputRef ctx shape)
    (scratchFree : bank.scratch.FreshFor input)
    (flagsFree : (bank.prefixFlags index).WritesAway input) :
    ((initialXSlotRecord (oracles := oracles) bank index store).1.read input) =
      store.read input := by
  rw [initialXSlotRecord_store]
  exact prefixSelector_preserves (model := BankModel width oracles) bank.scratch
    (bank.prefixFlags index) (readWord bank.order) (readWord bank.zero)
    (bank.suffix index) (readWord bank.oneBit) index false store input scratchFree flagsFree

private lemma initialXSlot_slotValues (layout : bank.PrefixLayout) {N : Nat}
    (index : Fin (width + 1)) (store : Store ctx)
    (values : bank.slotValues N store) :
    bank.slotValues N (initialXSlotRecord (oracles := oracles) bank index store).1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [initialXSlot_preserves bank index store (readWord bank.order) layout.operands.orderFree
      (layout.flagOrder index), values.orderValue]
  · rw [initialXSlot_preserves bank index store (readWord bank.zero) layout.operands.zeroFree
      (layout.flagZero index), values.zeroValue]
  · rw [initialXSlot_preserves bank index store (readWord bank.one) layout.operands.oneFree
      (layout.flagOne index), values.oneValue]
  · rw [initialXSlot_preserves bank index store (readWord bank.oneBit) layout.operands.oneBitFree
      (layout.flagOneBit index), values.oneBitValue]
  · intro word
    rw [initialXSlot_preserves bank index store (readWord (bank.suffix word))
      (layout.operands.suffixFree word) (layout.flagSuffix index word), values.suffixValue word]

/-- The actual gap phase receives all the paid operands after the entire initial X loop. -/
lemma Bank.initialX_slotValues (layout : bank.PrefixLayout) {N : Nat} (store : Store ctx)
    (values : bank.slotValues N store) :
    bank.slotValues N
      (bank.initialXRecord (oracles := oracles) store).1 :=
  rangeStore_invariant (width + 1) (bank.initialXSlot (oracles := oracles))
    (initialXSlotRecord (oracles := oracles) bank)
    (bank.slotValues N)
    (initialXSlot_slotValues bank layout) store values

/-- Each H flag comes from its actual prefix record and survives every other paid prefix slot. -/
lemma Bank.initialX_H_values (layout : bank.PrefixLayout) {N : Nat} (store : Store ctx)
    (values : bank.slotValues N store)
    (index : Fin (width + 1)) :
    (((bank.initialXRecord (oracles := oracles) store).1).read
      (readBit (bank.prefixFlags index).h)).toBool =
      (!(N.testBit index.val) && decide (N % 2 ^ index.val = 0)) := by
  let selected (current : Store ctx) :=
    (current.read (readBit (bank.prefixFlags index).h)).toBool =
      (!(N.testBit index.val) && decide (N % 2 ^ index.val = 0))
  refine rangeStore_selected (width + 1) (bank.initialXSlot (oracles := oracles))
    (initialXSlotRecord (oracles := oracles) bank)
    (bank.slotValues N) selected index
    (initialXSlot_slotValues bank layout) ?_ ?_ store values
  · intro current valid
    unfold selected
    rw [initialXSlotRecord_store]
    exact (prefixSelector_values (model := BankModel width oracles) bank.scratch
      (bank.prefixFlags index) (readWord bank.order) (readWord bank.zero)
      (bank.suffix index) (readWord bank.oneBit) index false current N valid.orderValue
      valid.zeroValue (valid.suffixValue index) valid.oneBitValue layout.operands.orderFree
      layout.operands.zeroFree (layout.operands.suffixFree index) layout.operands.oneBitFree
      layout.operands.firstLowFree layout.operands.firstUpperFree (layout.flagLocal index)).2
  · intro other current different present
    unfold selected at present ⊢
    rw [initialXSlot_preserves bank other current (readBit (bank.prefixFlags index).h)
      (layout.flagHRead index) (layout.flagHKeep other index different), present]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
