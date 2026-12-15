/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Selector
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan.Values

/-! # Keep the paid order operands across the complete gap scan -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))

/-- The operands of every slot on the same actual caller Store. -/
structure SlotValues (N : Nat) (store : Store ctx) : Prop where
  orderValue : (store.read order).toNat = N
  zeroValue : (store.read zero).toNat = 0
  oneValue : (store.read one).toNat = 1
  oneBitValue : (store.read oneBit).toNat = 1
  suffixValue : ∀ index, (store.read (readWord (suffix index))).toNat = N >>> index.val

end

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))

/-- The initial paid scan establishes each slot operand from the same original order. -/
lemma suffixScan_slotValues (N : Nat) (store : Store ctx)
    (distinct : Function.Injective (fun index => (suffix index).key))
    (orderValue : (store.read order).toNat = N)
    (zeroValue : (store.read zero).toNat = 0) (oneValue : (store.read one).toNat = 1)
    (oneBitValue : (store.read oneBit).toNat = 1)
    (orderFree : ∀ index, (suffix index).key ∉ order.storageKeys)
    (zeroFree : ∀ index, (suffix index).key ∉ zero.storageKeys)
    (oneFree : ∀ index, (suffix index).key ∉ one.storageKeys)
    (oneBitFree : ∀ index, (suffix index).key ∉ oneBit.storageKeys) :
    SlotValues order zero one suffix oneBit N
      (suffixScanRecord (model := model) suffix order store).1 := by
  constructor
  · rw [suffixScan_preserves suffix order order orderFree store, orderValue]
  · rw [suffixScan_preserves suffix order zero zeroFree store, zeroValue]
  · rw [suffixScan_preserves suffix order one oneFree store, oneValue]
  · rw [suffixScan_preserves suffix order oneBit oneBitFree store, oneBitValue]
  · intro index
    rw [suffixScan_value suffix distinct order store index, orderValue]

/-- The next slot receives all proved operands after the actual selector writes its flags. -/
lemma slotSelector_slotValues (scratch : SlotScratch ctx width)
    (lower upper : Fin (width + 1)) (ordered : lower < upper)
    (N : Nat) (store : Store ctx) (values : SlotValues order zero one suffix oneBit N store)
    (orderFree : scratch.FreshFor order) (zeroFree : scratch.FreshFor zero)
    (oneFree : scratch.FreshFor one) (oneBitFree : scratch.FreshFor oneBit)
    (suffixFree : ∀ index, scratch.FreshFor (readWord (suffix index))) :
    SlotValues order zero one suffix oneBit N
      (slotSelectorRecord (model := model) scratch order zero one suffix oneBit lower upper
        ordered store).1 := by
  have preserved {shape : CShape} (input : CInputRef ctx shape)
      (fresh : scratch.FreshFor input) :=
    slotSelector_preserves (model := model) scratch order zero one suffix oneBit lower upper
      ordered input fresh store
  constructor
  · rw [preserved order orderFree, values.orderValue]
  · rw [preserved zero zeroFree, values.zeroValue]
  · rw [preserved one oneFree, values.oneValue]
  · rw [preserved oneBit oneBitFree, values.oneBitValue]
  · intro index
    rw [preserved (readWord (suffix index)) (suffixFree index), values.suffixValue]

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
