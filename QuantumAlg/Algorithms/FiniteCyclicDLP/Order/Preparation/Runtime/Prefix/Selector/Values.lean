/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Selector.Record
import all QuantumAlg.Core.Execution.Store.Read

/-! # Actual paid initial-X and Hadamard flags from the same caller Store -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} (scratch : SlotScratch ctx width) (flags : PrefixFlags ctx)

omit [BitWord.Selected model] in
private lemma written_bitNot (store : Store ctx) (input : CInputRef ctx .bit)
    (output : CWriteRef ctx .bit) :
    ((store.applyOp (.bit .not ctx input output)).read (readBit output)).toBool =
      !(store.read input).toBool := by
  have actual := congrArg CShape.Value.toBool (Store.read_applyOp_output store
    (ClassicalOp.bit .not ctx input output))
  change ((store.applyOp (.bit .not ctx input output)).read (readBit output)).toBool =
    (Resource.BitOpcode.eval .not (store.read input)).toBool at actual
  refine actual.trans ?_
  cases store.read input
  rfl

omit [BitWord.Selected model] in
private lemma written_bitAnd (store : Store ctx) (left right : CInputRef ctx .bit)
    (output : CWriteRef ctx .bit) :
    ((store.applyOp (.bit .and ctx (.product left right) output)).read (readBit output)).toBool =
      ((store.read left).toBool && (store.read right).toBool) := by
  have actual := congrArg CShape.Value.toBool (Store.read_applyOp_output store
    (ClassicalOp.bit .and ctx (.product left right) output))
  change ((store.applyOp (.bit .and ctx (.product left right) output)).read
    (readBit output)).toBool = (Resource.BitOpcode.eval .and
      (.product (store.read left) (store.read right))).toBool at actual
  refine actual.trans ?_
  cases store.read left
  cases store.read right
  rfl

/-- These conditions express the actual untouched reads between the four native flag writes. -/
structure PrefixFlags.FreshForSelector {kind : ProblemKind} {scope : RuntimeCtx kind} {size : Nat}
    (locals : SlotScratch scope size) (outputs : PrefixFlags scope) : Prop where
  inverseFirst : outputs.inverse.key ∉ (firstChoice locals).storageKeys
  inverseUpper : outputs.inverse.key ∉ (upperChoice locals).storageKeys
  xFirst : outputs.x.key ∉ (firstChoice locals).storageKeys
  xUpper : outputs.x.key ∉ (upperChoice locals).storageKeys
  inverseX : outputs.inverse.key ∉ (readBit outputs.x).storageKeys
  hX : outputs.h.key ∉ (readBit outputs.x).storageKeys

/-- The four paid Boolean outcomes have exactly the original static prefix predicates. -/
lemma prefixBitTail_values (permission : Bool) (store : Store ctx)
    (fresh : PrefixFlags.FreshForSelector scratch flags) :
    let actual := (Circuit.forRangeStoreRecord 4
      (flagLeaf (model := model) scratch flags permission)
      (flagLeafRecord (model := model) scratch flags permission) store).1
    (actual.read (readBit flags.x)).toBool =
        ((store.read (upperChoice scratch)).toBool && !(store.read (firstChoice scratch)).toBool) ∧
      (actual.read (readBit flags.h)).toBool =
        (!(store.read (upperChoice scratch)).toBool && (store.read (firstChoice scratch)).toBool)
       := by
  let low := firstChoice scratch
  let upper := upperChoice scratch
  let flipLow := ClassicalOp.bit .not ctx low flags.inverse
  let writeX := ClassicalOp.bit .and ctx (.product upper (readBit flags.inverse)) flags.x
  let flipUpper := ClassicalOp.bit .not ctx upper flags.inverse
  let writeH := ClassicalOp.bit .and ctx (.product (readBit flags.inverse) low) flags.h
  let beforeX := store.applyOp flipLow
  let beforeUpper := beforeX.applyOp writeX
  let beforeH := beforeUpper.applyOp flipUpper
  let result := beforeH.applyOp writeH
  have firstKept : beforeH.read low = store.read low :=
    (Store.read_applyOp_of_not_mem_storageKeys beforeUpper flipUpper low fresh.inverseFirst).trans
      ((Store.read_applyOp_of_not_mem_storageKeys beforeX writeX low fresh.xFirst).trans
        (Store.read_applyOp_of_not_mem_storageKeys store flipLow low fresh.inverseFirst))
  have upperBeforeX : beforeX.read upper = store.read upper :=
    Store.read_applyOp_of_not_mem_storageKeys store flipLow upper fresh.inverseUpper
  have upperKept : beforeUpper.read upper = store.read upper :=
    (Store.read_applyOp_of_not_mem_storageKeys beforeX writeX upper fresh.xUpper).trans upperBeforeX
  have xKept : result.read (readBit flags.x) = beforeUpper.read (readBit flags.x) :=
    (Store.read_applyOp_of_not_mem_storageKeys beforeH writeH _ fresh.hX).trans
      (Store.read_applyOp_of_not_mem_storageKeys beforeUpper flipUpper _ fresh.inverseX)
  change (result.read (readBit flags.x)).toBool = _ ∧
    (result.read (readBit flags.h)).toBool = _
  constructor
  · rw [xKept]
    have selected := written_bitAnd (model := model) beforeX upper (readBit flags.inverse) flags.x
    change (beforeUpper.read (readBit flags.x)).toBool = _ at selected
    rw [selected, upperBeforeX]
    exact congrArg (fun changed => (store.read upper).toBool && changed)
      (written_bitNot (model := model) store low flags.inverse)
  · have selected := written_bitAnd (model := model) beforeH (readBit flags.inverse) low flags.h
    change (result.read (readBit flags.h)).toBool = _ at selected
    rw [selected, firstKept]
    have absent := written_bitNot (model := model) beforeUpper upper flags.inverse
    change (beforeH.read (readBit flags.inverse)).toBool = _ at absent
    rw [absent, upperKept]

/-- The actual prefix program writes precisely the original X and low-H flags. -/
lemma prefixSelector_values (order zero : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : CWriteRef ctx (.unsignedWord (width + 1))) (oneBit : CInputRef ctx (.unsignedWord 1))
    (index : Fin (width + 1)) (permission : Bool) (store : Store ctx) (N : Nat)
    (orderValue : (store.read order).toNat = N) (zeroValue : (store.read zero).toNat = 0)
    (suffixValue : (store.read (readWord suffix)).toNat = N >>> index.val)
    (oneValue : (store.read oneBit).toNat = 1)
    (orderFree : scratch.FreshFor order) (zeroFree : scratch.FreshFor zero)
    (suffixFree : scratch.FreshFor (readWord suffix)) (oneFree : scratch.FreshFor oneBit)
    (lowFree : scratch.upperLow.key ∉ (firstChoice scratch).storageKeys)
    (upperFree : scratch.upperSet.key ∉ (firstChoice scratch).storageKeys)
    (booleansFree : PrefixFlags.FreshForSelector scratch flags) :
    let actual := (prefixSelectorRecord (model := model)
      scratch order zero suffix oneBit index flags permission store).1
    (actual.read (readBit flags.x)).toBool =
        (N.testBit index.val && !(decide (N % 2 ^ index.val = 0))) ∧
      (actual.read (readBit flags.h)).toBool =
        (!(N.testBit index.val) && decide (N % 2 ^ index.val = 0)) := by
  let compare := firstScratch scratch
  let comparison := (checkRemainderRecord (model := model) compare order zero index.val
    (Nat.le_of_lt_succ index.isLt) store permission).1
  let firstRecord := (checkRemainderRecord (model := model) compare order zero index.val
    (Nat.le_of_lt_succ index.isLt) store).1
  have sameComparison : comparison = firstRecord :=
    checkRemainder_sameStore compare order zero index.val (Nat.le_of_lt_succ index.isLt)
      store permission
  let bitStore := (suffixBitRecord (model := model) suffix scratch.upperLow scratch.upperSet
    oneBit comparison permission).1
  have sameBitStore : bitStore = (suffixBitRecord (model := model) suffix scratch.upperLow
      scratch.upperSet oneBit comparison).1 := rfl
  have firstAfterCompare : (comparison.read (firstChoice scratch)).toBool =
      decide (N % 2 ^ index.val = 0) := by
    rw [sameComparison]
    change (firstRecord.read (gapChoice compare)).toBool = _
    unfold firstRecord
    rw [checkRemainder_value compare order zero index.val _ store orderFree.limit
      zeroFree.limit zeroFree.residue, orderValue, zeroValue]
  have firstAfterBit : (bitStore.read (firstChoice scratch)).toBool =
      decide (N % 2 ^ index.val = 0) := by
    rw [sameBitStore, suffixBit_preserves suffix scratch.upperLow scratch.upperSet oneBit
      comparison (firstChoice scratch) lowFree upperFree]
    exact firstAfterCompare
  have upperAfterBit : (bitStore.read (upperChoice scratch)).toBool = N.testBit index.val := by
    rw [sameBitStore]
    exact suffixBit_value (model := model) suffix scratch.upperLow scratch.upperSet oneBit
      comparison index.val N
      (by rw [sameComparison, checkRemainder_preserves compare order zero index.val _
        store (readWord suffix) suffixFree.limit suffixFree.residue suffixFree.first, suffixValue])
      (by rw [sameComparison, checkRemainder_preserves compare order zero index.val _
        store oneBit oneFree.limit oneFree.residue oneFree.first, oneValue]) oneFree.upperLow
  have actual := prefixBitTail_values (model := model) scratch flags permission bitStore
    booleansFree
  rw [firstAfterBit, upperAfterBit] at actual
  exact actual


/-- The actual initial X flag writes are disjoint from a retained caller input. -/
structure PrefixFlags.WritesAway {kind : ProblemKind} {scope : RuntimeCtx kind}
    (outputs : PrefixFlags scope) {shape : CShape} (input : CInputRef scope shape) : Prop where
  inverse : outputs.inverse.key ∉ input.storageKeys
  x : outputs.x.key ∉ input.storageKeys
  h : outputs.h.key ∉ input.storageKeys

/-- Earlier Hadamard flags and the paid arithmetic inputs survive each genuine prefix slot. -/
lemma prefixSelector_preserves (order zero : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : CWriteRef ctx (.unsignedWord (width + 1))) (oneBit : CInputRef ctx (.unsignedWord 1))
    (index : Fin (width + 1)) (permission : Bool) (store : Store ctx)
    {shape : CShape} (input : CInputRef ctx shape)
    (arithmeticFree : scratch.FreshFor input) (flagFree : flags.WritesAway input) :
    ((prefixSelectorRecord (model := model) scratch order zero suffix oneBit index flags
      permission store).1).read input = store.read input := by
  let compare := firstScratch scratch
  let fits := Nat.le_of_lt_succ index.isLt
  let compared := (checkRemainderRecord (model := model) compare order zero index.val
    fits store permission).1
  let bitStore := (suffixBitRecord (model := model) suffix scratch.upperLow scratch.upperSet
    oneBit compared permission).1
  let low := firstChoice scratch
  let upper := upperChoice scratch
  let flipLow := ClassicalOp.bit .not ctx low flags.inverse
  let writeX := ClassicalOp.bit .and ctx (.product upper (readBit flags.inverse)) flags.x
  let flipUpper := ClassicalOp.bit .not ctx upper flags.inverse
  let writeH := ClassicalOp.bit .and ctx (.product (readBit flags.inverse) low) flags.h
  let beforeX := bitStore.applyOp flipLow
  let beforeUpper := beforeX.applyOp writeX
  let beforeH := beforeUpper.applyOp flipUpper
  change (beforeH.applyOp writeH).read input = store.read input
  have comparison : compared.read input = store.read input := by
    unfold compared
    rw [checkRemainder_sameStore]
    exact checkRemainder_preserves compare order zero index.val fits store input
      arithmeticFree.limit arithmeticFree.residue arithmeticFree.first
  have extracted : bitStore.read input = compared.read input :=
    suffixBit_preserves suffix scratch.upperLow scratch.upperSet oneBit compared input
      arithmeticFree.upperLow arithmeticFree.upperSet
  exact (Store.read_applyOp_of_not_mem_storageKeys beforeH writeH input flagFree.h).trans
    ((Store.read_applyOp_of_not_mem_storageKeys beforeUpper flipUpper input flagFree.inverse).trans
      ((Store.read_applyOp_of_not_mem_storageKeys beforeX writeX input flagFree.x).trans
        ((Store.read_applyOp_of_not_mem_storageKeys bitStore flipLow input flagFree.inverse).trans
          (extracted.trans comparison))))

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
